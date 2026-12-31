# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Refresh project from Spoolman (GitHub #235): an older project keeps the filament settings it was saved with
(price, density, softening temperature) while Spoolman moved on. This compares them, slot by slot, with what Spoolman
gives each slot's Spooler preset now, shows the differences, and writes a refreshed copy of the project with only the
chosen settings changed. The project file open in OrcaSlicer is never written.

Matching is deterministic: a slot is a Spooler preset's by its filament_id ("SPL..."), or by its preset name when that
names exactly one; anything else is skipped and the preview says why. A mixed slot (filament_is_mixed: a blend of
physical slots, filament_mixed_components "1,3" at filament_mixed_sublayer_ratios "0.7,0.3") takes the lowest
softening temperature of its filaments, and the ratio-weighted price and density of a fixed mix. A gradient mix
(filament_mixed_gradient) changes its ratio with height, so its price and density stay as they are. A mix with a
filament that can't be matched is skipped whole.

Display repairs (GitHub #243), each chosen in the preview, change only how OrcaSlicer shows a slot, never a setting:
- Multi-colour swatches: a slot whose filament_multi_colour is empty or only its own colour, with a unique Spooler
  match whose Spoolman filament has several colours (multi_color_hexes) starting with the slot's colour, gets those
  colours. Mixed slots, gradient-coloured slots and slots that already list several colours are left alone.
- Readable preset names: a preset embedded in the project as "_local/spooler/<name>" (a Spooler preset saved with
  project changes, which OrcaSlicer shows by that raw name) is renamed "<name>" together with every slot that uses it.
  Its settings (a 60 C bed against the Spooler preset's 65 C, say) and its filament id stay; a name another preset
  already has, in the project or in OrcaSlicer, is kept.

OrcaSlicer's host API (2.5.3) can write a copy of the open project (plater.export_3mf_copy, UI thread) but can't open
one: the refreshed copy is saved in Spooler's folder for the user to open. A host that offers plater.load_project or
plater.open_project opens it directly. Its filament_set_colour tool takes a single colour and nothing renames a preset
embedded in the project, so the display repairs go into the same copy."""

import json
import math
import os
import re
import secrets
import threading
import time
import zipfile
from pathlib import Path

import orca

from . import core as _core

FIELDS = ("filament_cost", "filament_density", "temperature_vitrification")
PROJECT_FILE = "Metadata/project_settings.config"
EMBEDDED = re.compile(r"Metadata/filament_settings_\d{1,4}\.config")
MIX_KEYS = ("filament_is_mixed", "filament_mixed_components", "filament_mixed_sublayer_ratios", "filament_mixed_gradient")
# Text lists in a serialized config ("a";"b"); every other per-slot setting is numbers or flags ("1,0").
TEXT_LISTS = frozenset({"filament_settings_id", "filament_ids", "filament_colour", "filament_mixed_components",
                        "filament_mixed_sublayer_ratios", "filament_multi_colour", "filament_colour_type"})
CHECK_KEYS = ("filament_settings_id", "filament_ids", "filament_colour", *MIX_KEYS, *FIELDS)
REPAIRS = ("colours", "names")       # the display repairs (#243), each chosen in the preview
CONFIG_MAX = 32 * 1024 * 1024        # bytes of one settings file in the project
ENTRIES_MAX = 100_000                # files in a project copied to the refreshed one
COPY_MAX = 16 * 1024 * 1024 * 1024   # bytes copied in all: a damaged or hostile archive can't fill the disk
SLOTS_MAX = 256
WORK_DIR = _core.DATA_DIR / "refresh"        # the project snapshot being previewed (private)
OUT_DIR = _core.DATA_DIR / "refreshed"       # the refreshed copies
NOTICE = ("Spooler: some filament settings in this project differ from Spoolman. Open the Spooler tab and choose "
          "Review changes to see them; nothing changes until you apply.")

_project_lock = threading.Lock()
_state: dict = {"token": "", "snapshot": None, "project": "", "plan": None, "banner": None, "opened": 0}


class NothingToChange(Exception):
    """The chosen settings already match Spoolman everywhere."""


def check_on(settings: dict | None = None) -> bool:
    """Settings > "Check opened projects against Spoolman" (off by default)."""
    return (settings or _core.get_settings()).get("project_check") is True


def chosen_fields(value: object = None) -> list[str]:
    """The settings to compare and refresh, as last chosen in the preview; all three until then."""
    value = _core.get_settings().get("project_fields") if value is None else value
    picked = [f for f in FIELDS if isinstance(value, list) and f in value]
    return picked if isinstance(value, list) else list(FIELDS)


# ---- Reading ---------------------------------------------------------------------------------------------------------

def _items(value: object, key: str) -> list[str]:
    """A per-slot setting as a list of text: from a project file (a JSON list) or a serialized config value."""
    if isinstance(value, list):
        return [str(v) for v in value[:SLOTS_MAX]]
    if value is None:
        return []
    text = str(value)
    items = _plate_check.split_list(text) if key in TEXT_LISTS else [v.strip() for v in text.split(",")]
    return items[:SLOTS_MAX]


def _value_of(text: object) -> float | None:
    try:
        number = float(str(text).strip())
    except (TypeError, ValueError):
        return None
    return number if math.isfinite(number) else None


def _value_text(value: float, field: str) -> str:
    """A value as OrcaSlicer keeps it: a whole softening temperature, else up to 4 decimals."""
    if field == "temperature_vitrification":
        return str(int(round(value)))
    return f"{round(value, 4):.4f}".rstrip("0").rstrip(".")


def _same_value(old: str, new: str) -> bool:
    a, b = _value_of(old), _value_of(new)
    return a is not None and b is not None and math.isclose(a, b, rel_tol=1e-6, abs_tol=1e-9)


def _read_member(box: zipfile.ZipFile, info: zipfile.ZipInfo) -> dict:
    if info.file_size > CONFIG_MAX:
        raise ValueError(f"{info.filename} is too large")
    with box.open(info) as handle:
        raw = handle.read(CONFIG_MAX + 1)
    if len(raw) > CONFIG_MAX:
        raise ValueError(f"{info.filename} is too large")
    data = json.loads(raw.decode("utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"{info.filename} is not a settings object")
    return data


def read_project(path: Path) -> tuple[dict, dict]:
    """(project settings, {preset name: embedded preset settings}) from a project file. Raises ValueError, KeyError,
    OSError or zipfile.BadZipFile for one that can't be read."""
    with zipfile.ZipFile(path) as box:
        project = _read_member(box, box.getinfo(PROJECT_FILE))
        embedded = {}
        for info in box.infolist()[:ENTRIES_MAX]:
            if EMBEDDED.fullmatch(info.filename):
                preset = _read_member(box, info)
                if isinstance(preset.get("name"), str):
                    embedded[preset["name"]] = preset
    return project, embedded


# ---- Matching and the plan ------------------------------------------------------------------------------------------

def preset_index() -> tuple[dict, dict]:
    """({filament_id: preset key}, {preset name: [preset keys]}) of the presets Spooler makes now."""
    names = dict(_filament_profiles._profiles.get("names") or {})
    by_id = {_filament_profiles.spooler_filament_id(key): key for key in names}
    by_name: dict = {}
    for key, name in names.items():
        by_name.setdefault(name, []).append(key)
    return by_id, by_name


def match_slot(filament_id: str, name: str, by_id: dict, by_name: dict) -> tuple[tuple | None, str]:
    """(preset key, "") or (None, why): "ambiguous" when the id and the name point at different presets or the name
    at several, "missing" for a Spooler id Spooler no longer makes, "no_match" for a preset that isn't Spooler's."""
    fid = filament_id.strip()
    prefix = _filament_profiles.PROFILE_PREFIX
    short = name[len(prefix):] if name.startswith(prefix) else name
    named = by_name.get(short.strip(), [])
    found = by_id.get(fid) if fid.startswith(_filament_profiles.FILAMENT_ID_PREFIX) else None
    if found is not None:
        return (found, "") if not named or found in named else (None, "ambiguous")
    if len(named) == 1:
        return named[0], ""
    if named:
        return None, "ambiguous"
    return None, "missing" if fid.startswith(_filament_profiles.FILAMENT_ID_PREFIX) else "no_match"


def slot_values(key: tuple, filaments: dict, spools: list[dict]) -> dict | None:
    """{setting: text or None} Spoolman gives the preset of key now, as Sync Presets writes it; None when its
    filament has no spool in stock any more."""
    filament = filaments.get(key[0])
    if filament is None:
        return None
    preset = _filament_profiles.profile_preset(filament, "refresh", "", key[1],
                                               _filament_profiles.spool_cost_per_kg(key[0], spools))
    out = {}
    for field in FIELDS:
        value = preset.get(field)
        first = str(value[0]).split(",")[0].strip() if isinstance(value, list) and value else ""
        out[field] = first if _value_of(first) is not None else None
    return out


def _components(text: str, count: int) -> list[int] | None:
    """1-based physical slots of a mix ("1,3"), or None when the recipe can't be read."""
    parts = [p.strip() for p in text.split(",") if p.strip()]
    if not parts or not all(p.isdigit() for p in parts):
        return None
    slots = [int(p) for p in parts]
    return slots if all(1 <= s <= count for s in slots) and len(set(slots)) == len(slots) else None


def _ratios(text: str, count: int) -> list[float]:
    """The mix's share of each component, as OrcaSlicer reads them (parse_mixed_ratios): positive values normalised
    to 1, else equal shares."""
    values = [v for v in (_value_of(p) for p in text.split(",") if p.strip()) if v is not None and v > 0]
    if len(values) != count:
        return [1.0 / count] * count
    total = sum(values)
    return [v / total for v in values]


def _flag(text: str) -> bool:
    return text.strip().lower() in ("1", "true")


def _mixed_values(parts: list[int], weights: list[float], gradient: bool, base: dict) -> dict:
    """{setting: (text or None, why)} for a mix of matched slots."""
    out = {}
    for field in FIELDS:
        values = [_value_of(base[p - 1][field]) for p in parts]
        if any(v is None for v in values):
            out[field] = (None, "no_value")
        elif field == "temperature_vitrification":
            out[field] = (_value_text(min(values), field), "")   # the lowest: the softest filament decides (1000C001)
        elif gradient:
            out[field] = (None, "gradient")
        else:
            out[field] = (_value_text(sum(w * v for w, v in zip(weights, values)), field), "")
    return out


def plan(project: dict, embedded: dict, spools: list[dict]) -> dict:
    """Each slot's settings now and from Spoolman: {"slots": [{"slot", "name", "colour", "mix", "gradient", "skip",
    "skip_slots", "fields": {setting: {"old", "new", "why", "changed", "override"}}}]}."""
    lists = {key: _items(project.get(key), key) for key in CHECK_KEYS}
    names = lists["filament_settings_id"]
    count = len(names)

    def at(key: str, i: int) -> str:
        return lists[key][i] if i < len(lists[key]) else ""
    by_id, by_name = preset_index()
    filaments = {f["id"]: f for f in _filament_profiles.stocked_filaments(spools)}
    mixed = [_flag(at("filament_is_mixed", i)) for i in range(count)]
    base: dict = {}
    reasons: dict = {}
    for i in range(count):
        if mixed[i]:
            continue
        key, why = match_slot(at("filament_ids", i), names[i], by_id, by_name)
        values = slot_values(key, filaments, spools) if key else None
        if key and values is None:
            why = "gone"
        base[i], reasons[i] = values, why
    rows = []
    for i in range(count):
        name = names[i]
        prefix = _filament_profiles.PROFILE_PREFIX
        row = {"slot": i + 1, "name": name[len(prefix):] if name.startswith(prefix) else name,
               "colour": _sources._hex6(at("filament_colour", i)), "mix": None, "gradient": False, "skip": "",
               "skip_slots": [], "fields": {}}
        if mixed[i]:
            parts = _components(at("filament_mixed_components", i), count)
            if parts is None or any(mixed[p - 1] for p in parts):
                row["skip"] = "mix_bad"
            else:
                row.update(mix=parts, gradient=_flag(at("filament_mixed_gradient", i)))
                unmatched = [p for p in parts if base.get(p - 1) is None]
                if unmatched:
                    row.update(skip="mix_unmatched", skip_slots=unmatched)
                else:
                    weights = _ratios(at("filament_mixed_sublayer_ratios", i), len(parts))
                    derived = _mixed_values(parts, weights, row["gradient"], base)
        elif base.get(i) is None:
            row["skip"] = reasons.get(i) or "no_match"
        else:
            derived = {f: (base[i][f], "" if base[i][f] is not None else "no_value") for f in FIELDS}
        if not row["skip"]:
            preset = embedded.get(name) if not mixed[i] else None
            for field in FIELDS:
                old = at(field, i)
                new, why = derived[field]
                saved = _items(preset.get(field), field) if isinstance(preset, dict) else []
                # The project's own value differs from its embedded preset's: changed in this project by hand.
                override = bool(saved) and saved[0] != "" and not _same_value(saved[0], old) and saved[0] != old
                row["fields"][field] = {"old": old, "new": new, "why": why, "override": override,
                                        "changed": new is not None and _value_of(old) is not None and not _same_value(old, new)}
        rows.append(row)
    return {"slots": rows}


def _palette(filament: object) -> list[str]:
    """A Spoolman filament's colours (multi_color_hexes) when it has two or more and all can be read, else []."""
    if not isinstance(filament, dict):
        return []
    hexes = [_sources._hex6(c.strip()) for c in str(filament.get("multi_color_hexes") or "").split(",") if c.strip()]
    return hexes if len(hexes) >= 2 and all(hexes) else []


def display_repairs(project: dict, embedded: dict, spools: list[dict], installed: set | None) -> dict:
    """The display repairs this project can take (#243): {"colours": [{"slot", "name", "palette"}], "names": [{"old",
    "new", "slots", "skip"}]}. installed: the casefolded names of OrcaSlicer's filament presets, None when they could
    not be read (then no name is changed: "unchecked")."""
    keys = ("filament_settings_id", "filament_ids", "filament_colour", "filament_is_mixed", "filament_multi_colour",
            "filament_colour_type")
    lists = {key: _items(project.get(key), key) for key in keys}
    names = lists["filament_settings_id"]

    def at(key: str, i: int) -> str:
        return lists[key][i] if i < len(lists[key]) else ""
    by_id, by_name = preset_index()
    filaments = {f["id"]: f for f in _filament_profiles.stocked_filaments(spools)}
    prefix = _filament_profiles.PROFILE_PREFIX
    physical = [i for i in range(len(names)) if not _flag(at("filament_is_mixed", i))]
    colours = []
    for i in physical:
        primary, listed = _sources._hex6(at("filament_colour", i)), at("filament_multi_colour", i).split()
        if not primary or len(listed) > 1 or (listed and _sources._hex6(listed[0]) != primary) or \
                at("filament_colour_type", i).strip() not in ("", "1"):
            continue   # several colours already, another colour, or a gradient: left as it is
        key, _why = match_slot(at("filament_ids", i), names[i], by_id, by_name)
        palette = _palette(filaments.get(key[0])) if key else []
        if palette and palette[0] == primary:
            name = names[i][len(prefix):] if names[i].startswith(prefix) else names[i]
            colours.append({"slot": i + 1, "name": name, "palette": palette})
    used = {n.casefold() for n in (*embedded, *names) if n}
    renames = []
    for old in sorted(embedded):
        new = old[len(prefix):].strip() if old.startswith(prefix) else ""
        slots = [i + 1 for i in physical if names[i] == old]
        if not new or not slots or new.startswith("_local/") or new not in by_name:
            continue   # not a Spooler preset any slot uses
        skip = "unchecked" if installed is None else "taken" if new.casefold() in used | installed else ""
        renames.append({"old": old, "new": new, "slots": slots, "skip": skip})
    return {"colours": colours, "names": renames}


def differences(result: dict, fields: list[str]) -> int:
    """How many settings of the chosen fields differ from Spoolman."""
    return sum(1 for row in result["slots"] if not row["skip"]
               for f in fields if row["fields"].get(f, {}).get("changed"))


# ---- Writing the refreshed copy -------------------------------------------------------------------------------------

def _edits(result: dict, fields: list[str]) -> tuple[dict, dict]:
    """({setting: {slot index: text}}, {preset name: {setting: text}}): what changes in the project settings, and in
    each embedded preset whose every slot changes to the same value."""
    slot_edits: dict = {}
    by_preset: dict = {}
    for row in result["slots"]:
        if row["skip"]:
            continue
        for field in fields:
            entry = row["fields"].get(field) or {}
            if entry.get("changed"):
                slot_edits.setdefault(field, {})[row["slot"] - 1] = entry["new"]
            if row["mix"] is None:
                by_preset.setdefault(row["name"], {}).setdefault(field, set()).add(entry.get("new") if entry.get("changed") else None)
    presets = {name: same for name, values in by_preset.items()
               if (same := {f: next(iter(v)) for f, v in values.items() if len(v) == 1 and None not in v})}
    return slot_edits, presets


def _repair_edits(result: dict, repairs: list[str]) -> tuple[dict, dict]:
    """({slot index: multi-colour text}, {old preset name: new}) for the chosen display repairs."""
    colours = {r["slot"] - 1: " ".join("#" + h for h in r["palette"]) for r in result.get("colours") or []} \
        if "colours" in repairs else {}
    renames = {r["old"]: r["new"] for r in result.get("names") or [] if not r["skip"]} if "names" in repairs else {}
    return colours, renames


def _renamed(values: object, renames: dict) -> object:
    if isinstance(values, list):
        return [renames.get(v, v) if isinstance(v, str) else v for v in values]
    return renames.get(values, values) if isinstance(values, str) else values


def _dump(data: dict) -> bytes:
    return (json.dumps(data, indent="\t", ensure_ascii=False) + "\n").encode("utf-8")


def _patched(data: dict, edits: dict, colours: dict | None = None, renames: dict | None = None) -> bytes:
    for field, slots in edits.items():
        values = data.get(field)
        if not isinstance(values, list):
            continue
        for index, text in slots.items():
            if index < len(values):
                values[index] = text
    base = data.get("filament_colour") if isinstance(data.get("filament_colour"), list) else []
    multi = data.get("filament_multi_colour", list(base) if colours else None)
    if colours and isinstance(multi, list):
        for index, text in colours.items():
            # A list shorter than the slots is filled as OrcaSlicer fills it on loading: each slot's own colour.
            multi += [base[j] if j < len(base) else "" for j in range(len(multi), index + 1)]
            multi[index] = text
        data["filament_multi_colour"] = multi
    if renames and "filament_settings_id" in data:
        data["filament_settings_id"] = _renamed(data["filament_settings_id"], renames)
    return _dump(data)


def _preset_patched(data: dict, edits: dict, renames: dict | None = None) -> bytes:
    for field, text in (edits or {}).items():
        values = data.get(field)
        if isinstance(values, list) and values:
            data[field] = [text] * len(values)   # one value per nozzle variant, as the preset had
    if renames and data.get("name") in renames:
        data["name"] = renames[data["name"]]
        if "filament_settings_id" in data:
            data["filament_settings_id"] = _renamed(data["filament_settings_id"], renames)
    return _dump(data)


def _check_copy(path: Path, colours: dict, renames: dict) -> None:
    """The copy reads back whole with every display repair in place; raises ValueError when it doesn't."""
    project, embedded = read_project(path)
    ids = _items(project.get("filament_settings_id"), "filament_settings_id")
    multi = _items(project.get("filament_multi_colour"), "filament_multi_colour")
    for old, new in renames.items():
        if new not in embedded or old in embedded or old in ids or new not in ids:
            raise ValueError(f"the preset {new} was not renamed everywhere")
    for index, text in colours.items():
        if index >= len(multi) or multi[index] != text:
            raise ValueError(f"the colours of slot {index + 1} were not written")


def write_refreshed(src: Path, dst: Path, result: dict, fields: list[str], prefix: str = "",
                    repairs: list[str] | tuple = ()) -> int:
    """Copy the project src to dst with only the chosen settings and display repairs changed, in
    project_settings.config and in the embedded presets of the slots changed. Every other file is copied as it is, in
    its order. Returns how many changes it made; raises NothingToChange when none. dst appears whole, checked, or not
    at all."""
    edits, presets = _edits(result, fields)
    colours, renames = _repair_edits(result, list(repairs))
    changed = sum(len(v) for v in edits.values()) + len(colours) + len(renames)
    if not changed:
        raise NothingToChange()
    prefix = prefix or _filament_profiles.PROFILE_PREFIX
    dst.parent.mkdir(parents=True, exist_ok=True)
    tmp = _core.tmp_name(dst)
    try:
        with zipfile.ZipFile(src) as box, zipfile.ZipFile(tmp, "w") as out:
            infos = box.infolist()
            if len(infos) > ENTRIES_MAX:
                raise ValueError("the project has too many files")
            seen: set = set()
            budget = COPY_MAX
            for info in infos:
                if info.filename in seen:
                    raise ValueError("the project lists a file twice")
                seen.add(info.filename)
                target = zipfile.ZipInfo(info.filename, info.date_time)
                target.compress_type, target.external_attr = info.compress_type, info.external_attr
                target.comment, target.create_system = info.comment, info.create_system
                data = None
                if info.filename == PROJECT_FILE:
                    data = _patched(_read_member(box, info), edits, colours, renames)
                elif EMBEDDED.fullmatch(info.filename):
                    preset = _read_member(box, info)
                    name = str(preset.get("name") or "")
                    short = name[len(prefix):] if name.startswith(prefix) else name
                    found = presets.get(name) or presets.get(short)
                    data = _preset_patched(preset, found, renames) if found or name in renames else None
                if data is not None:
                    out.writestr(target, data)
                    continue
                # Streamed, never unpacked to disk: no path from the archive is ever used as a file name.
                with box.open(info) as fin, out.open(target, "w", force_zip64=info.file_size >= zipfile.ZIP64_LIMIT // 2) as fout:
                    while True:
                        chunk = fin.read(1024 * 1024)
                        if not chunk:
                            break
                        budget -= len(chunk)
                        if budget < 0:
                            raise ValueError("the project is larger than Spooler copies")
                        fout.write(chunk)
        _check_copy(tmp, colours, renames)   # written whole and readable before it takes the name
        if dst.exists():
            raise ValueError(f"{dst.name} already exists")   # never replaced
        os.replace(tmp, dst)
    finally:
        tmp.unlink(missing_ok=True)
    return changed


def out_path(project: str, now: float | None = None) -> Path:
    """Where the refreshed copy of the project goes: Spooler's folder, "<name>-spoolman-<date>-<time>.3mf"."""
    stem = Path(project).stem if project else "project"
    stem = re.sub(r"(-spoolman-\d{8}-\d{6})+$", "", stem)
    stem = re.sub(r"[^\w.\- ]", "_", stem).strip(" .")[:60] or "project"
    stamp = time.strftime("%Y%m%d-%H%M%S", time.localtime(now))
    path = OUT_DIR / f"{stem}-spoolman-{stamp}.3mf"
    n = 2
    while path.exists():
        path = OUT_DIR / f"{stem}-spoolman-{stamp}-{n}.3mf"
        n += 1
    return path


def _drop_snapshot() -> None:
    with _project_lock:
        snapshot, _state["snapshot"], _state["plan"], _state["token"] = _state["snapshot"], None, None, ""
    if snapshot is not None:
        Path(snapshot).unlink(missing_ok=True)


def _prune_work() -> None:
    """Snapshots left by an earlier session (a crash, OrcaSlicer closed with the preview open)."""
    try:
        for old in WORK_DIR.glob("snapshot-*.3mf"):
            if time.time() - old.stat().st_mtime > 3600:
                old.unlink(missing_ok=True)
    except OSError:
        pass


# ---- Page actions ---------------------------------------------------------------------------------------------------

def _call(obj, name: str):
    attr = getattr(obj, name)
    return attr() if callable(attr) else attr


def _spoolman_url() -> str:
    url = _spoolman_sync.current_origin()[0]
    return url if _sources.source() == "spoolman" and url and url != _sources.BAMBU_KEY else ""


def _opener(plater):
    """The host's call that opens a project file, when it has one (OrcaSlicer 2.5.3 has none)."""
    for name in ("load_project", "open_project"):
        found = getattr(plater, name, None)
        if callable(found):
            return found
    return None


def start_preview(post) -> None:
    """Refresh project from Spoolman / Review changes. UI thread: write a copy of the open project (unsaved changes
    included) to Spooler's folder, then compare it with Spoolman on a worker and post the plan."""
    def fail(code: str, detail: str = "") -> None:
        post({"type": "project_refresh", "ok": False, "error": code, "detail": detail[:200]})
    url = _spoolman_url()
    if not url:
        fail("no_spoolman")
        return
    _drop_snapshot()
    _prune_work()
    token = secrets.token_hex(8)
    snapshot = WORK_DIR / f"snapshot-{token}.3mf"
    installed = _installed_names()
    try:
        plater = orca.host.plater()
        project = str(_call(plater, "project_path") or "")
        WORK_DIR.mkdir(parents=True, exist_ok=True)
        if plater.export_3mf_copy(str(snapshot)) is False or not snapshot.is_file():
            raise RuntimeError("OrcaSlicer did not write the project copy")
    except Exception as exc:  # noqa: BLE001 - the host raises RuntimeError, ValueError or a permission error
        _core.log.warning("Refresh project: could not export the project: %s", exc)
        snapshot.unlink(missing_ok=True)
        fail("export", str(exc))
        return

    def worker() -> None:
        spools = _plate_check.plate_spools(url)
        if spools is None:
            snapshot.unlink(missing_ok=True)
            fail("spoolman")
            return
        try:
            project_cfg, embedded = read_project(snapshot)
            result = plan(project_cfg, embedded, spools)
            result.update(display_repairs(project_cfg, embedded, spools, installed))
        except (OSError, ValueError, KeyError, zipfile.BadZipFile, RecursionError) as exc:
            _core.log.warning("Refresh project: could not read the project copy: %s", exc)
            snapshot.unlink(missing_ok=True)
            fail("read", str(exc))
            return
        with _project_lock:
            _state.update(token=token, snapshot=snapshot, project=project, plan=result)
        post({"type": "project_refresh", "ok": True, "token": token, "project": Path(project).name if project else "",
              "fields": chosen_fields(), "slots": result["slots"], "colours": result["colours"],
              "names": result["names"]})

    _filament_profiles.spawn(worker, name="spooler-project-refresh")


def _installed_names() -> set | None:
    """The casefolded names of OrcaSlicer's filament presets (UI thread), or None when they can't be read."""
    try:
        filaments = orca.host.preset_bundle().filaments
        return {str(filaments.preset(i).name).casefold() for i in range(filaments.size())}
    except Exception as exc:  # noqa: BLE001 - presets still loading: no preset is renamed this time
        _core.log.info("Refresh project: could not read OrcaSlicer's filament presets: %s", exc)
        return None


def start_apply(data: dict, post) -> None:
    """Save refreshed copy: write the copy with the chosen settings and display repairs ({"token", "fields",
    "repairs"}). UI thread; the copy is written on a worker."""
    fields = [f for f in FIELDS if f in (data.get("fields") if isinstance(data.get("fields"), list) else [])]
    repairs = [r for r in REPAIRS if r in (data.get("repairs") if isinstance(data.get("repairs"), list) else [])]
    with _project_lock:
        current = data.get("token") == _state["token"] and _state["plan"] is not None
        snapshot, result, project = _state["snapshot"], _state["plan"], _state["project"]
    if not current:
        post({"type": "project_refresh_done", "ok": False, "error": "stale"})
        return
    if not fields and not repairs:
        post({"type": "project_refresh_done", "ok": False, "error": "none"})
        return
    if fields:
        _core.update_settings({"project_fields": fields})   # the opened-project check compares these from now on
    try:
        can_open = _opener(orca.host.plater()) is not None
    except Exception:  # noqa: BLE001 - no plater: the copy is still saved
        can_open = False

    def worker() -> None:
        dst = out_path(project)
        try:
            count = write_refreshed(Path(snapshot), dst, result, fields, repairs=repairs)
        except NothingToChange:
            post({"type": "project_refresh_done", "ok": False, "error": "none"})
            return
        except (OSError, ValueError, KeyError, zipfile.BadZipFile, RecursionError) as exc:
            _core.log.warning("Refresh project: could not write the refreshed copy: %s", exc)
            post({"type": "project_refresh_done", "ok": False, "error": "write", "detail": str(exc)[:200]})
            return
        _drop_snapshot()
        with _project_lock:
            _state["banner"] = None
        _core.log.info("Refresh project: saved a refreshed copy with %d settings changed as %s", count, dst.name)
        post({"type": "project_refresh_done", "ok": True, "path": str(dst), "name": dst.name, "count": count,
              "can_open": can_open})

    _filament_profiles.spawn(worker, name="spooler-project-refresh")


def _own_copy(path: object) -> Path | None:
    """path when it is a refreshed copy in Spooler's folder (a .3mf right in it), else None."""
    if not isinstance(path, str) or not path:
        return None
    try:
        real = Path(os.path.realpath(path))
        folder = Path(os.path.realpath(OUT_DIR))
    except (OSError, ValueError):
        return None
    return real if real.suffix.lower() == ".3mf" and real.parent == folder and real.is_file() else None


def open_copy(data: dict) -> dict:
    """Open the refreshed copy in OrcaSlicer, where the host can (UI thread); else say it can't."""
    path = _own_copy(data.get("path"))
    if path is None:
        return {"type": "project_refresh_open", "ok": False, "error": "gone"}
    try:
        opener = _opener(orca.host.plater())
        if opener is None:
            return {"type": "project_refresh_open", "ok": False, "error": "no_open"}
        opener(str(path))
    except Exception as exc:  # noqa: BLE001 - the host's own error, shown as it is
        _core.log.warning("Refresh project: could not open the refreshed copy: %s", exc)
        return {"type": "project_refresh_open", "ok": False, "error": "open", "detail": str(exc)[:200]}
    return {"type": "project_refresh_open", "ok": True}


def show_folder() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    _plate_check.open_url(OUT_DIR.as_uri())


def cancel() -> None:
    """The preview closed without applying: its snapshot goes."""
    _drop_snapshot()


# ---- The check when a project opens --------------------------------------------------------------------------------

def _page():
    with _plate_check._plate_lock:
        return _plate_check._plate.get("page")


def _post_banner(page=None) -> None:
    page = page or _page()
    if page is None:
        return
    with _project_lock:
        banner = _state["banner"]
    try:
        page.post_message({"type": "project_banner", "banner": banner})
    except Exception as exc:  # noqa: BLE001 - the tab closed meanwhile
        _core.log.debug("Could not post the project banner: %s", exc)


def replay(page) -> None:
    """A tab that just loaded shows a banner raised before it was there."""
    with _project_lock:
        if _state["banner"] is None:
            return
    _post_banner(page)


def dismiss() -> None:
    with _project_lock:
        _state["banner"] = None


def on_project_opened() -> None:
    """ProjectOpened (UI thread): with the check on and Spoolman set up, compare the chosen settings of the project
    just opened with Spoolman, off the UI thread, and raise a banner only when some differ. Nothing is changed."""
    with _project_lock:
        _state["opened"] += 1
        opened, had = _state["opened"], _state["banner"] is not None
        _state["banner"] = None
    if had:
        _post_banner()
    url = _spoolman_url()
    if not check_on() or not url:
        return
    fields = chosen_fields()
    if not fields:
        return
    try:
        bundle = orca.host.preset_bundle()
        project = {key: bundle.full_config_value(key) for key in CHECK_KEYS}
    except Exception as exc:  # noqa: BLE001 - presets still loading: no check this time
        _core.log.info("Refresh project: could not read the project's settings: %s", exc)
        return

    def worker() -> None:
        spools = _plate_check.plate_spools(url)
        if spools is None:
            return
        try:
            count = differences(plan(project, {}, spools), fields)
        except Exception:  # noqa: BLE001 - a check never stops OrcaSlicer opening a project
            _core.log.exception("Refresh project: the opened-project check failed")
            return
        with _project_lock:
            if count == 0 or _state["opened"] != opened:
                return   # nothing differs, or another project opened since
            _state["banner"] = {"count": count}
        _core.log.info("Refresh project: %d filament settings of the opened project differ from Spoolman", count)
        _post_banner()
        _plate_check.push_notice("info", _i18n.tr(NOTICE))

    _filament_profiles.spawn(worker, name="spooler-project-check")


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
