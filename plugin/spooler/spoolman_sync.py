# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Sending preset edits and calibrations back to Spoolman, on the server they belong to."""

import json
import re
import threading
import time

import orca

from . import filament_profiles as _filament_profiles

# --- Sending preset edits to Spoolman ----------------------------------------------------
# OrcaSlicer won't save over a plugin's preset (Save makes a separate user copy that stops
# following Spoolman), so edits made in its filament settings are sent from the Spooler tab
# instead: each changed setting goes into the filament's orca_settings field, in the section for
# the preset's printer, then the presets are rebuilt. The reload keeps the unsaved edits, which
# now match the preset, so none are left.


# --- Which server an operation belongs to ----------------------------------------------------
# Spoolman ids are only unique inside one server. An operation (a send, a card action, a booking,
# a refresh) pins the server it started on: every request it makes goes to that address, and once
# the source or address in the settings changes, its generation is stale and it stops before the
# next request, so ids and data read from server A are never written to server B, and an old
# answer doesn't update a page that now shows B.


class NotSent(RuntimeError):
    """Raised before a request left Spooler: Spoolman has certainly not applied it."""


class NoEdits(RuntimeError):
    """The filament settings hold no unsaved changes of a Spooler preset (none open, or none changed)."""


class VersionUnknown(RuntimeError):
    """Spoolman's version couldn't be read, so how it stores extra fields is unknown."""


class OriginChanged(NotSent):
    def __init__(self):
        super().__init__(_i18n.tr("The spool source changed in Settings while this ran, so Spooler stopped "
                            "before writing anything more. Try again."))


_origin: dict = {"key": None, "gen": 0}
_origin_lock = threading.Lock()
_op = threading.local()


def _origin_key(settings: dict) -> str:
    if _sources.parse_source(settings.get("spool_source")) == "bambu":
        return _sources.BAMBU_KEY
    return _sources.clean_url(settings.get("spoolman_url"))


def origin_tag(url: object) -> str:
    """The Spoolman address as kept in usage.json and history.json, and compared with: never its user name or
    password (they are only in the settings file)."""
    url = str(url or "")
    return url if not url or url == _sources.BAMBU_KEY else _peers.public_url(url)


def current_origin() -> tuple[str, int]:
    """(source key, generation): the Spoolman address (or "bambu") in the settings now, and a
    number that changes whenever it does. A change also drops what was read from the old one."""
    key = _origin_key(_core.get_settings())
    with _origin_lock:
        if key != _origin["key"]:
            if _origin["key"] is not None:
                _core.log.info("The spool source changed; dropping what was read from the old one")
                _core._spool_cache.update(url="", time=0.0, spools=[])
                _filament_profiles._profiles.update(names={}, gen=None)
                _auto.update(seen=None, sent=None, kept={})
            _origin.update(key=key, gen=_origin["gen"] + 1)
        return key, _origin["gen"]


def origin_live(origin: tuple | None) -> bool:
    return origin is not None and current_origin()[1] == origin[1]


class pinned_origin:
    """`with pinned_origin() as origin:` every spoolman_call in the block, on this thread, goes to
    the address the block started with and raises OriginChanged once the settings moved on.
    Nested blocks share the outer pin."""

    def __enter__(self) -> tuple[str, int]:
        self.outer = getattr(_op, "origin", None)
        if self.outer is None:
            _op.origin = current_origin()
        return _op.origin

    def __exit__(self, *exc) -> None:
        if self.outer is None:
            _op.origin = None


def spoolman_call(method: str, path: str, body: object = None) -> object:
    """One Spoolman API request with a JSON body and answer; raises urllib's errors, and
    OriginChanged inside a pinned_origin block whose server is no longer the one in Settings."""
    pinned = getattr(_op, "origin", None)
    if pinned is None:
        return _sources._spoolman_open(_sources.clean_url(_core.get_settings().get("spoolman_url")), path, method, body)
    if not origin_live(pinned):
        raise OriginChanged()
    if pinned[0] in ("", _sources.BAMBU_KEY):
        raise NotSent(_i18n.tr("Spoolman is not the spool source."))
    return _sources._spoolman_open(pinned[0], path, method, body)


def orca_items(text: str, key: str) -> list[str]:
    """A setting's values as config_value() writes them: numbers comma separated, text semicolon
    separated and, when it holds spaces or special characters, quoted with C escapes."""
    if key not in _filament_profiles.TEXT_KEYS:
        return [item.strip() for item in text.split(",")]
    try:
        return _plate_check.split_list(text, strict=True)
    except ValueError:
        raise RuntimeError(_i18n.tr("Could not read OrcaSlicer's presets.")) from None


def _same(first: list[str], second: list[str]) -> bool:
    """The same values, as text or as numbers ("99.5" and "99.5%"); one value stands for every
    nozzle variant, as in the presets."""
    if len(first) == 1:
        first = first * len(second)
    if len(second) == 1:
        second = second * len(first)
    return len(first) == len(second) and all(
        a == b or (_six_digits(a) is not None and _six_digits(a) == _six_digits(b)) for a, b in zip(first, second))


def _six_digits(text: str) -> str | None:
    """A number as OrcaSlicer keeps it, 6 significant digits ("0.03256789" is kept as 0.0325679)."""
    number = _filament_profiles._number(text)
    return None if number is None else f"{number:.6g}"


def edited_changes() -> tuple[str, dict]:
    """(preset name, {setting: (edited text, saved text)}) for the Spooler preset open in
    OrcaSlicer's filament settings. Call it on the UI thread; raises RuntimeError saying what to do."""
    filaments = orca.host.preset_bundle().filaments
    edited = filaments.get_edited_preset()
    if not edited.name.startswith(_filament_profiles.PROFILE_PREFIX) or _saved_of(filaments, edited.name) is None:
        raise NoEdits(_i18n.tr("Open a Spooler preset in OrcaSlicer's filament settings and change it first."))
    name = edited.name[len(_filament_profiles.PROFILE_PREFIX):]
    changes = unsaved_changes(filaments, edited.name)
    if not changes:
        raise NoEdits(_i18n.tr("{name} has no unsaved changes to send.", name=name))
    return name, changes


def _saved_of(filaments, name: str):
    """The saved preset behind the one open in the filament settings, when that is name; else None.
    find_preset() can't give it: for the selected preset it answers the edited copy, so a comparison
    with it never shows a change. The selected preset is the saved one the edited copy was made from."""
    saved = filaments.get_selected_preset()
    return saved if saved is not None and saved.name == name == filaments.get_edited_preset().name else None


def unsaved_changes(filaments, name: str) -> dict:
    """{setting: (edited text, saved text)} for preset name's unsaved edits; {} when it isn't the
    preset open in the filament settings or has none. UI thread."""
    saved = _saved_of(filaments, name)
    if saved is None:
        return {}
    edited = filaments.get_edited_preset()
    return {key: (edited.config_value(key), saved.config_value(key)) for key in edited.config_keys()
            if edited.config_value(key) != saved.config_value(key)}


def _orca_text(items: list, key: str) -> str:
    """Values as config_value() writes them (orca_items reads them back)."""
    if key not in _filament_profiles.TEXT_KEYS:
        return ",".join(items)
    escape = lambda v: v.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\r", "\\r")  # noqa: E731
    return ";".join(f'"{escape(v)}"' for v in items)


def spool_presets(spool: dict | None) -> list[dict]:
    """The OrcaSlicer presets a spool goes by, for Send to Spoolman: your own linked one first, then Spooler's
    preset of it for each printer the link doesn't fit. Each {"name", "label" (the printer), "linked", "where": (filament id,
    printer preset)}; a linked preset (when it fits the selected printer) is offered for that printer, and "own" says the
    link is the spool's own rather than its filament's. The one to pick first leads: the preset open in
    the filament settings, else the selected printer's."""
    filament = (spool or {}).get("filament") if isinstance(spool, dict) else None
    fid = filament.get("id") if isinstance(filament, dict) else None
    if fid is None:
        return []
    target = _filament_profiles._ui_snap.get("selected") or ""
    linked = _filament_profiles.spool_link(spool, target, _filament_profiles._ui_snap)
    first = [{"name": linked, "label": _peers.label_for_target(target), "linked": True, "where": (fid, target),
              "own": bool(_filament_profiles._link_text(spool))}] if linked else []
    out = []
    for key, name in _filament_profiles._profiles["names"].items():
        if key[0] == fid and (len(key) < 3 or key[2] == spool.get("id")):
            out.append({"name": _filament_profiles.PROFILE_PREFIX + name, "label": _peers.label_for_target(key[1]), "linked": False,
                        "where": (fid, key[1])})
    edited, selected = _filament_profiles._ui_snap.get("edited"), _filament_profiles._ui_snap.get("selected")
    # Spooler's presets for the printers the link doesn't fit follow the linked one.
    return first + sorted(out, key=lambda p: (p["name"] != edited, p["where"][1] != selected, p["name"].casefold()))


def sendable(spool_id: object) -> set[str] | None:
    """The names of a spool's presets Send to Spoolman has something to send for: unsaved edits, or a linked
    preset's saved settings that differ from Spooler's; a preset it would refuse with a reason (a link of
    this spool alone, say) counts, so the reason is still given. Reads the presets again first, so edits made since the page last asked
    count. None when that can't be told. UI thread."""
    try:
        if _sources.source() != "spoolman" or _moonraker.refresh_snapshot() is None:
            return None
    except Exception:
        _core.log.exception("Could not read OrcaSlicer's presets for a spool's detail")
        return None
    spool = _moonraker._spool_by_id(spool_id, _core._spool_cache.get("spools") or [])
    out = set()
    for pick in spool_presets(spool):
        try:
            if chosen_changes({"spool": spool_id, "preset": pick["name"]})[1]:
                out.add(pick["name"])
        except RuntimeError:
            out.add(pick["name"])
        except Exception:
            _core.log.exception("Could not tell whether %s has changes to send", pick["name"])
            out.add(pick["name"])
    return out


def chosen_changes(data: object) -> tuple[str, dict, tuple]:
    """(name, {setting: (value, base)}, (filament id, printer preset) for a linked preset, else None) for Send to Spoolman on the preset
    picked in a spool's detail: its unsaved edits when it is the preset open in OrcaSlicer's filament
    settings and has some; else, for your own linked preset, its saved settings that differ from the
    preset Spooler would make (a Spooler preset's saved settings come from Spoolman: {}). UI thread."""
    data = data if isinstance(data, dict) else {}
    full = data.get("preset") if isinstance(data.get("preset"), str) else ""
    spool = _moonraker._spool_by_id(data.get("spool"), _core._spool_cache.get("spools") or [])
    pick = next((p for p in spool_presets(spool) if p["name"] == full), None) if full else None
    if pick is None:
        raise RuntimeError(_i18n.tr("That preset is no longer one of this spool's. Refresh, then send it again."))
    if pick.get("own"):
        # Spoolman keeps settings on the filament, shared by every spool of it: a link of this spool
        # alone must not change the others' presets.
        raise RuntimeError(_i18n.tr("{name} is linked to this spool only, and Spoolman keeps settings on the filament every "
                              "spool of it shares; nothing was sent. Save your changes in the preset itself, or link "
                              "the filament instead.", name=full))
    name = full[len(_filament_profiles.PROFILE_PREFIX):] if full.startswith(_filament_profiles.PROFILE_PREFIX) else full
    filaments = orca.host.preset_bundle().filaments
    changes = unsaved_changes(filaments, full)
    if not pick["linked"]:
        return name, changes, None  # a Spooler preset: send_changes finds its filament and printer by name
    if changes:
        return name, changes, pick["where"]
    if not pick["where"][1]:
        raise RuntimeError(_i18n.tr("Select a printer in OrcaSlicer first, then send again."))
    preset = filaments.find_preset(full)
    base = _filament_profiles.build_preset(spool["filament"], name, pick["where"], _filament_profiles._ui_snap, _filament_profiles.presets_settings(),
                        _core._spool_cache.get("spools") or []) if preset is not None else None
    if base is None:
        raise RuntimeError(_i18n.tr("{name} can't be compared with a Spooler preset for this printer; nothing was sent.", name=name))
    for key in sorted(_filament_profiles.ORCA_SETTINGS_KEYS & set(base)):
        value, was = preset.config_value(key), base[key]
        was = was if isinstance(was, list) else orca_items(str(was), key)
        if value is not None and not _same(orca_items(value, key), was):
            changes[key] = (value, _orca_text(was, key))
    return name, changes, pick["where"]


# Spoolman versions whose behaviour a write depends on, read from Spoolman's own source:
# from 0.22.0 a spool PATCH merges extra fields. Filament PATCH replaces them until 0.26.0,
# when both also accept null to remove a key. For spool weights,
# since at least 0.18.0 PUT spool/<id>/use adds use_weight to used_weight in one SQL UPDATE,
# clamped at 0, whatever its sign.
SPOOLMAN_EXTRA_MERGE = (0, 26, 0)  # merged, and null empties a key
SPOOLMAN_EXTRA_PARTIAL = (0, 22, 0)  # only spools merge individual fields
SPOOLMAN_ATOMIC_USE = (0, 18, 0)
_versions: dict = {}


def spoolman_version(fresh: bool = False) -> tuple | None:
    """The pinned (or configured) Spoolman's version as (major, minor, patch); None when it can't
    be read. Cached per address and source generation; fresh reads it again, for a write whose
    shape depends on it (Spoolman can be up- or downgraded while OrcaSlicer runs)."""
    pinned = getattr(_op, "origin", None) or current_origin()
    if pinned in _versions and not fresh:
        return _versions[pinned]
    try:
        info = spoolman_call("GET", "info")
    except OriginChanged:
        raise
    except Exception as exc:
        _core.log.info("Could not read Spoolman's version: %s", exc)
        return None
    found = re.match(r"v?(\d+)\.(\d+)\.(\d+)", str((info or {}).get("version") or "") if isinstance(info, dict) else "")
    version = tuple(int(part) for part in found.groups()) if found else None
    _versions[pinned] = version
    return version


def spoolman_at_least(minimum: tuple, fresh: bool = False) -> bool:
    version = spoolman_version(fresh)
    return version is not None and version >= minimum


_MISSING = object()


def merge_settings(base: dict, local: dict, remote: dict, target: str) -> tuple[dict, set]:
    """Three-way merge of orca_settings objects ({section: {setting: value}}): the changes from
    base (what this send read first) to local (what it wants) applied to remote (what Spoolman
    holds now), removals included. A setting Spoolman changed meanwhile to something else is
    left as Spoolman has it and returned as a conflict. target's section stays last."""
    merged = json.loads(json.dumps(remote))
    conflicts: set = set()
    for name in dict.fromkeys([*base, *local]):
        old, new, now = base.get(name, _MISSING), local.get(name, _MISSING), remote.get(name, _MISSING)
        if old == new:
            continue
        if all(isinstance(v, dict) or v is _MISSING for v in (old, new, now)):
            old, new = ({} if old is _MISSING else old), ({} if new is _MISSING else new)
            section = dict({} if now is _MISSING else now)
            for key in dict.fromkeys([*old, *new]):
                was, want = old.get(key, _MISSING), new.get(key, _MISSING)
                if was == want:
                    continue
                has = section.get(key, _MISSING)
                if has != was and has != want:
                    conflicts.add(key)
                elif want is _MISSING:
                    section.pop(key, None)
                else:
                    section[key] = want
            if section or now is not _MISSING:
                merged[name] = section
        elif now == old or now == new:
            if new is _MISSING:
                merged.pop(name, None)
            else:
                merged[name] = new
        else:
            conflicts.update(new if isinstance(new, dict) else [name])
    if target in merged:
        merged[target] = merged.pop(target)
    return merged, conflicts


def send_changes(name: str, changes: dict, snapshot: dict, where: tuple | None = None, origin: tuple | None = None,
                 colours: bool = False) -> str:
    """Write a Spooler preset's changed settings into its filament's orca_settings field, in the
    section for the preset's printer, and rebuild the presets. Returns what happened, for the user.
    where, (filament id, printer preset), is for a preset that isn't Spooler's (one linked to a spool).
    Runs on a worker thread. Every request goes to the Spoolman the presets were built from.
    origin: the source the edits were read for (on the UI thread); a change since stops the send.
    colours: also write the sent settings to the other colours of the filament's vendor and material."""
    outer = getattr(_op, "origin", None)
    if origin is not None:
        _op.origin = origin   # pinned_origin below shares it: no request reaches a server the edits weren't read for
    try:
        return _send_pinned(name, changes, snapshot, where, colours)
    finally:
        _op.origin = outer


def _send_pinned(name: str, changes: dict, snapshot: dict, where: tuple | None, colours: bool = False) -> str:
    with pinned_origin() as origin:
        if not origin_live(origin):
            raise OriginChanged()
        if _filament_profiles._profiles.get("gen") not in (None, origin[1]):
            raise OriginChanged()
        return _send_changes(name, changes, snapshot, where, colours)


def _send_changes(name: str, changes: dict, snapshot: dict, where: tuple | None = None, colours: bool = False) -> str:
    fid, target = where or next((key[:2] for key, known in _filament_profiles._profiles["names"].items() if known == name), (None, ""))
    if fid is None:
        raise RuntimeError(_i18n.tr("{name} is no longer a Spooler preset. Refresh, then send it again.", name=name))
    sent, kept, other = _write_filament(fid, target, name, changes, where is None)
    group, shared, missed = "", [], []
    if colours and sent:
        # Cost is per spool and often differs by colour: never copied.
        group, shared, missed = _write_colours(fid, target, {key: changes[key] for key in sent if key != "filament_cost"})
    # Always, so the presets also take the values Spoolman kept. OrcaSlicer's reload keeps every
    # unsaved edit, so a kept setting's edit stays unsaved for the user to send again or discard.
    _auto["kept"][name] = set(kept)
    result = _peers.load_spools_synced(snapshot) or {}
    rebuild_error = (result.get("profiles") or {}).get("error") if result.get("ok") else result.get("error")
    notes = []
    if sent:
        notes.append(_i18n.tr("Sent {settings} to Spoolman for {name}.", settings=", ".join(sent), name=name))
    if shared:
        notes.append(_i18n.tr("Also sent them to {n} other colours of {group}: {names}.",
                              n=len(shared), group=group, names=", ".join(shared)))
    if missed:
        notes.append(_i18n.tr("Not sent to {names}: Spoolman could not be read or changed for them; see the log.",
                              names=", ".join(missed)))
    if kept and where is not None:  # your own preset isn't rebuilt from Spoolman: it keeps your value
        notes.append(_i18n.tr("Kept Spoolman's newer value for {fields}: it changed there while you were editing.",
                        fields=", ".join(kept)))
    elif kept:
        notes.append(_i18n.tr("Kept Spoolman's newer value for {settings}: the preset now has it, and your "
                        "change stays unsaved; send again to use yours, or discard it.", settings=", ".join(kept)))
    if other:
        notes.append(_i18n.tr("Not sent: {settings}. Spoolman's {field} field holds only "
                        "calibration settings; colour, vendor, material and name come from its own fields.",
                        settings=", ".join(other), field=_filament_profiles.ORCA_SETTINGS_FIELD))
    if rebuild_error:
        notes.append(_i18n.tr("The presets were not rebuilt: {error}", error=rebuild_error))
    return _i18n._sentences(notes)


def _write_filament(fid: int, target: str, name: str, changes: dict, check_saved: bool,
                    kind: tuple | None = None) -> tuple[list, list, list]:
    """Write changes into one filament's orca_settings section for target (and its own Spoolman fields): (sent, kept,
    other). check_saved: a saved value that differs from what Spoolman gives the preset now was changed in Spoolman
    meanwhile, and is kept (a Spooler preset's own filament). kind: the (vendor, material) the filament must still
    have, or nothing is written (another colour of it). Only orca_settings and the native fields are written: the
    colour, name, comment, lot and spools stay as they are."""
    def read_filament() -> dict:
        value = spoolman_call("GET", f"filament/{int(fid)}")
        if not isinstance(value, dict) or _editor._pos_int(value.get("id")) != fid:
            raise RuntimeError(_i18n.tr(_editor.EDITOR_INVALID, field="id"))
        return value

    filament = read_filament()
    if kind is not None and filament_kind(filament) != kind:
        raise NotSent(f"filament {fid} is no longer the same vendor and material")
    base = _filament_profiles.orca_settings_data(filament)
    data = _filament_profiles.orca_settings_data(filament)
    if data is None:  # Never overwrite what can't be read back.
        raise RuntimeError(_i18n.tr("The {field} field of {name}'s filament isn't a JSON object; "
                              "fix it in Spoolman, then send again.", field=_filament_profiles.ORCA_SETTINGS_FIELD, name=name))
    # What Spoolman gives this printer now; a setting that differs from what the preset was made
    # from was changed in Spoolman meanwhile, and Spoolman's value is kept.
    # With the G-code setting as the presets use it: the preset's notices (a key skipped) say what a sync says.
    now = _filament_profiles.profile_preset(filament, name, "", target, gcode=bool(_filament_profiles.presets_settings().get("gcode")))
    section, native, sent, kept, other = {}, {}, [], [], []
    for key, (text, saved) in sorted(changes.items()):
        if key not in _filament_profiles.ORCA_SETTINGS_KEYS:
            other.append(key)
        elif check_saved and key in now and not _same(now[key], orca_items(saved or "", key)):
            # A Spooler preset's saved value is what Spoolman gave it: another value means Spoolman
            # changed since. Your own linked preset's saved value is yours, so it says nothing of that.
            kept.append(key)
        elif key in _filament_profiles.NATIVE_KEYS and native_value(key, text, filament) is not None:
            native[_filament_profiles.NATIVE_KEYS[key]] = native_value(key, text, filament)
            sent.append(key)
        else:
            items = orca_items(text, key)
            section[key] = items[0] if len(items) == 1 else items
            sent.append(key)
    patch = dict(native)
    if native:
        # A copy in orca_settings would hide the Spoolman field from this printer's preset.
        low = target.lower()
        for name_, values in data.items():
            if isinstance(values, dict) and (name_ == "*" or name_.lower() in low):
                for key in _filament_profiles.NATIVE_KEYS:
                    if _filament_profiles.NATIVE_KEYS[key] in native:
                        values.pop(key, None)
    if section or (native and _filament_profiles.orca_settings_data(filament) != data):
        if _filament_profiles.ORCA_SETTINGS_FIELD not in {field["key"] for field in spoolman_call("GET", "field/filament")}:
            spoolman_call("POST", f"field/filament/{_filament_profiles.ORCA_SETTINGS_FIELD}",
                          {"name": "Orca settings", "field_type": "text"})
        if section:  # Last, so it beats any other section that matches the printer.
            data[target] = {**data.pop(target, {}), **section}
        # Read again just before writing and merge: a setting or field changed in Spoolman since
        # the first read is kept. This narrows the window but isn't atomic: Spoolman has no
        # precondition for a PATCH, so a change landing between this read and the PATCH can
        # still be overwritten (only orca_settings itself on a Spoolman that merges extra).
        fresh = read_filament()
        remote = _filament_profiles.orca_settings_data(fresh)
        if remote is None:
            raise RuntimeError(_i18n.tr("The {field} field of {name}'s filament changed in Spoolman "
                                  "and isn't a JSON object now; fix it in Spoolman, then send again.",
                                  field=_filament_profiles.ORCA_SETTINGS_FIELD, name=name))
        data, clashes = merge_settings(base, data, remote, target)
        for key in clashes:
            if key in sent:
                sent.remove(key)
                kept.append(key)
                native.pop(_filament_profiles.NATIVE_KEYS.get(key), None)
                patch.pop(_filament_profiles.NATIVE_KEYS.get(key), None)
        kept.sort()
        value = json.dumps(json.dumps(data))
        version = spoolman_version(fresh=True)
        if version is None:
            # Unknown, it could replace the whole map or merge it: write nothing rather than guess.
            raise VersionUnknown(_i18n.tr(_editor.EDITOR_NO_VERSION))
        patch["extra"] = _editor._extra_patch({_filament_profiles.ORCA_SETTINGS_FIELD: value}, fresh, version, filament=True)
    if patch:
        spoolman_call("PATCH", f"filament/{int(fid)}", patch)
    return sent, kept, other


# --- Other colours of the same filament ------------------------------------------------------
# Spoolman keeps each colour of a vendor's material as its own filament (Polymaker PLA Matte Red, Blue...).
# Send to Spoolman and a confirmed prompt can, when asked each time, also write the sent settings to the
# other colours in the spool list, matched by vendor and material with case and spacing ignored.


def _fold(value: object) -> str:
    return " ".join(str(value or "").split()).casefold()


def filament_kind(filament: object) -> tuple | None:
    """(vendor, material) folded for comparison; None when either is missing (it matches nothing)."""
    if not isinstance(filament, dict):
        return None
    vendor = filament.get("vendor")
    kind = (_fold(vendor.get("name") if isinstance(vendor, dict) else ""), _fold(filament.get("material")))
    return kind if all(kind) else None


def colour_siblings(fid: object) -> tuple[str, tuple | None, list[dict]]:
    """(label "Vendor Material", kind, the other filaments of that vendor and material in the spool list)."""
    filaments: dict = {}
    for spool in _core.current_spools():
        filament = spool.get("filament") if isinstance(spool, dict) else None
        if isinstance(filament, dict) and _editor._pos_int(filament.get("id")):
            filaments.setdefault(filament["id"], filament)
    own = filaments.get(fid)
    kind = filament_kind(own)
    if kind is None:
        return "", None, []
    label = f"{str(own['vendor'].get('name')).strip()} {str(own.get('material')).strip()}"
    return label, kind, [f for i, f in sorted(filaments.items()) if i != fid and filament_kind(f) == kind]


def colour_info(fid: object) -> dict:
    """{"colours": n, "group": "Vendor Material"} for the page's "Also apply to other colours"; {} with none."""
    group, _kind, others = colour_siblings(fid)
    return {"colours": len(others), "group": group} if others else {}


def _colour_name(filament: dict) -> str:
    hex_ = str(filament.get("color_hex") or "").strip()
    return str(filament.get("name") or "").strip() or (f"#{hex_}" if hex_ else f"#{filament.get('id')}")


def _write_colours(fid: int, target: str, changes: dict) -> tuple[str, list, list]:
    """Write changes to the other colours of fid's vendor and material: (group, names written, names not)."""
    group, kind, others = colour_siblings(fid)
    shared, missed = [], []
    if not changes:
        return group, shared, missed
    for filament in others:
        name = _colour_name(filament)
        try:
            sent, _kept, _other = _write_filament(filament["id"], target, name, changes, False, kind)
        except OriginChanged:
            raise
        except Exception:
            _core.log.exception("Could not send the settings to %s (filament %s)", name, filament["id"])
            sent = []
        (shared if sent else missed).append(name)
    return group, shared, missed


def native_value(key: str, text: str, filament: dict) -> float | None:
    """The Spoolman field value for an OrcaSlicer setting kept in one: cost is per kg in
    OrcaSlicer and per spool in Spoolman."""
    items = orca_items(text, key)
    number = _filament_profiles._number(items[0]) if len(set(items)) == 1 else None
    if number is None or number <= 0:
        return None
    if key != "filament_cost":
        return number
    weight = _filament_profiles._num(filament.get("weight"))
    return round(number * weight / 1000, 6) if weight else None


# Edits made in OrcaSlicer reach Spoolman by themselves: every tick the open Spooler preset's
# unsaved calibration changes are read, and once they have stayed the same for a tick (so a value
# being typed isn't sent half done) they are sent. The same changes are never sent twice, so a
# setting Spoolman kept its own value for doesn't loop. "auto_send": false in the settings file
# turns it off; Send to Spoolman still works.
# Opening a project is not an edit: OrcaSlicer selects the installed preset of the project's first filament and puts
# the project's values over it as unsaved changes (PresetCollection::load_external_preset). "loaded" holds those
# values, {setting: text}, and each is left alone until it changes, when it is an edit like any other; None: take what
# is unsaved at the next read (Spooler was loaded after the project, or the project's presets couldn't be read).
# "hold": until when nothing is sent by itself, from ProjectClosed (a project being replaced) to ProjectOpened.
_auto: dict = {"seen": None, "sent": None, "busy": False, "kept": {}, "loaded": None, "hold": 0.0}
PROJECT_HOLD_SECONDS = 60.0   # a load that never reports ProjectOpened (failed, or a published 3MF) ends the hold


def project_closing() -> None:
    """ProjectClosed (UI thread): another project may be loading; send nothing by itself until it is open."""
    _auto.update(hold=time.monotonic() + PROJECT_HOLD_SECONDS, seen=None)


def project_opened() -> None:
    """ProjectOpened and NewProject (UI thread): the open preset's unsaved values now are the project's, not edits."""
    _auto.update(hold=0.0, seen=None, loaded=None)
    try:
        filaments = orca.host.preset_bundle().filaments
        changes = unsaved_changes(filaments, filaments.get_edited_preset().name)
    except Exception:
        _core.log.warning("Could not read the opened project's filament settings; the next read counts as the project's")
        return
    _auto["loaded"] = {key: new for key, (new, _old) in changes.items()}
    if changes:
        _core.log.info("The opened project changes %d settings of %s; they are not sent to Spoolman by themselves",
                       len(changes), filaments.get_edited_preset().name)


def auto_send(post) -> None:
    """Send settled preset edits to Spoolman. Call it on the UI thread."""
    if _auto["busy"] or _sources.source() != "spoolman" or not auto_send_on():
        return
    if _sources.source_failing():  # unreachable: wait for the next good read rather than report every tick
        return
    if _auto["hold"]:
        if time.monotonic() < _auto["hold"]:
            _auto["seen"] = None
            return
        _auto.update(hold=0.0, loaded=None)   # no ProjectOpened came: what is unsaved now is the project's
    try:
        name, changes = edited_changes()
    except NoEdits:
        _auto.update(seen=None, loaded={})   # nothing unsaved: whatever changes next is an edit
        return
    except Exception:
        _auto["seen"] = None   # unreadable: "loaded" stays as it is
        return
    loaded = {key: value[0] for key, value in changes.items()} if _auto["loaded"] is None else _auto["loaded"]
    # A project's value counts as long as it stays unsaved as it was; changed or discarded, it is gone for good.
    _auto["loaded"] = {key: text for key, text in loaded.items() if key in changes and changes[key][0] == text}
    # A setting Spoolman kept its own value for is only sent again by hand.
    kept = _auto["kept"].get(name, set())
    changes = {key: value for key, value in changes.items() if key in _filament_profiles.ORCA_SETTINGS_KEYS
               and key not in kept and _auto["loaded"].get(key) != value[0]}
    mark = (name, tuple(sorted((key, value[0]) for key, value in changes.items())))
    if not changes or mark == _auto["sent"] or mark != _auto["seen"]:
        _auto["seen"] = mark
        return
    _auto["sent"] = mark
    # Calibrated values follow "Save calibrated values to Spoolman": asked about (Ask), left
    # unsent (Never) or sent with the rest (Automatically). Sending only the other settings leaves
    # the calibrated ones in orca_settings as Spoolman has them: the send merges key by key.
    # "Confirm before saving preset changes" (off by default) holds every change for Save or Skip instead.
    mode, confirm = calibration_mode(), confirm_send_on()
    if mode == "never":
        changes = {key: value for key, value in changes.items() if key not in CALIBRATION_KEYS}
    held = {key: value for key, value in changes.items() if confirm or (mode == "ask" and key in CALIBRATION_KEYS)}
    changes = {key: value for key, value in changes.items() if key not in held}
    if held:
        offer_calibration(name, held, confirm)
    if not changes:
        return
    _core.log.info("Sending %s's edits to Spoolman", name)
    start_send(post, (name, changes), auto=True)


# Save on a Spooler preset makes a separate user copy (OrcaSlicer can't save over a plugin's
# preset). When that copy was made from a Spooler preset, its changed calibration settings are
# offered for Spoolman too (or sent, or left, as "save_calibration" says), so the next rebuild of
# the Spooler preset has them. The copy itself is left as it is.
_recent_filaments: list = []  # the filament presets picked last, newest last


def note_filament_selected(name: str) -> None:
    if name:
        _recent_filaments[:] = [n for n in _recent_filaments if n != name][-4:] + [name]


def saved_copy_changes(name: str) -> tuple[str, dict] | None:
    """(Spooler preset name, {setting: (copy's text, Spooler preset's text)}) for a user preset
    just saved from a Spooler preset, or None when it wasn't one or nothing calibrated changed.
    Call it on the UI thread."""
    if not name or name.startswith(_filament_profiles.PROFILE_PREFIX):
        return None
    filaments = orca.host.preset_bundle().filaments
    copy = filaments.find_preset(name)
    # The filament picked just before the save, not counting the copy (OrcaSlicer picks it
    # after saving): the preset that was being edited. Only a Spooler preset counts.
    before = [n for n in _recent_filaments if n != name]
    origin = before[-1] if before and before[-1].startswith(_filament_profiles.PROFILE_PREFIX) else ""
    spooler = filaments.find_preset(origin) if origin else None
    if copy is None or spooler is None:
        return None
    # A copy keeps what the Spooler preset inherits from, and the filament it was made for:
    # its vendor and colour, which Spooler sets from Spoolman. Another filament's preset
    # tweaked after picking this one doesn't pass.
    for key in ("inherits", "filament_vendor", "default_filament_colour"):
        if copy.config_value(key) != spooler.config_value(key) and not (
                key == "inherits" and copy.config_value(key) == origin):
            return None
    changes = {}
    for key in sorted(_filament_profiles.ORCA_SETTINGS_KEYS):
        mine, theirs = copy.config_value(key), spooler.config_value(key)
        if mine is not None and mine != theirs:
            changes[key] = (mine, theirs or "")
    return (origin[len(_filament_profiles.PROFILE_PREFIX):], changes) if changes else None


CALIBRATION_MODES = ("ask", "auto", "never")
# Units of the calibration values Spooler has its own Spoolman fields for, shown beside them.
# The calibrated values "Save calibrated values to Spoolman" holds back from unsaved edits.
# One read-modify-write of the waiting prompts and skips at a time: the UI thread adds prompts
# while a send's worker thread puts a failed one back.
_calib_lock = threading.Lock()
# Adaptive pressure advance's switch travels with its measurements: sent alone while they wait for Save or Skip, the
# rebuilt preset would turn it on with the measurements Spoolman had. Retraction stays an edit sent by itself.
CALIBRATION_KEYS = frozenset({"filament_flow_ratio", "pressure_advance", "filament_max_volumetric_speed",
                              "adaptive_pressure_advance", "adaptive_pressure_advance_model",
                              "adaptive_pressure_advance_bridges"})
# Units shown beside the values in a prompt (OrcaSlicer's own units for these settings).
CALIBRATION_UNITS = {
    **{key: unit for key, _label, unit in _filament_profiles.CALIBRATION_FIELDS.values() if unit},
    **dict.fromkeys((*_filament_profiles.BED_TEMP_KEYS, "nozzle_temperature", "nozzle_temperature_initial_layer",
                     "nozzle_temperature_range_low", "nozzle_temperature_range_high", "chamber_temperature",
                     "temperature_vitrification"), "°C"),
    **dict.fromkeys(("filament_retraction_speed", "filament_deretraction_speed", "filament_ironing_speed",
                     "slow_down_min_speed"), "mm/s"),
    **dict.fromkeys(("filament_retraction_length", "filament_z_hop", "filament_ironing_spacing",
                     "filament_ironing_inset", "filament_diameter", "filament_retract_lift_above",
                     "filament_retract_lift_below", "filament_retract_restart_extra", "filament_retraction_minimum_travel",
                     "filament_retract_length_toolchange", "filament_retract_restart_extra_toolchange",
                     "filament_wipe_distance", "filament_retraction_distances_when_cut"), "mm"),
    **dict.fromkeys(("fan_min_speed", "fan_max_speed", "overhang_fan_speed", "additional_cooling_fan_speed",
                     "filament_retract_before_wipe", "filament_retract_after_wipe"), "%"),
    "filament_density": "g/cm³", "slow_down_layer_time": "s", "filament_minimal_purge_on_wipe_tower": "mm³",
}


def parse_calibration_mode(value: object) -> str:
    return value if value in CALIBRATION_MODES else "ask"


def calibration_mode() -> str:
    """Save calibrated values to Spoolman: ask (the default), auto or never."""
    return parse_calibration_mode(_core.get_settings().get("save_calibration"))


def auto_send_on() -> bool:
    """Send unsaved edits of a Spooler preset to Spoolman by themselves (Settings > Source; on by default)."""
    return _core.parse_flag(_core.get_settings().get("auto_send"), True)


def confirm_send_on() -> bool:
    """Hold the changes Spooler would send by itself for Save or Skip (Settings > Source; off by default)."""
    return _core.parse_flag(_core.get_settings().get("confirm_send"), False)


def save_auto_send(value: object) -> None:
    if isinstance(value, bool):
        _core.update_settings({"auto_send": value})


def save_calibration_mode(value: object) -> None:
    if value in CALIBRATION_MODES:
        _core.update_settings({"save_calibration": value})


def _ask_origins(settings: dict) -> dict:
    """{preset name: the spool source its waiting change set is for} (calibration_origin; a name missing there
    was saved before sources were noted, and counts as the current one's)."""
    saved = settings.get("calibration_origin")
    return {str(k): v for k, v in saved.items() if isinstance(v, str)} if isinstance(saved, dict) else {}


def _asks(foreign: bool = False, settings: dict | None = None) -> dict:
    """Change sets waiting for Save or Skip, kept in the settings file so a restart doesn't lose
    them: {Spooler preset name: {setting: (new, old)}}, oldest first. Only the current spool source's:
    another server's preset of the same name is another filament (foreign: only the other sources')."""
    settings = _core.get_settings() if settings is None else settings
    saved = settings.get("calibration_asks")
    origins, here = _ask_origins(settings), origin_tag(current_origin()[0])
    asks = {}
    for name, changes in (saved.items() if isinstance(saved, dict) else ()):
        if (origins.get(str(name), here) != here) != foreign:
            continue
        if isinstance(changes, dict):
            asks[str(name)] = {str(key): (str(pair[0]), str(pair[1])) for key, pair in changes.items()
                               if isinstance(pair, (list, tuple)) and len(pair) == 2 and key in _filament_profiles.ORCA_SETTINGS_KEYS}
    return {name: changes for name, changes in asks.items() if changes}


def _edit_asks(edit) -> bool:
    """Change the current spool source's waiting change sets to edit(them now), the other sources' left as they are,
    in one locked read-modify-write of the settings file: a prompt another OrcaSlicer window added meanwhile is kept.
    True when saved."""
    # ponytail: one entry per preset name, so a set for a same-named preset on another server replaces it; key by
    # (source, name) if people keep calibrating on two servers at once.
    here = origin_tag(current_origin()[0])

    def change(now: dict) -> dict:
        asks = edit(_asks(settings=now))
        kept = {name: changes for name, changes in _asks(foreign=True, settings=now).items() if name not in asks}
        return {"calibration_asks": {name: {key: list(pair) for key, pair in changes.items()}
                                     for name, changes in {**kept, **asks}.items()},
                "calibration_origin": {**{name: tag for name, tag in _ask_origins(now).items() if name in kept},
                                       **{name: here for name in asks}}}
    return _core.update_settings(change)


def calibration_asks() -> list[dict]:
    """The change sets waiting on the page, oldest first."""
    return [{"name": name, "changes": [{"key": key, "old": old, "new": new, "unit": CALIBRATION_UNITS.get(key, "")}
                                       for key, (new, old) in sorted(changes.items())],
             **({"edits": True} if set(changes) - CALIBRATION_KEYS else {}), **colour_info(_preset_filament(name))}
            for name, changes in _asks().items()]


def _preset_filament(name: str) -> object:
    """The Spoolman filament id of a Spooler preset, by its name; None when it isn't one now."""
    return next((key[0] for key, known in _filament_profiles._profiles["names"].items() if known == name), None)


def _calib_mark(changes: dict) -> dict:
    return {key: new for key, (new, _old) in changes.items()}


def _skipped(settings: dict) -> dict:
    """{preset name: skipped values}; {} when the settings file holds anything else there."""
    saved = settings.get("calibration_skipped")
    return saved if isinstance(saved, dict) else {}


def _post_asks() -> None:
    _plate_check.send_plate_message({"type": "calibration", "asks": calibration_asks()})


def offer_calibration(target: str, changes: dict, confirm: bool = False) -> None:
    """Put a change set up for Save or Skip on the page, unless it was skipped or is already
    waiting as it is. confirm: held by "Confirm before saving preset changes", which the notice says."""
    with _calib_lock:
        # Skipped values aren't asked about again until they change.
        if _skipped(_core.get_settings()).get(target) == _calib_mark(changes):
            return
        if _asks().get(target) == changes:
            return
        if not _edit_asks(lambda asks: {**{k: v for k, v in asks.items() if k != target}, target: changes}):
            _core.log.warning("The calibrated values of %s could not be kept for Save or Skip", target)
            return   # not saved: no notice pointing at a prompt the page won't show
    if confirm:
        _plate_check.push_notice("info", _i18n.tr("Spooler: {name} has preset changes waiting for you. Open Spooler to save "
                                                  "them to Spoolman or skip them.", name=target))
    else:
        _plate_check.push_notice("info", _i18n.tr("Spooler: {name} has new calibrated values. Open Spooler to save them to "
                               "Spoolman or skip them.", name=target))
    _post_asks()


def send_saved_copy(name: str) -> None:
    """On PresetSaved: offer a saved copy's calibration changes for Spoolman, or send them when
    the setting says so. Never raises."""
    try:
        mode = calibration_mode()
        if _sources.source() != "spoolman" or mode == "never":
            return
        edits = saved_copy_changes(name)
        if edits is None:
            return
        if mode == "ask" or confirm_send_on():
            _core.log.info("%s was saved from %s; asking before sending its changes to Spoolman", name, edits[0])
            offer_calibration(*edits, mode != "ask")
            return
        _core.log.info("%s was saved from %s; sending its changes to Spoolman", name, edits[0])

        def done(result: dict) -> None:
            _plate_check.push_notice("info" if result.get("ok") else "warning", _i18n.tr("Spooler: {text}", text=result.get("text")))

        start_send(done, edits)
    except Exception:
        _core.log.exception("Could not send the saved copy %s to Spoolman", name)


def answer_calibration(data: dict, post) -> None:
    """The page's Save or Skip for one waiting change set. Save sends it the usual way (read again
    and merged just before writing); Skip remembers the values so the same ones aren't asked again."""
    name = str(data.get("name") or "")
    skip = data.get("type") == "calibration_skip"
    colours = data.get("colours") is True   # also to the other colours of its vendor and material, ticked on the page
    with _calib_lock:
        changes = _asks().get(name)
        if changes is not None:
            if not _edit_asks(lambda asks: {k: v for k, v in asks.items() if k != name}):
                # Not saved: the prompt would come back after the values were sent; nothing is sent, it stays.
                post({"type": "sent", "ok": False, "text": _i18n.tr("Could not save the settings.")})
                post({"type": "calibration", "asks": calibration_asks()})
                return
            if skip:
                _core.update_settings(lambda now: {"calibration_skipped": {
                    **_skipped(now), name: _calib_mark(changes)}})
    if changes is None or skip:
        if not skip:   # saved or skipped in another OrcaSlicer window meanwhile: the page's Saving… ends, nothing to say
            post({"type": "sent", "ok": True, "text": ""})
        post({"type": "calibration", "asks": calibration_asks()})
        return

    tag = origin_tag(current_origin()[0])

    def done(result: dict) -> None:
        # On the worker thread, while the UI thread may be adding a prompt: hence the lock.
        with _calib_lock:
            if not result.get("ok"):
                # Not written: still waiting, unless a newer set replaced it, or Settings moved to another server
                # (it would be kept as that server's).
                if origin_tag(current_origin()[0]) == tag:
                    _edit_asks(lambda asks: asks if name in asks else {**asks, name: changes})
            elif name in _skipped(_core.get_settings()):
                _core.update_settings(lambda now: {"calibration_skipped": {
                    k: v for k, v in _skipped(now).items() if k != name}})
        post(result)
        post({"type": "calibration", "asks": calibration_asks()})

    start_send(done, (name, changes), colours=colours)


def start_send(post, edits: tuple | None = None, auto: bool = False, chosen: dict | None = None,
               colours: bool = False) -> None:
    """Send preset changes to Spoolman: edits (name, changes), else those of the preset picked on the
    page (chosen: {"spool", "preset"}), else the unsaved changes of the Spooler preset open in
    OrcaSlicer. Call it on the UI thread, where the presets are read; post() gets {"type": "sent",
    "ok": ..., "text": ...} when it is done. colours (or chosen's "colours": true): also write the sent settings to
    the other colours of the filament's vendor and material."""
    where = None
    colours = colours or (isinstance(chosen, dict) and chosen.get("colours") is True)
    try:
        origin = current_origin()   # the source the edits and the spool are read for, here on the UI thread
        if _auto["busy"]:
            raise RuntimeError(_i18n.tr("Already sending to Spoolman; try again in a moment."))
        if _sources.source() != "spoolman":
            raise RuntimeError(_i18n.tr("Sending needs Spoolman as the source."))
        snapshot = _moonraker.refresh_snapshot()
        if snapshot is None:
            raise RuntimeError(_i18n.tr("Could not read OrcaSlicer's presets."))
        if chosen is not None:
            if _editor.stale_list(chosen):   # picked from a list of the source Settings left: its spool is another one
                raise RuntimeError(_i18n.tr(_editor.STALE_LIST))
            name, changes, where = chosen_changes(chosen)
            if not changes:
                text = _i18n.tr("{name} has no unsaved changes, and its saved settings match Spoolman: nothing to send.", name=name) \
                    if where else _i18n.tr("{name} has no unsaved changes to send.", name=name)
                post({"type": "sent", "ok": True, "text": text})
                return
        else:
            name, changes = edits or edited_changes()
    except Exception as exc:
        _core.log.warning("Send to Spoolman: %s", exc)
        if auto:
            _auto["sent"] = None  # so the next tick tries again
        post({"type": "sent", "ok": False, "text": str(exc)})
        return
    if not auto:
        _auto["kept"].pop(name, None)

    def worker():
        try:
            text, ok = send_changes(name, changes, snapshot, where, origin, colours), True
        except Exception as exc:
            _core.log.exception("Sending %s to Spoolman failed", name)
            text, ok = _rfid._spoolman_error(exc), False
            # The next tick tries again, but not after an unreadable version: that would fail and
            # report every 10 s. The same edits are then sent again only by hand or once they change.
            if auto and not isinstance(exc, VersionUnknown):
                _auto["sent"] = None
        finally:
            _auto["busy"] = False
        post({"type": "sent", "ok": ok, "text": text})

    _auto["busy"] = True
    try:
        _filament_profiles.spawn(worker)
    except Exception:
        _auto["busy"] = False   # no thread: never busy for good
        raise


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import core as _core  # noqa: E402
from . import editor as _editor  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
