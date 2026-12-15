# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Update check, links, and the filament check of the plate before a print."""

import json
import math
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from decimal import Decimal

import orca

from . import core as _core
from .filmatch import FILAMENT_FAMILIES, colour_diff, material_base  # noqa: F401  (shared with U1 Control and Kobra Control)


def is_newer(latest: str, current: str) -> bool:
    def parts(version):
        return tuple(int(n) for n in re.findall(r"\d+", version)[:3])

    return parts(latest) > parts(current)


def get_release() -> dict:
    """Return ``{"ok": True, "version": ..., "url": ...}`` or ``{"ok": False, "error": ...}``."""
    request = urllib.request.Request(
        _core.RELEASE_API,
        headers={
            "Accept": "application/vnd.github+json",
            "User-Agent": f"Spooler/{_core.PLUGIN_VERSION}",
        },
    )
    try:
        with urllib.request.urlopen(request, timeout=_core.TIMEOUT) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        if not isinstance(data, dict):
            raise ValueError(_i18n.tr("GitHub sent an answer Spooler doesn't understand"))
    except urllib.error.HTTPError as exc:
        if exc.code == 404:
            error = _i18n.tr("No published release found yet")
        else:
            error = _i18n.tr("GitHub returned HTTP {code}", code=exc.code)
    except urllib.error.URLError as exc:
        error = _sources.no_answer(exc, "GitHub")
    except Exception as exc:
        _core.log.exception("Update check failed")
        return {"ok": False, "error": str(exc)}
    else:
        version = str(data.get("tag_name", "")).lstrip("v")
        _core.log.info("Latest release is %s", version)
        url = data.get("html_url")
        # Only this project's own release pages are opened from Settings.
        url = url if isinstance(url, str) and url.startswith(_core.RELEASES_URL) else ""
        return {"ok": True, "version": version, "url": url}
    _core.log.warning("Update check failed: %s", error)
    return {"ok": False, "error": error}


def open_url(url: str, notify: bool = True) -> bool:
    """Open url in the system browser (or file manager). notify=False on a worker thread: no OrcaSlicer dialog there,
    the caller reports the failure itself. Never launched with a user name and password in it (owner, 2026-12-09):
    they would land in the browser's history and the process list; the browser asks for the login instead."""
    url = shown = _core.split_auth(url)[0]
    _core.log.info("Opening %s", shown)
    try:
        if sys.platform == "win32":
            # What OrcaSlicer itself does (ShellExecute): inside its Python, webbrowser.open can
            # report success on Windows without opening anything.
            try:
                os.startfile(url)
                return True
            except OSError:
                _core.log.warning("os.startfile could not open %s, trying webbrowser", shown)
        if webbrowser.open(url):
            return True
        # webbrowser reports "no browser available" (common on Linux) by returning
        # False rather than raising.
        _core.log.warning("No web browser could be launched for %s", shown)
        message = _i18n.tr("No web browser could be launched. Open this address yourself:\n{url}", url=shown)
    except Exception as exc:
        _core.log.exception("Could not open the browser")
        message = _i18n.tr("Could not open the browser: {error}", error=exc)
    if notify:
        orca.host.ui.message(message, title=_core.PLUGIN_NAME, icon="error")
    return False


def open_search(query: object) -> None:
    if isinstance(query, str) and query.strip():
        terms = urllib.parse.quote_plus(query.strip()[:_core.MAX_QUERY])
        open_url(_core.SEARCH_URL.format(query=terms))


def read_tail(path: str) -> list[str]:
    size = os.path.getsize(path)
    with open(path, "rb") as handle:
        handle.seek(max(0, size - _core.TAIL_BYTES))
        return handle.read().decode("utf-8", "replace").splitlines()


def usage_values(values: str) -> list[float | None]:
    """Parse each comma-separated field in place so a missing reading cannot shift the following reel."""
    def grams(field: str) -> float | None:
        try:
            value = float(field)
        except ValueError:
            return None
        return value if math.isfinite(value) and value >= 0 else None

    return [grams(field) for field in values.split(",")] if values else []


def parse_usage(lines: list[str]) -> list[float | None]:
    """Grams per slot in the last footer, keeping a place for each missing or invalid value."""
    for line in reversed(lines):
        if line.startswith("; filament used [g] ="):
            return usage_values(line.split("=", 1)[1].strip())
    return []


def split_list(value: object, *, strict: bool = False) -> list[str]:
    """Keep slot order and empty fields. Writers must reject an ambiguous suffix."""
    text = "" if value is None else str(value)
    if '"' not in text:
        return [item.strip() for item in text.split(";")]

    # Consume exactly one complete field and its separator, even for the last field.
    field = re.compile(r'(?:\s*"((?:[^"\\]|\\.)*)"\s*|([^;"]*));')
    escapes = {r'\"': '"', r"\\": "\\", r"\n": "\n", r"\r": "\r"}  # spoolman_sync._orca_text
    text += ";"
    items = []
    pos = 0
    while pos < len(text):
        match = field.match(text, pos)
        if not match:
            if strict:
                raise ValueError("Malformed OrcaSlicer text list")
            # Broken quoting makes the remaining boundaries uncertain. Never shift a later spool up.
            return items + [""] * text.count(";", pos)
        quoted, plain = match.groups()
        items.append(plain.strip() if quoted is None else
                     re.sub(r"\\.", lambda m: escapes.get(m[0], m[0]), quoted))
        pos = match.end()
    return items


def plate_slots(ctx, grams: list[float | None]) -> list[dict]:
    """Every filament slot the slicer reports, with how much of it this plate uses."""
    names = split_list(ctx.config_value("filament_settings_id"))
    colours = split_list(ctx.config_value("filament_colour"))
    materials = split_list(ctx.config_value("filament_type"))
    vendors = split_list(ctx.config_value("filament_vendor"))
    ams = "bambu" in str(ctx.config_value("printer_model") or "").lower()

    def at(items: list[str], i: int) -> str:
        return items[i] if i < len(items) else ""

    return [
        # Slicing, usage_plan and slice_fill all select slots by testing grams > 0.
        {"n": i + 1, "grams": used or 0.0, "preset": at(names, i), "colour": at(colours, i),
         "material": at(materials, i), "vendor": at(vendors, i), "ams": ams,
         **({"missing_grams": True} if used is None else {})}
        for i, used in enumerate(grams)
    ]


def _norm(text: object) -> str:
    return re.sub(r"[^a-z0-9+]", "", str(text or "").lower())


def preset_label(preset: object) -> str:
    """A preset's name as shown: without "@printer" and without the "_local/<bundle>/" folder Spooler's own
    presets live in."""
    return re.sub(r"^_local/[^/]*/", "", str(preset or "").split("@")[0].strip())


def _mat_family(text: object) -> str:
    """Base polymer and its fibre: "PLA Matte", "PLA+" and "Silk PLA" are PLA; "PLA-CF" is PLACF; PETG is not PE."""
    words = re.findall(r"[A-Z]+", str(text or "").upper())
    base = next((w for w in words if w in FILAMENT_FAMILIES), None) or material_base(str(text or ""))
    base = {"NYLON": "PA", "PET": "PETG"}.get(base, base)
    return base + "".join(w for w in ("CF", "GF") if w in words[1:]) if base else ""


def _same_mat(slicer: object, spool: object) -> bool:
    """The same material family: variants match ("PLA" and "PLA Matte" or "PLA+"), other polymers don't
    (PE and PETG, PC and PCTG, PP and PPA-CF, PLA and PLA-CF)."""
    first = _mat_family(slicer)
    return bool(first) and first == _mat_family(spool)


def match_spools(slot: dict, spools: list[dict]) -> list[dict]:
    """Spools that could be what is loaded in a slot: same vendor and material, close colour."""
    wants_support = "support" in slot["preset"].lower()
    vendor = _norm(slot["vendor"])
    found = []
    for spool in spools:
        filament = spool.get("filament") or {}
        if spool.get("archived") or not isinstance(spool.get("remaining_weight"), (int, float)):
            continue
        if ("support" in str(filament.get("name", "")).lower()) != wants_support:
            continue
        if vendor and vendor != "generic":
            theirs = _norm((filament.get("vendor") or {}).get("name"))
            if not theirs or (vendor not in theirs and theirs not in vendor):
                continue
        if not _same_mat(slot["material"], filament.get("material")):
            continue
        distance = colour_diff(slot["colour"], filament.get("color_hex"))
        if distance is not None and distance <= _core.COLOUR_TOLERANCE:
            exact = _norm(slot["material"]) == _norm(filament.get("material"))
            found.append((distance, exact, spool))
    # An exact colour beats a near one, and an exact material beats a variant.
    pool = [item for item in found if item[0] <= 1] or found
    spools_left = [spool for *_, spool in [item for item in pool if item[1]] or pool]
    return sub_type_pick(spools_left, slot.get("sub_type"))


def _sub_key(text: object) -> str:
    """A filament name as the U1's sub type field holds it: u1control writes the Spoolman name
    with spaces (and ; = quotes) as "_", cut to 32 characters. "_" and spaces count as one."""
    return re.sub(r"[\s_;=\"']+", " ", str(text or "")).strip().casefold()


def sub_type_pick(spools: list[dict], sub: object) -> list[dict]:
    """The tied spools whose filament name is the printer's sub type, else all of them."""
    key = _sub_key(sub)
    if len(spools) < 2 or not key:
        return spools
    same = [s for s in spools if _sub_key(re.sub(r"[\s;=\"']+", "_",
                                                 str((s.get("filament") or {}).get("name") or "").strip())[:32]) == key]
    return same or spools


def group_slots(slots: list[dict]) -> list[dict]:
    """The groups of slots holding the same filament that this plate uses.

    The AMS moves on to another spool of the same filament when one runs out, so a group is
    one supply: its use is added together and compared with its spools' combined weight.
    """
    groups: dict[tuple, dict] = {}
    for slot in slots:
        missing = slot.get("missing_grams")
        key = (_norm(slot["preset"]), _norm(slot["vendor"]), _norm(slot["material"]),
               slot["colour"].lstrip("#").upper()[:6],
               # Only a Bambu AMS refills from another spool: elsewhere each slot is its own supply (owner, SPL-062).
               None if slot.get("ams") and not missing else slot.get("n"))
        group = groups.setdefault(key, {"slot": slot, "pool": 0, "used": []})
        group["pool"] += 1
        if slot["grams"] > 0 or missing:
            group["used"].append(slot)
    return [group for group in groups.values() if group["used"]]


def _grams_total(values, margin: int = 0) -> float:
    """Sum decimal grams before applying the margin. Keep floats in the plate and price APIs."""
    total = sum(Decimal(str(v)) if isinstance(v, float) else Decimal(v) for v in values)
    return float(total * (100 + margin) / 100)


def check_group(group: dict, spools: list[dict], margin: int) -> dict:
    """ok, mixed (depends which spools are loaded), barely, short, or unknown (no spool or mass)."""
    slot, pool = group["slot"], group["pool"]
    missing = slot.get("missing_grams")
    matches = [] if missing else match_spools(slot, spools)
    amounts = [used["grams"] for used in group["used"]]
    need = None if missing else _grams_total(amounts)
    result = {"slot": slot, "slots": [used["n"] for used in group["used"]], "need": need,
              "margin": margin, "pool": pool, "matches": len(matches), "status": "unknown",
              "ams": bool(slot.get("ams")), "ids": [spool.get("id") for spool in matches]}
    if not matches:
        return result
    padded = _grams_total(amounts, margin)
    weights = sorted((spool["remaining_weight"] for spool in matches), reverse=True)
    best, worst = _grams_total(weights[:pool]), _grams_total(weights[-pool:])
    if worst >= padded:
        status = "ok"
    elif best >= padded:
        status = "mixed"
    elif best >= need:
        status = "barely"
    else:
        status = "short"
    ranked = sorted(matches, key=lambda spool: spool["remaining_weight"], reverse=True)
    fullest = ranked[0]
    name = (fullest.get("filament") or {}).get("name") or ""
    total = sum(spool.get("initial_weight") or (spool.get("filament") or {}).get("weight") or 0
                for spool in ranked[:pool])
    # Leave price rounding exactly as it was, including the slicer's float sum.
    cost = _stats._cost(fullest, sum(amounts))
    result = {**result, "status": status, "have": best, "worst": worst, "padded": padded,
              "cost": cost, "name": name, "total": total,
              "spool_colour": (fullest.get("filament") or {}).get("color_hex")}
    if status == "short":
        result["swap"] = swap_spool(matches, spools, padded)
    result["dry"] = dry_check(fullest)
    return result


def _check_shared(results: list[dict], margin: int) -> None:
    """Warn if several independent slots would exhaust their only candidate. Loading is unknown."""
    by_id = {}
    for r in results:
        if r["ams"] or r["matches"] != 1:
            continue
        sid = r["ids"][0]
        if (type(sid) is int and sid > 0) or (isinstance(sid, str) and sid.strip()):
            by_id.setdefault(sid, []).append(r)
    for group in by_id.values():
        if len(group) < 2:
            continue
        have = group[0]["have"]
        amounts = [r["need"] for r in group]
        need = _grams_total(amounts)
        padded = _grams_total(amounts, margin)
        if have >= padded:
            continue
        shared = {"slots": [n for r in group for n in r["slots"]], "need": need, "padded": padded}
        for r in group:
            # Keep individual shortages and swap suggestions, and each slot's own cost.
            if r["status"] != "short":
                r.update(status="mixed" if have < need else "barely", shared=shared)


def dry_check(spool: dict) -> dict | None:
    """Set when a moisture-sensitive spool was dried too long ago or never: {"days": age or None}."""
    limit = _core.drying_days((spool.get("filament") or {}).get("material"))
    if limit <= 0:
        return None
    dried = _core.dried_date(spool)
    age = (_editor.today() - dried).days if dried else None
    return {"days": age} if age is None or age > limit else None


def loaded_spool_ids() -> set[str]:
    """Spools sitting in a printer slot: the live trays and the slots saved in Settings."""
    ids = {str(p_slot) for p in _printers.printers_cfg() for u in p["units"] for p_slot in u["slots"] if p_slot}
    snap = _live_updates.live_snapshot()
    for printer in snap["printers"]:
        for tray in [t for u in printer["units"] for t in u["trays"]] + [printer["ext"] or {}]:
            if tray.get("spool") is not None:
                ids.add(str(tray["spool"]))
    return ids


def swap_spool(matches: list[dict], spools: list[dict], padded: float) -> dict | None:
    """An unloaded spool of the same filament that covers the plate on its own: the use-first one,
    else the one with the least left that still suffices."""
    fids = {(m.get("filament") or {}).get("id") for m in matches} - {None}
    loaded = loaded_spool_ids()
    options = [s for s in spools if (s.get("filament") or {}).get("id") in fids and not s.get("archived")
               and str(s.get("id")) not in loaded and isinstance(s.get("remaining_weight"), (int, float))
               and s["remaining_weight"] >= padded]
    first = _core.use_first_id(spools)
    return min(options, key=lambda s: (first.get((s.get("filament") or {}).get("id")) != s.get("id"),
                                       s["remaining_weight"], s.get("id") or 0), default=None)


def fmt_grams(grams: float | None) -> str:
    if grams is None:
        return "? g"
    # The epsilon makes a half such as 296.15 round up, matching the slicer's own figure.
    grams += 1e-9
    return f"{_i18n.fmt_num(grams / 1000, 2)} kg" if grams >= 1000 else f"{_i18n.fmt_num(grams, 1)} g"


def _join(items: list[str]) -> str:
    return items[0] if len(items) == 1 else _i18n.tr(", ").join(items[:-1]) + _i18n.tr(" and ") + items[-1]


def slot_label(result: dict) -> str:
    slot, numbers = result["slot"], result["slots"]
    preset = preset_label(slot["preset"])
    named = preset or " ".join(part for part in (slot["vendor"], slot["material"]) if part)
    name = result.get("name") or " ".join(part for part in (named, slot["colour"]) if part)
    return _i18n.tr("slot {n} ({name})" if len(numbers) == 1 else "slots {n} ({name})",
              n=_join([str(n) for n in numbers]), name=name)


def _sentence(text: str) -> str:
    return text[:1].upper() + text[1:] + _i18n.tr(".")


def _need(result: dict) -> str:
    return _i18n.tr("needs {grams} of filament" if len(result["slots"]) == 1 else "need {grams} of filament together",
              grams=fmt_grams(result["need"]))


def _balance(result: dict) -> str:
    """Don't round a shortfall of one milligram up to the very threshold we warn about."""
    have = result["have"]
    target = result.get("shared", result)["padded" if result["status"] == "barely" else "need"]
    shown = fmt_grams(have)
    if have < target and shown == fmt_grams(target):
        return f"{_i18n.fmt_num(have, 3)} g"
    return shown


def _supply(result: dict) -> str:
    count, have = min(result["pool"], result["matches"]), _balance(result)
    if count == 1:
        return _i18n.tr("the spool has {have}", have=have)
    return _i18n.tr("the {count} spools have {have} between them", count=count, have=have)


def _tracked(result: dict) -> str:
    if result["matches"] >= result["pool"]:
        return ""
    return _i18n.tr(" (only {matches} of {pool} matching spools are in {source})",
              matches=result["matches"], pool=result["pool"], source=_sources.source_name())


def plate_notice(results: list[dict], cost: str = "") -> tuple[str, str] | None:
    """The one notification for a slice: ``("warning" | "info", text)``."""
    label, grams = slot_label, fmt_grams
    ams = any(r["ams"] for r in results)
    missing = [r for r in results if r["need"] is None]
    # Explain a shared candidate once, even though each affected slot has its own panel row.
    shared = {r["ids"][0]: {**r, **r["shared"]} for r in results if "shared" in r}
    warnings = [r for r in results if "shared" not in r] + list(shared.values())
    short = [r for r in results if r["status"] == "short"]
    mixed = [r for r in warnings if r["status"] == "mixed"]
    barely = [r for r in warnings if r["status"] == "barely"]

    def short_part(r: dict, prefix: str = "") -> str:
        text = _sentence(prefix + _i18n.tr("{slot} {need} but {supply}{tracked}",
                            slot=label(r), need=_need(r), supply=_supply(r), tracked=_tracked(r)))
        swap = r.get("swap")
        if swap:
            grams, location = _i18n.fmt_num(swap["remaining_weight"]), swap.get("location")
            text += (_i18n.tr(" Swap in spool {spool} ({location}, {grams} g).", spool=_rfid.spool_word(swap["id"], swap), location=location, grams=grams)
                     if location else _i18n.tr(" Swap in spool {spool} ({grams} g).", spool=_rfid.spool_word(swap["id"], swap), grams=grams))
        return text

    def mixed_part(r: dict, prefix: str = "") -> str:
        if "shared" in r:
            return short_part(r, prefix)
        count = min(r["pool"], r["matches"])
        if count == 1:
            body = _i18n.tr("of {matches} matching spools the fullest has {have} and "
                      "the smallest has {worst}, so make sure the right one is loaded",
                      matches=r["matches"], have=grams(r["have"]), worst=grams(r["worst"]))
        else:
            body = _i18n.tr("the {count} fullest of {matches} matching spools hold "
                      "{have} and the {count} smallest hold {worst}, "
                      "so make sure the right ones are loaded",
                      count=count, matches=r["matches"], have=grams(r["have"]), worst=grams(r["worst"]))
        return _sentence(prefix + _i18n.tr("{slot} {need}; {body}", slot=label(r), need=_need(r), body=body))

    def barely_part(r: dict, prefix: str = "") -> str:
        return _sentence(prefix + _i18n.tr("{slot} {need} ({padded} with the {margin}% margin) and {supply}{tracked}",
                                     slot=label(r), need=_need(r), padded=grams(r["padded"]), margin=r["margin"],
                                     supply=_supply(r), tracked=_tracked(r)))

    if short:
        kind, parts = "warning", [_i18n.tr("not enough filament loaded in the AMS." if ams else "not enough filament loaded.")]
        parts += [short_part(r) for r in short]
        parts += [mixed_part(r, _i18n.tr("also check: ")) for r in mixed]
        parts += [barely_part(r, _i18n.tr("also barely enough: ")) for r in barely]
    elif mixed:
        kind, parts = "warning", [_i18n.tr("not enough filament may be loaded in the AMS." if ams else
                                     "not enough filament may be loaded.")]
        parts += [mixed_part(r) for r in mixed]
        parts += [barely_part(r, _i18n.tr("also barely enough: ")) for r in barely]
    elif barely:
        kind, parts = "warning", [_i18n.tr("barely enough filament.")] + [barely_part(r) for r in barely]
    else:
        kind, parts = ("warning" if missing else "info"), []
        fine = [] if missing else [r for r in results if r["status"] == "ok"]
        unknown = [r for r in results if r["status"] == "unknown" and r["need"] is not None]
        if len(fine) > 3 or (fine and unknown):
            numbers = sorted(n for r in fine for n in r["slots"])
            parts.append(_i18n.tr("quantity OK for slots {slots}.", slots=_join([str(n) for n in numbers])))
        elif fine:
            parts.append(_i18n.tr("quantity OK."))
            parts += [_sentence(_i18n.tr("{slot} {need}, {supply}", slot=label(r), need=_need(r), supply=_supply(r)))
                      for r in fine]
        if unknown:
            many = sum(len(r["slots"]) for r in unknown) > 1
            sentence = _sentence(_i18n.tr("no spool found for {slots}, so they weren't checked" if many else
                                    "no spool found for {slots}, so it wasn't checked",
                                    slots=_join([label(r) for r in unknown])))
            parts.append(sentence if parts else sentence[:1].lower() + sentence[1:])
        if not parts and not missing:
            return None
    parts += [_sentence(_i18n.tr("{slot} {need}; {body}", slot=label(r), need=_need(r),
                                 body=_i18n.tr("Not checked"))) for r in missing]
    parts += [dry_part(r) for r in results if r.get("dry")]  # after the stock sentences, before the cost
    if cost:
        parts.append(cost)  # last, so fit_text drops it first
    return kind, _i18n.tr("Spooler: {text}", text=_i18n._sentences(parts))


def dry_part(r: dict) -> str:
    slot = r["slot"]
    name = r.get("name") or " ".join(p for p in (preset_label(slot["preset"]) or slot["material"], slot["colour"]) if p)
    which = _i18n.tr("slot {n}" if len(r["slots"]) == 1 else "slots {n}", n=_join([str(n) for n in r["slots"]]))
    days = r["dry"]["days"]
    if days is None:
        return _i18n.tr("{name} ({slots}) has no drying date.", name=name, slots=which)
    return _i18n.tr("{name} ({slots}) was last dried {days} day ago." if days == 1 else
              "{name} ({slots}) was last dried {days} days ago.", name=name, slots=which, days=days)


def cost_sentence(results: list[dict], code: str) -> str:
    """"About €1.23 of filament." from the matched spools' prices, or "" when none is known."""
    costs = [r["cost"] for r in results if isinstance(r.get("cost"), (int, float))]
    if not costs:
        return ""
    return _i18n.tr("About {cost} of filament.", cost=_i18n.fmt_money(sum(costs), code))


def fit_text(text: str, limit: int = _core.NOTICE_MAX) -> str:
    """Whole sentences only: what doesn't fit is dropped and counted, never cut mid-sentence."""
    if len(text) <= limit:
        return text
    # Chinese sentences end in "。" with no space after it.
    sentences = re.split(r"(?<=。)(?=.)" if _tab.text_language() == "zh-CN" else r"(?<=\.) ", text)
    for keep in range(len(sentences) - 1, 0, -1):
        note = _i18n.tr(" (+{count} more, see the log)", count=len(sentences) - keep)
        shown = _i18n._sentences(sentences[:keep])
        if len(shown) + len(note) <= limit:
            return shown + note
    return text[:limit - 1] + "\u2026"


_recent: dict[str, float] = {}
_plate: dict = {"payload": None, "slots": [], "margin": _core.DEFAULT_MARGIN, "page": None}


def is_repeat(text: str) -> bool:
    """True if this exact notice was shown moments ago, so re-slicing doesn't stack warnings."""
    now = time.monotonic()
    expired = [key for key, shown in _recent.items() if now - shown > _core.REPEAT_SECS]
    for old in expired:
        del _recent[old]
    if text in _recent:
        return True
    _recent[text] = now
    return False


def push_notice(kind: str, text: str) -> bool:
    text = fit_text(text)
    ui = orca.host.ui
    push = getattr(ui, "push_notification", None)
    level_name = "WarningNotificationLevel" if kind == "warning" else "RegularNotificationLevel"
    # OrcaSlicer 2.5 has the levels on ui.NotificationLevel; older builds had them on ui itself.
    level = getattr(getattr(ui, "NotificationLevel", None), level_name, None) or getattr(ui, level_name, None)
    if push is None or level is None:
        _core.log.info("Notifications are not available in this build: %s", text)
        return False
    for call in (lambda: push(level, text), lambda: push(text, level)):
        try:
            call()
            return True
        except TypeError:
            continue
        except Exception:
            _core.log.exception("push_notification failed")
            return False
    _core.log.warning("push_notification accepted neither (level, text) nor (text, level)")
    return False


def plate_spools(url: str) -> list[dict] | None:
    """The spool list, from the cache when it is fresh; None if Spoolman can't be reached."""
    asked = {url, _sources.clean_url(url)}   # a trailing slash is the same Spoolman

    def cached():
        if _core._spool_cache["url"] in asked and time.monotonic() - _core._spool_cache["time"] < _core.CACHE_SECS:
            return _core._spool_cache["spools"]
        return None
    hit = cached()
    if hit is not None:
        return hit
    # One read at a time: after a slice the plate check, the slot sync and the page each want the list, and
    # without this each asked Spoolman for it. Whoever waited reuses the read that just finished.
    with _plate_read_lock:
        hit = cached()
        if hit is not None:
            return hit
        # Read from url only: Settings may have moved to another Spoolman, whose spool ids are other spools.
        with _spoolman_sync.pinned_origin() as origin:
            if origin[0] != _sources.clean_url(url):
                return None
            result = _sources.load_spools()
    return _core.active_spools(result["spools"]) if result["ok"] else None


_plate_read_lock = threading.Lock()


def plate_rows(results: list[dict]) -> list[dict]:
    rows = []
    for r in results:
        slot, numbers, status = r["slot"], r["slots"], r["status"]
        many = len(numbers) > 1
        preset = preset_label(slot["preset"])
        name = r.get("name") or preset or " ".join(p for p in (slot["vendor"], slot["material"]) if p)
        demand = r.get("shared", r)
        need, have = fmt_grams(demand["need"]), r.get("have", 0)
        count = min(r["pool"], r["matches"])
        total = r.get("total") or max(have, demand["need"] or 0) or 1
        if status == "unknown":
            headline = _i18n.tr("Not checked")
            if r["need"] is None:
                detail = _need(r)
            else:
                detail = _i18n.tr("no spool found for these slots" if many else
                                  "no spool found for this slot")
        else:
            headline = {"ok": _i18n.tr("Quantity OK"), "barely": _i18n.tr("Barely enough"), "short": _i18n.tr("Not enough"),
                        "mixed": _i18n.tr("Check the spools" if count > 1 else "Check the spool")}[status]
            if status == "mixed" and "shared" not in r:
                detail = _i18n.tr("{need} needed \u00b7 matching spools hold {low} to {high}",
                            need=need, low=fmt_grams(r["worst"]), high=fmt_grams(have))
            elif count > 1:
                detail = _i18n.tr("{need} needed \u00b7 {have} across {count} spools",
                                  need=need, have=_balance(r), count=count)
            elif status == "ok" and r["matches"] == 1:
                detail = _i18n.tr("{need} needed \u00b7 leaves {left}", need=need, left=fmt_grams(have - r["need"]))
            elif status == "ok":
                detail = _i18n.tr("{need} needed \u00b7 every matching spool has at least {low}", need=need, low=fmt_grams(r["worst"]))
            else:
                detail = _i18n.tr("{need} needed \u00b7 {have} left", need=need, have=_balance(r))
                if "shared" in r:
                    together = _i18n.tr("Slots {n}", n=" + ".join(str(n) for n in demand["slots"]))
                    detail = together + " \u00b7 " + detail
        rows.append({
            "slots": _i18n.tr("Slots {n}" if many else "Slot {n}", n=" + ".join(str(n) for n in numbers)),
            "first": min(numbers), "name": name,
            "meta": " \u00b7 ".join(p for p in (slot["vendor"], _i18n.tr("{count} slots, pooled", count=len(numbers)) if many else "") if p),
            "colour": slot["colour"], "status": status, "headline": headline, "detail": detail,
            "fill": round(min(1.0, have / total), 3),
            "need_pct": round(min(1.0, (demand["need"] or 0) / total), 3),
            "spool_colour": r.get("spool_colour") or slot["colour"],
            "ids": r["ids"],
        })
    return rows


def send_plate(payload: dict | None) -> None:
    send_plate_message(payload or {"type": "plate_clear"})


def send_plate_message(payload: dict) -> None:
    """Post to the Spooler tab, when there is one. Never raises."""
    page = _plate["page"]
    if page is None:
        return
    try:
        page.post_message(payload)
    except Exception:
        _core.log.exception("Could not post to the Spooler tab")


def show_plate(slots: list[dict], margin: int, results: list[dict] | None) -> None:
    payload = ({"type": "plate", "time": time.strftime("%H:%M"), "rows": plate_rows(results)}
               if results else None)
    _plate.update(payload=payload, slots=slots, margin=margin)
    send_plate(payload)


def clear_plate() -> None:
    _plate["payload"] = None
    send_plate(None)


def recheck() -> None:
    slots, margin = _plate["slots"], _plate["margin"]
    if not slots:
        return
    try:
        show_plate(slots, margin, check_plate(slots, margin, fresh=True)[1])
    except Exception:
        _core.log.exception("Plate re-check failed")


def check_plate(slots: list[dict], margin: int, fresh: bool = False) -> tuple[tuple | None, list | None]:
    """The notice for a plate and its per-group results (None when the spool source couldn't be checked)."""
    key = _sources.spool_key()
    if fresh:
        _core._spool_cache["time"] = float("-inf")
    spools = plate_spools(key) if key else None
    if not key:
        return ("info", _i18n.tr("Spooler: no Spoolman address is set up yet, "
                           "so the filament quantity wasn't checked.")), None
    if spools is None:
        return ("info", _i18n.tr("Spooler: couldn't reach {source}, "
                           "so the filament quantity wasn't checked.", source=_sources.source_name())), None
    results = [check_group(group, spools, margin) for group in group_slots(slots)]
    _check_shared(results, margin)
    _core.log.info("Plate check: %s", ", ".join(
        f"slot {'+'.join(str(n) for n in r['slots'])} {r['status']}" for r in results))
    cost = cost_sentence(results, _stats.stats_currency()) if any(r.get("cost") for r in results) else ""
    return plate_notice(results, cost), results


def run_check(slots: list[dict], margin: int) -> None:
    time.sleep(_core.NOTICE_DELAY)
    try:
        notice, results = check_plate(slots, margin)
        show_plate(slots, margin, results)
        if notice and not is_repeat(notice[1]):
            _core.log.info("Plate notice (%s): %s", *notice)
            push_notice(*notice)
    except Exception:
        _core.log.exception("Plate check failed")


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import editor as _editor  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import printers as _printers  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
from . import stats as _stats  # noqa: E402
from . import tab as _tab  # noqa: E402
