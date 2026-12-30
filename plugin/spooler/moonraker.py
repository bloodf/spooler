# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Moonraker printers (Klipper, Snapmaker U1)."""

import hashlib
import json
import math
import re
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

from . import printers as _printers

# --- Moonraker printers ------------------------------------------------------------------
# Klipper printers (Snapmaker U1, Sovol SV06 ACE, ...) found from the host address saved in
# OrcaSlicer's printer presets, so they need no setup here. Their slots are read over plain
# HTTP and fed into the same live state as a Bambu Live Link.

MOON_POLL = 5.0  # seconds
MOON_EXT = 254
_auto_printers: list = []
_presets_read = {"done": False}   # OrcaSlicer's presets read once: an empty _auto_printers then means none
# Printers found from the presets that the user removed in the Printer tab: kept apart until added back.
_removed_printers: list = []


def moon_base(host: object) -> str:
    """http://host[:port] from a print_host value, or '' when it isn't a usable address."""
    text = str(host or "").strip()
    if not text:
        return ""
    if "://" not in text:
        text = "http://" + text
    try:
        parts = urllib.parse.urlsplit(text)
    except ValueError:   # "[::1", "printer[1]": not an address, and one preset like that must not stop the scan
        return ""
    if parts.scheme not in ("http", "https") or not re.fullmatch(r"[A-Za-z0-9.\-]+(:\d{1,5})?", parts.netloc) \
            or not _printers.port_ok(parts.netloc):
        return ""
    return f"{parts.scheme}://{parts.netloc}"


def _slug(text: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")[:24] or "printer"


def printer_names(settings: dict | None = None) -> dict:
    """The names given in the Printer tab to printers found from the presets, by host address."""
    names = (settings or _core.get_settings()).get("printer_names")
    return {str(k): str(v).strip()[:40] for k, v in names.items()
            if isinstance(v, str) and v.strip()} if isinstance(names, dict) else {}


def _named(printer: dict, names: dict) -> dict:
    custom = names.get(printer["ip"], "")
    preset = printer.get("preset_name") or printer["name"]
    return dict(printer, name=custom or preset, preset_name=preset, custom_name=custom)


def removed_hosts(settings: dict | None = None) -> set:
    """Host addresses of printers found from the presets that the user removed in the Printer tab."""
    value = (settings or _core.get_settings()).get("printer_removed")
    return {v for v in value if isinstance(v, str)} if isinstance(value, list) else set()


def auto_printers(snapshot: dict, removed: bool = False) -> list[dict]:
    """One Printer tab entry per host address found on your printer presets, named as you named it in the
    Printer tab, else after your preset that holds the address, else after the printer model. Hosts the user
    removed are left out (removed=True: only those)."""
    found: dict = {}
    for printer in snapshot.get("printers") or []:
        for host in printer["hosts"]:
            preset = ((printer.get("names") or {}).get(host) or printer["label"])[:40]
            found.setdefault(host, {"id": "auto-" + _slug(urllib.parse.urlsplit(host).netloc),
                                    "name": preset, "preset_name": preset, "units": [], "ip": host, "serial": "",
                                    "kind": "moonraker", "auto": True})
    names, gone = printer_names(), removed_hosts()
    return [_named(p, names) for p in _unique_ids(found) if (p["ip"] in gone) == removed]


def _unique_ids(found: dict) -> list[dict]:
    """The printers with distinct ids, whatever the preset order. Of hosts whose addresses slug to the same id, the
    first in address order keeps the plain id (saved slots, codes and runs stay with it); each other one gets a short
    hash of its address added."""
    # ponytail: a new host that sorts before the one holding the plain id takes it over; give every colliding host
    # the hash (with a one-time move of the saved slots and codes) if that shows up.
    keeper: dict = {}
    for host, printer in found.items():
        keeper[printer["id"]] = min(keeper.get(printer["id"], host), host)
    out = []
    for host, printer in found.items():
        if keeper[printer["id"]] != host:
            digest = hashlib.sha1(host.encode("utf-8")).hexdigest()[:6]
            printer = dict(printer, id=f"{printer['id'][:22]}-{digest}")
        out.append(printer)
    return out


def rename_auto(settings: dict) -> None:
    """Apply the names saved in settings to the printers found from the presets."""
    names = printer_names(settings)
    _auto_printers[:] = [_named(p, names) for p in _auto_printers]
    _removed_printers[:] = [_named(p, names) for p in _removed_printers]


def set_removed(host: str, gone: bool) -> None:
    """Move the printer found at host between the Printer tab and the removed ones."""
    source, target = (_auto_printers, _removed_printers) if gone else (_removed_printers, _auto_printers)
    target.extend(p for p in source if p["ip"] == host)
    source[:] = [p for p in source if p["ip"] != host]


def refresh_snapshot() -> dict | None:
    """Read OrcaSlicer's presets and refresh the auto-detected printers. Call it on the UI thread."""
    snapshot = _filament_profiles.profile_snapshot()
    if snapshot is not None:
        _auto_printers[:] = auto_printers(snapshot)
        _presets_read["done"] = True
        _removed_printers[:] = auto_printers(snapshot, removed=True)
        _core.remember_origins(p["ip"] for p in _auto_printers)   # declared at the next load (GitHub #168)
        _capabilities.auto_keep_check()  # the first snapshot is what the automatic Keep Slots Synced waits for
    return snapshot


def _moon_result(data: object) -> dict:
    """Moonraker's "result" object; {} for anything else, so callers can always .get() from it."""
    result = data.get("result") if isinstance(data, dict) else None
    return result if isinstance(result, dict) else {}


# ---- Moonraker logins (GitHub #175) ------------------------------------------------------------------------------
# A Moonraker with logins on (force_logins) answers 401 or 403 to a request without credentials. It takes an API key
# as X-Api-Key: the one saved for the printer in Spooler (asked for on its card), else the one in its OrcaSlicer
# printer preset (printhost_apikey). Keys stay in memory and go only to their own host: never to the page or the log.

KEY_MAX = 128
_keys: dict = {}          # host[:port] -> the key saved for that printer in Spooler
_preset_keys: dict = {}   # host[:port] -> printhost_apikey of an OrcaSlicer printer preset with that address


class MoonAuthError(urllib.error.HTTPError):
    """Moonraker refused a request for want of a login (401 or 403)."""

    def __init__(self, url: str, code: int):
        super().__init__(url, code, "Moonraker needs a login", {}, None)


def _key_host(base: object) -> str:
    return urllib.parse.urlsplit(moon_base(base)).netloc.lower() if moon_base(base) else ""


def _clean_key(key: object) -> str:
    text = "".join(c for c in str(key or "") if c.isprintable() and not c.isspace())
    return text[:KEY_MAX]


def set_saved_key(base: object, key: object) -> None:
    host = _key_host(base)
    if host:
        _keys[host] = _clean_key(key)


def note_preset_key(base: object, key: object) -> None:
    host, key = _key_host(base), _clean_key(key)
    if host and key:
        _preset_keys[host] = key
    elif host:
        _preset_keys.pop(host, None)   # the preset's key was removed: not sent any more


def forget_key(base: object) -> None:
    """The printer was removed: its saved key is not sent again."""
    _keys.pop(_key_host(base), None)


def moon_key(base: object) -> str:
    host = _key_host(base)
    return _keys.get(host) or _preset_keys.get(host) or ""


def moon_headers(base: object, extra: dict | None = None) -> dict:
    """extra plus X-Api-Key when a key is known for base's host."""
    key = moon_key(base)
    return {**(extra or {}), **({"X-Api-Key": key} if key else {})}


def moon_open(base: str, req: urllib.request.Request):
    """lan_urlopen with the host's key; a 401 or 403 raises MoonAuthError."""
    for name, value in moon_headers(base).items():
        req.add_header(name, value)
    try:
        return _core.lan_urlopen(req, timeout=_core.TIMEOUT)
    except urllib.error.HTTPError as exc:
        if exc.code in (401, 403):
            exc.close()
            raise MoonAuthError(req.full_url, exc.code) from None
        raise


MOON_MAX = 4 * 1024 * 1024   # bytes of one Moonraker answer, as PrusaLink and OctoPrint (any preset host is asked)


def _moon_json(resp) -> object:
    body = resp.read(MOON_MAX + 1)
    if len(body) > MOON_MAX:
        raise ValueError("the printer's answer is too large")
    return json.loads(body.decode("utf-8"))


def _moon_get(base: str, path: str) -> dict:
    with moon_open(base, urllib.request.Request(base + path)) as resp:
        return _moon_result(_moon_json(resp))


def _moon_post(base: str, path: str, body: dict) -> dict:
    req = urllib.request.Request(base + path, data=json.dumps(body).encode("utf-8"), method="POST",
                                 headers={"Content-Type": "application/json"})
    with moon_open(base, req) as resp:
        return _moon_result(_moon_json(resp))


def _spool_tray(slot: int, spool: dict, target: str, **extra) -> dict:
    """A tray for a slot holding a Spoolman spool. "remain" is only what the printer itself reports (None here):
    Spoolman's weight is shown as Spoolman's, never as the printer's percentage."""
    filament = spool.get("filament") or {}
    colour = _filament_profiles.profile_colour(filament)
    return {"id": str(slot), "tray_type": str(filament.get("material") or ""),
            "tray_color": colour + "FF", "tray_sub_brands": str(filament.get("name") or _rfid._spool_label(spool)),
            "remain": None, "spool_id": spool.get("id"), "filament_id": filament.get("id"),
            "profile": _peers.profile_for_spool(spool, target), **extra}


def matched_tray(slot: int, found: list[dict], target: str) -> dict:
    """The tray for a slot matched by material and colour only: with two or more spools that fit, the filament is
    shown without a spool id, so booking asks which spool (owner, SPL-051: a tie is never guessed)."""
    tray = _spool_tray(slot, found[0], target)
    return dict(tray, spool_id=None) if len({s.get("id") for s in found}) > 1 else tray


def _list_at(value: object, index: int) -> object:
    return value[index] if isinstance(value, list) and index < len(value) else None


def _card_uid(info: object) -> str:
    uid = info.get("CARD_UID") if isinstance(info, dict) else None
    if isinstance(uid, list):
        uid = "".join(f"{int(b) & 255:02X}" for b in uid if isinstance(b, int))
    return "" if str(uid or "").upper() in ("", "NONE", "0") else str(uid)


def _spool_by_id(spool_id: object, spools: list[dict]) -> dict | None:
    if isinstance(spool_id, bool) or spool_id in (None, "", 0, "0"):
        return None
    return next((s for s in spools if str(s.get("id")) == str(spool_id) and not s.get("archived")), None)


def _duplicate_spool_id(sid: object, spools: list[dict]) -> bool:
    """Lookup compares IDs as text, but history keys also equate 19 with 19.0."""
    ids = (row.get("id") for row in spools if not row.get("archived"))
    return sum(other == sid or str(other) == str(sid) for other in ids) > 1


def _location_key(text: object) -> str:
    return " ".join(str(text or "").split()).casefold()


def _bound_here(location: object, names: tuple, number: int, others: tuple = ()) -> int:
    """How surely a location is u1control's binding of toolhead T<number> on this printer:
    2 for "<name> T<n>" with one of its names, 1 for any name ending in the word "U1"
    (u1control's printer name is "Snapmaker U1" unless renamed, e.g. "Workshop U1"; the oldest
    form is "U1 T<n>"), 0 for no binding or a name in others (another printer's own name)."""
    key = _location_key(location)
    suffix = f" t{number}"
    if not key.endswith(suffix):
        return 0
    name = key[:-len(suffix)].strip()
    if name in {_location_key(n) for n in names}:
        return 2
    if name in {_location_key(n) for n in others}:
        return 0
    return 1 if re.fullmatch(r"(?:.*\s)?u1", name) else 0


def location_for(name: str, letter: str, number: int) -> str:
    """The Spoolman location that binds a slot: "<printer name> T<n>" (u1control), "<printer name> S<n>"
    (Kobra Control), "<printer name> C<n>" (Spooler's own, an Elegoo CANVAS) or "<printer name> A<n>" (Spooler's
    own, a Bambu tray), n 1-based."""
    return " ".join(f"{name} {letter}{number}".split())[:64]


def spool_at_slot(spools: list[dict], names: tuple, letter: str, number: int) -> dict | None:
    """The spool whose Spoolman location is exactly "<printer name> <letter><number>", for any of the
    printer's names. Between spools with that location the one used last wins."""
    keys = {_location_key(location_for(name, letter, number)) for name in names}
    found = [s for s in spools if not s.get("archived") and _location_key(s.get("location")) in keys]
    return max(found, key=lambda s: str(s.get("last_used") or "")) if found else None


def spool_at_location(spools: list[dict], printer: str | tuple, number: int, others: tuple = ()) -> dict | None:
    """The spool u1control bound to toolhead T<number> on stock U1 firmware, where the binding is
    the spool's Spoolman location "<printer name> T<n>". Spooler never writes locations on its
    own; only the card's Move action does, after a second click when it unlinks a toolhead. A location naming this printer exactly beats one that only ends in "U1"; the first
    name takes priority among exact matches, then the last use breaks ties. A location named after another printer (others, from the names
    U1 Control publishes per address) never matches. Limit: without those, two U1s on one system preset share
    their names here, so a spool left at the other U1's location can still match."""
    names = (printer,) if isinstance(printer, str) else tuple(printer)
    scored = [(_bound_here(s.get("location"), names, number, others), s) for s in spools if not s.get("archived")]
    best = max((score for score, _ in scored), default=0)
    found = [s for score, s in scored if score and score == best]
    if len(found) > 1:
        # slot_locations puts the published name before the generic preset or model.
        preferred = _location_key(location_for(names[0], "T", number)) if names else ""
        found.sort(key=lambda s: (_location_key(s.get("location")) == preferred, str(s.get("last_used") or "")), reverse=True)
        _core.log.warning("Spools %s match %s T%d; showing %s on the card",
                    ", ".join(str(s.get("id")) for s in found), (names or ("U1",))[0], number,
                    found[0].get("id"))
    return found[0] if found else None


def _slot_owner_names() -> set:
    """Location keys of every printer Spooler knows: saved and found printers, live cards, and the names
    U1 Control and Kobra Control publish."""
    names = [p.get("name") for p in _printers.printers_cfg()] + [p.get("name") for p in list(_auto_printers)]
    names += [s.get("name") for s in list(_live_updates._live["printers"].values())]
    names += [n for _, n in _peers._published()] + [(_peers._peer.get("kobra") or {}).get("name")]
    return {_location_key(n) for n in names if isinstance(n, str) and n.strip()}


def unbound(spools: list[dict]) -> list[dict]:
    """The spools a material-and-colour guess may name: never one linked by hand to a printer's slot (Spoolman
    location "<printer> T<n>", "S<n>", "C<n>" or "A<n>"), which is in that slot, not in the one guessed (#236)."""
    names: set | None = None

    def bound(spool: dict) -> bool:
        nonlocal names
        found = re.fullmatch(r"(.+) ([tsca])\d{1,3}", _location_key(spool.get("location")))
        if not found:
            return False
        names = _slot_owner_names() if names is None else names
        return found[1] in names or (found[2] == "t" and bool(re.fullmatch(r"(?:.*\s)?u1", found[1])))
    return [s for s in spools if not bound(s)]


def slot_tray(slot: int, spool_id: object, uid: str, vendor: str, kind: str, rgba: str, label: str,
              spools: list[dict], target: str, location: tuple | None = None, sub: str = "") -> dict:
    """A Bambu-shaped tray for one printer slot, matched to a Spoolman spool: by the spool id the
    printer reports, else (location = (printer label, toolhead number)) by the Spoolman location
    u1control binds it with, else by RFID tag, else by vendor, material and colour, with the
    printer's filament sub type breaking a tie."""
    spool = _spool_by_id(spool_id, spools)
    linked = "printer" if spool is not None else ""  # the printer itself says which spool: nothing to link here
    if spool is None and location:
        spool = spool_at_location(spools, *location)
        linked = "u1control" if spool is not None else ""
    if spool is None and uid:
        spool = _netprinters.match_spool({"tag_uid": uid}, spools)
    if spool is None and kind and rgba:
        found = _plate_check.match_spools({"preset": "", "vendor": vendor, "material": kind, "colour": rgba[:6],
                              "sub_type": sub}, unbound(spools))
        if found:
            return dict(matched_tray(slot, found, target), tag_uid=uid, tray_color=rgba)
    if spool is not None:
        tray = _spool_tray(slot, spool, target, tag_uid=uid, **({"linked": linked} if linked else {}))
        return dict(tray, tray_color=rgba) if rgba else tray
    return {"id": str(slot), "tray_type": kind, "tray_color": rgba, "tray_sub_brands": label,
            "tag_uid": uid, "remain": None, "spool_id": None, "profile": ""}


def head_tray(index: int, config: dict, detect: dict, spools: list[dict], target: str = "", host: str = "") -> dict:
    """A Bambu-shaped tray for one Snapmaker U1 toolhead."""
    if not _list_at(config.get("filament_exist"), index):
        return {"id": str(index)}
    kind = str(_list_at(config.get("filament_type"), index) or "").strip()
    sub = str(_list_at(config.get("filament_sub_type"), index) or "").strip()
    vendor = str(_list_at(config.get("filament_vendor"), index) or "").strip()
    rgba = str(_list_at(config.get("filament_color_rgba"), index) or "").lstrip("#").upper()
    uid = _card_uid(_list_at((detect or {}).get("info"), index))
    label = " ".join(part for part in (vendor, kind, "" if sub.upper() in ("", "NONE", "BASIC") else sub) if part)
    names, others, _ = _peers.slot_locations(target, host, plugin=_peers.U1CONTROL)
    tray = slot_tray(index, _list_at(config.get("filament_spool_id"), index), uid, vendor, kind, rgba,
                     label, spools, target, sub=sub,
                     location=(names, index + 1, others))
    # Keep only the printer's description so a location or tag cannot restore a duplicate.
    if tray.get("spool_id") is not None and _duplicate_spool_id(tray["spool_id"], spools):
        return slot_tray(index, None, "", vendor, kind, rgba, label, [], target)
    if tray.get("linked") == "u1control":
        # The card can inherit its material and colour from stock. Only the printer can confirm them.
        tray["head_reported"] = bool(_sources._hex6(rgba) and kind and kind.casefold() == tray["tray_type"].casefold())
    return tray


LANE_MAX = 64  # more lanes than any filament changer has; a bad number can't build a huge list


def lane_units(lanes: dict, spools: list[dict], target: str) -> list[dict]:
    """Moonraker lane_data, as AFC, Happy Hare and other MMU integrations write it, as Bambu-shaped
    units of four trays. Each entry's "lane" is its 0-based slot; an empty material is an empty lane."""
    trays: dict = {}
    for entry in lanes.values():
        index = _live_updates._int(entry.get("lane")) if isinstance(entry, dict) else -1
        if not 0 <= index < LANE_MAX:
            continue
        trays[index] = {"id": str(index % 4)}
        kind = str(entry.get("material") or "").strip()
        if kind:
            colour = _sources._hex6(entry.get("color"))
            vendor = str(entry.get("vendor_name") or "").strip()
            label = " ".join(part for part in (vendor, str(entry.get("name") or "").strip() or kind) if part)
            trays[index] = slot_tray(index % 4, entry.get("spool_id"), "", vendor, kind,
                                     colour + "FF" if colour else "", label, spools, target)
    return [{"id": str(unit), "tray": [trays.get(unit * 4 + i, {"id": str(i)}) for i in range(4)]}
            for unit in range(max(trays, default=-1) // 4 + 1)]


MMU_KEYS = ("num_gates", "gate_status", "gate_material", "gate_color", "gate_spool_id", "gate_filament_name")


def mmu_present(mmu: object) -> bool:
    """Whether Klipper's "mmu" object is a Happy Hare MMU: it reports gates, or says it is enabled without saying
    how many. One that reports 0 gates (Happy Hare installed with no MMU attached) or nothing at all is no MMU."""
    if not isinstance(mmu, dict) or not mmu:
        return False
    if "num_gates" in mmu:
        return _live_updates._int(mmu.get("num_gates"), 0) > 0
    return mmu.get("enabled") is True or any(isinstance(mmu.get(k), list) and mmu[k] for k in MMU_KEYS[1:])



def mmu_units(mmu: dict, spools: list[dict], target: str) -> list[dict]:
    """Happy Hare's own gates (its "mmu" printer object) as Bambu-shaped units of four trays, read-only: the
    spool id it reports, else the gate's material and colour. A gate it reports empty (status 0) is empty."""
    def at(key: str, i: int) -> object:
        return _list_at(mmu.get(key), i)
    count = _live_updates._int(mmu.get("num_gates"), 0)
    count = count if count > 0 else max((len(mmu[k]) for k in MMU_KEYS[1:] if isinstance(mmu.get(k), list)), default=0)
    trays = []
    for i in range(min(count, LANE_MAX)):
        kind = str(at("gate_material", i) or "").strip()
        if at("gate_status", i) == 0 or not (kind or _live_updates._int(at("gate_spool_id", i), -1) > 0):
            trays.append({"id": str(i % 4)})
            continue
        colour = _sources._hex6(at("gate_color", i))
        trays.append(slot_tray(i % 4, at("gate_spool_id", i), "", "", kind, colour + "FF" if colour else "",
                               str(at("gate_filament_name", i) or kind).strip(), spools, target))
    return [{"id": str(unit), "tray": trays[unit * 4:unit * 4 + 4]} for unit in range((len(trays) + 3) // 4)]


def moon_report(status: dict, active_spool: object, spools: list[dict], target: str = "",
                lanes: dict | None = None, host: str = "") -> tuple[dict, bool]:
    """(Bambu-shaped report, has toolheads) from Moonraker's answers."""
    config = status.get("print_task_config")
    if isinstance(config, dict) and isinstance(config.get("filament_exist"), list):
        detect = status.get("filament_detect") if isinstance(status.get("filament_detect"), dict) else {}
        # A config longer than the extruders Klipper answered for (an SV06 reporting a template of 8 slots) is not
        # that many toolheads; with no extruder answered at all the config is all there is.
        heads = len(config["filament_exist"])
        heads = min(min(heads, moon_tool_count(status)) or heads, _printers.MOON_TOOLS)
        trays = [head_tray(i, config, detect, spools, target, host) for i in range(heads)]
        ams: dict = {"ams": [{"id": "0", "tray": trays}]}
        # The toolhead holding the print: "extruder" is head 0, "extruderN" head N (what the page marks active).
        toolhead = status.get("toolhead")
        active = toolhead.get("extruder") if isinstance(toolhead, dict) else None
        if active in MOON_EXTRUDERS and MOON_EXTRUDERS.index(active) < heads:
            ams["tray_now"] = str(MOON_EXTRUDERS.index(active))
            _rfid._u1_readings(trays, status, host)
        return {"print": {"ams": ams}}, True
    if lanes:
        return {"print": {"ams": {"ams": lane_units(lanes, spools, target)}}}, False
    if mmu_present(status.get("mmu")):
        return {"print": {"ams": {"ams": mmu_units(status["mmu"], spools, target)}}}, False
    spool = _spool_by_id(active_spool, spools)
    ext = _spool_tray(MOON_EXT, spool, target) if spool else {"id": str(MOON_EXT)}
    return {"print": {"vt_tray": ext}}, False


def moon_lanes(base: str) -> dict:
    """The lanes an MMU integration wrote to Moonraker's lane_data namespace, or {}."""
    try:
        lanes = _moon_get(base, "/server/database/item?namespace=lane_data").get("value")
    except MoonAuthError:
        raise   # a login is needed: said on the card, not read as "no lanes"
    except urllib.error.HTTPError:
        return {}  # No lane_data namespace: nothing on the printer writes it.
    # The format isn't standard across tools: an entry without a lane number can't be placed.
    return {key: entry for key, entry in (lanes.items() if isinstance(lanes, dict) else ())
            if isinstance(entry, dict) and _live_updates._int(entry.get("lane")) >= 0}


def afc_lane_spools(base: str, lanes: dict, afc: object) -> dict:
    """lane_data with the spool id of each Klipper AFC_lane object of the same name (#236). On an AD5X, Z-Mod's AFC
    panel sets a slot's spool on its AFC_lane object only, while lane_data is HelixScreen's ("laneN", with lane_name),
    which keeps its own pick until the spool is chosen on its screen too. The AFC add-on writes its spool ids to
    lane_data itself, under T<n> keys that name no lane, so nothing more is read for it. A lane AFC reports without a
    spool keeps what lane_data says."""
    names = afc.get("lanes") if isinstance(afc, dict) else None
    if not lanes or not isinstance(names, list):
        return lanes
    named = {key: str(entry.get("lane_name") or key) for key, entry in lanes.items()}
    wanted = [n for n in names if isinstance(n, str) and n in named.values()]
    if not wanted:
        return lanes
    try:
        status = _moon_get(base, "/printer/objects/query?" + "&".join(
            urllib.parse.quote("AFC_lane " + n) + "=spool_id" for n in wanted)).get("status")
    except MoonAuthError:
        raise
    except (OSError, ValueError, AttributeError):   # URLError is an OSError; a reply that isn't a dict
        return lanes   # the lanes as lane_data has them, read again next poll
    status = status if isinstance(status, dict) else {}
    out = dict(lanes)
    for key, name in named.items():
        obj = status.get("AFC_lane " + name)
        sid = obj.get("spool_id") if isinstance(obj, dict) else None
        if type(sid) is int and sid > 0:
            out[key] = dict(lanes[key], spool_id=sid)
    return out


MOON_STATES = {"standby": "IDLE", "printing": "RUNNING", "paused": "PAUSE", "complete": "FINISH",
               "cancelled": "FAILED", "error": "FAILED"}
MOON_IDLE = 15.0  # seconds between polls while nothing prints


ESTIMATES_KEPT = 16
ESTIMATE_RETRY = 60.0   # seconds before a metadata read that failed is tried again
_estimates: dict = {}   # (base, file) -> (estimated_time in seconds or None, monotonic time read)


def moon_estimate(base: str, file: str) -> float | None:
    """The printer's own estimate for a print: estimated_time from Moonraker's file metadata, read once per print
    (forget_estimates drops it when the printer stops printing), and again a minute after a failed read."""
    if not file:
        return None
    key = (base, file)
    est, when = _estimates.get(key, (None, None))
    if when is None or (est is None and time.monotonic() - when >= ESTIMATE_RETRY):
        try:
            est = _moon_get(base, "/server/files/metadata?filename=" + urllib.parse.quote(file)).get("estimated_time")
        except (OSError, ValueError, AttributeError):   # URLError is an OSError; a reply that isn't a dict
            est = None
        if len(_estimates) >= ESTIMATES_KEPT:   # ponytail: unlocked; a lost estimate is read again next poll
            _estimates.clear()
        _estimates[key] = (est, time.monotonic())
    return est


def forget_estimates(base: str) -> None:
    """The printer isn't printing: a file uploaded again under the same name may have another estimate."""
    for key in [k for k in list(_estimates) if k[0] == base]:   # a copy: another printer's poll thread may add one
        _estimates.pop(key, None)


def moon_progress(status: dict, estimate: object = None) -> dict:
    """Bambu-shaped job fields from Moonraker's print_stats and virtual_sdcard; {} without them. Time left is the
    printer's own estimate (estimated_time, scaled by progress) when there is one, as the U1's screen and U1 Control
    show it; else a guess from the time printed so far."""
    stats = status.get("print_stats")
    if not isinstance(stats, dict) or not stats:
        return {}
    state = MOON_STATES.get(str(stats.get("state") or "").lower(), "IDLE")
    sd = status.get("virtual_sdcard") if isinstance(status.get("virtual_sdcard"), dict) else {}
    frac = sd.get("progress")
    frac = float(frac) if isinstance(frac, (int, float)) and not isinstance(frac, bool) and 0 <= frac <= 1 else None
    if frac is None:   # no file position: the slicer's M73 progress, for the booking share as for the time left
        shown = (status.get("display_status") or {}).get("progress") if isinstance(status.get("display_status"), dict) else None
        frac = float(shown) if isinstance(shown, (int, float)) and not isinstance(shown, bool) and 0 <= shown <= 1 else None
    file = str(stats.get("filename") or "")
    out = {"gcode_state": state, "gcode_file": file, "subtask_name": Path(file).stem if file else "",
           "mc_percent": round(frac * 100) if frac is not None else 0}
    info = stats.get("info")
    if isinstance(info, dict):
        layer, total = info.get("current_layer"), info.get("total_layer")
        if type(total) is int and total > 0:
            out["total_layer_num"] = total
        if type(layer) is int and layer >= 0 and ("total_layer_num" not in out or layer <= total):
            out["layer_num"] = layer
    used = stats.get("filament_used")   # millimetres extruded so far: a cancelled print's real share (SPL-061)
    if isinstance(used, (int, float)) and not isinstance(used, bool) and 0 <= used < math.inf:
        out["mc_filament_mm"] = float(used)
    took = stats.get("print_duration")
    has_est = isinstance(estimate, (int, float)) and not isinstance(estimate, bool) and 0 < estimate < math.inf
    if state in ("RUNNING", "PAUSE") and frac is not None and has_est:
        # As the U1's screen and U1 Control: whole minutes, rounded up.
        out["mc_remaining_time"] = math.ceil(estimate * (1 - frac) / 60)
    elif state in ("RUNNING", "PAUSE") and frac and frac > 0.01 and isinstance(took, (int, float)) and took > 0:
        left = took * (1 - frac) / frac / 60
        if math.isfinite(left):  # an infinite or huge duration: no time left to show, not a failed poll
            out["mc_remaining_time"] = round(left)
    return out


MOON_EXTRUDERS = ("extruder",) + tuple(f"extruder{n}" for n in range(1, _printers.MOON_TOOLS))


def moon_tool_count(status: dict) -> int:
    """How many extruders (toolheads) Klipper has: extruder, extruder1 ... extruder7 that answered."""
    # Klipper answers {"temperature": null} for an extruderN it doesn't have (SV06: extruder1..7), so a real extruder is one
    # reporting a number. An answer with no extruder at all counts 0: moon_found keeps what the last good poll found.
    def real(obj: object) -> bool:
        temp = obj.get("temperature") if isinstance(obj, dict) else None
        return isinstance(temp, (int, float)) and not isinstance(temp, bool) and math.isfinite(temp)
    return sum(1 for name in MOON_EXTRUDERS if real(status.get(name)))


def moon_manual(doc: dict, units: list[dict], spools: list[dict], target: str = "") -> bool:
    """Put the spools set by hand on a Klipper printer into its report: its toolheads (one unit, like
    the U1's) or its MMU gates (units of four, like lane_data). They stand in for Moonraker's active
    spool. Returns whether the printer now shows toolheads."""
    tools = [u["slots"][0] if u["slots"] else None for u in units if u["kind"] == "tool"]
    gates = next((u["slots"] for u in units if u["kind"] == "gate"), [])
    if not tools and not gates:
        return False

    def tray(slot: int, spool_id: object) -> dict:
        spool = _spool_by_id(spool_id, spools)
        return _spool_tray(slot, spool, target) if spool else {"id": str(slot)}
    report = doc["print"]
    report.pop("vt_tray", None)
    if tools:
        report["ams"] = {"ams": [{"id": "0", "tray": [tray(i, s) for i, s in enumerate(tools)]}]}
        return True
    report["ams"] = {"ams": [{"id": str(unit), "tray": [tray(i, s) for i, s in enumerate(gates[unit * 4:unit * 4 + 4])]}
                             for unit in range((len(gates) + 3) // 4)]}
    return False


def moon_found(base: str, tools: int, managed: bool, u1: bool = False, hh: bool = False, solo: bool = False) -> dict | None:
    """Note what a poll found on the Klipper printer at base, and return its Printer tab entry (None when no
    preset has that address). A change is sent to the page, whose slots to set by hand follow it."""
    printer = next((p for p in _auto_printers if p["ip"] == base), None)
    if printer is None:
        return None
    # No extruder in the answer (an empty or partial status) says nothing about the printer: keep what the last
    # good poll found. Once a printer reported its own spools (U1, lane_data, ACE) it stays read-only, so one odd
    # answer can't offer slots to set, fill it from a slice, or book a U1 next to u1control.
    last = _printers._moon_found.get(printer["id"]) or {}
    if not tools and last:
        managed = last["managed"]
    found = {"tools": tools or last.get("tools", 1), "managed": managed or bool(last.get("managed")),
             "u1": u1 or bool(last.get("u1")), "hh": hh or bool(last.get("hh")), "solo": solo}
    if _printers._moon_found.get(printer["id"]) != found:
        _printers._moon_found[printer["id"]] = found
        _printers.bump_printers_rev()
    return _printers.moon_entry(printer, _printers.moon_saved().get(printer["id"]))


def moon_poll(base: str) -> tuple[dict, bool]:
    status = _moon_get(base, "/printer/objects/query?print_task_config&filament_detect&print_stats&virtual_sdcard&display_status=progress&toolhead=extruder&"
                       + "&".join(f"{name}=temperature" for name in MOON_EXTRUDERS) + "&mmu=" + ",".join(MMU_KEYS) + "&AFC=lanes"
                       ).get("status")
    status = status if isinstance(status, dict) else {}
    active = lanes = None
    solo = False
    # Moonraker answers {} for an object the printer doesn't have (only the U1 has this one).
    if not status.get("print_task_config"):
        lanes = afc_lane_spools(base, moon_lanes(base), status.get("AFC"))
        if not lanes:
            try:
                active = _moon_get(base, "/server/spoolman/spool_id").get("spool_id")
            except MoonAuthError:
                raise
            except urllib.error.HTTPError as exc:
                # Moonraker without its Spoolman integration (404): the spool is set here. Any other error says nothing.
                active, solo = None, exc.code == 404
    spools, target = _core.current_spools(), _peers.target_for_host(base)
    doc, heads = moon_report(status, active, spools, target, lanes, base)
    # The Snapmaker U1's toolheads are booked by u1control, so its prints never are here (_moon_run).
    # Happy Hare ("mmu" object) reports its gates and books them through its own Spoolman integration:
    # read-only even with no gate reported, never filled or booked here.
    # The U1 (toolheads in print_task_config) is never Happy Hare, whatever its "mmu" object answers.
    doc["hh"] = not heads and mmu_present(status.get("mmu"))
    entry = moon_found(base, moon_tool_count(status), heads or "ams" in doc["print"] or doc["hh"], heads, doc["hh"],
                       solo and not doc["hh"])
    found = (_printers._moon_found.get(entry["id"]) or {}) if entry else {}
    doc["u1"] = heads or bool(found.get("u1"))
    doc["hh"] = doc["hh"] or bool(found.get("hh"))
    if entry is not None and not entry["managed"]:
        heads = moon_manual(doc, entry["units"], spools, target)
    elif entry is not None and "vt_tray" in doc["print"]:
        # It reported its own spools before (U1, lane_data, Happy Hare) and this answer was empty: show no
        # slots this time, never Moonraker's active spool, so the page can't offer to set one (spool_set).
        doc["print"].pop("vt_tray")
        doc["print"]["ams"] = {"ams": []}
    stats = status.get("print_stats") if isinstance(status.get("print_stats"), dict) else {}
    printing = str(stats.get("state") or "").lower() in ("printing", "paused")
    if not printing:
        forget_estimates(base)
    estimate = moon_estimate(base, str(stats.get("filename") or "")) if printing else None
    doc["print"].update(moon_progress(status, estimate))
    return doc, heads


def moon_spoolman_owns(base: str) -> bool | None:
    """Whether Moonraker's own Spoolman integration books the printer's filament use, so Spooler must
    not book it a second time. True once the integration is set up, connected or not: a disconnected
    one keeps its reports and sends them when Spoolman is back. False only for a definite "not set up"
    (404: no [spoolman] section in moonraker.conf). None when unknown (5xx, timeout, no answer)."""
    try:
        _moon_get(base, "/server/spoolman/status")
    except urllib.error.HTTPError as exc:
        return False if exc.code == 404 else None
    except (urllib.error.URLError, OSError, ValueError):
        return None
    return True


def moon_book_ok(base: str, doc: dict, last: object) -> bool:
    """Whether Spooler may book this Klipper printer's prints. Never for the Snapmaker U1 (u1control
    books it), Happy Hare, or a Moonraker whose Spoolman integration is set up. An unknown answer keeps
    the last one, and with none, Spooler doesn't book: never count a print twice."""
    if doc.get("u1") or doc.get("hh"):
        return False
    owns = moon_spoolman_owns(base)
    return bool(last) if owns is None else not owns


def moon_mark(pid: str, doc: dict, heads: bool) -> None:
    """Note what a Moonraker poll found: toolheads (U1, or set by hand), and whether the card is the single-extruder
    one fed by Moonraker's active spool, the only kind whose spool Spooler may change. Call it
    with _live_lock held."""
    if pid in _live_updates._live["printers"]:
        _live_updates._live["printers"][pid]["heads"] = heads
        _live_updates._live["printers"][pid]["head_count"] = len(doc["print"]["ams"]["ams"][0]["tray"]) if heads else 0
        _live_updates._live["printers"][pid]["spool_set"] = "vt_tray" in doc["print"]
        _live_updates._live["printers"][pid]["hh"] = bool(doc.get("hh"))
        _live_updates._live["printers"][pid]["bind"] = "T" if heads and doc.get("u1") else ""
        if doc.get("hh"):
            _live_updates._live["printers"][pid]["unit_label"] = "MMU"


_NO_EXPECTATION = object()  # Older pages sent explicit null for Clear, without the previous spool ID.


def moon_set_spool(pid: object, spool_id: object, confirmed: bool = False, *, expected: object = _NO_EXPECTATION) -> dict:
    """Set the spool Moonraker books a single-extruder printer's usage to, or clear it (None).
    Refused for the Snapmaker U1 (u1control binds its toolheads through Spoolman locations) and
    for AFC / Happy Hare lanes (they manage their own spools), checked here against the printer
    itself, not only hidden on the page. While the printer prints (or is paused) the rest of that
    print would be booked to the new spool, so it is only changed once the page confirmed that
    ({"confirm": true} in the answer asks for it)."""
    if _sources.source() != "spoolman":
        return {"ok": False, "text": _i18n.tr("Setting a printer's spool needs Spoolman as the spool source.")}
    if spool_id is not None:
        number = spool_id if isinstance(spool_id, int) and not isinstance(spool_id, bool) else -1
        spools = _core.current_spools() if number > 0 else []
        if _duplicate_spool_id(number, spools):
            return {"ok": False, "text": _i18n.tr("Spooler could not finish that. Check the spool in Spoolman.")}
        if _spool_by_id(number, spools) is None:
            return {"ok": False, "text": _i18n.tr("That spool isn't in Spoolman, or it is archived.")}
    entry = _live_updates._local.get(str(pid))
    link = entry["link"] if entry else None
    with _live_updates._live_lock:
        state = _live_updates._live["printers"].get(str(pid)) or {}
        single = bool(state.get("spool_set"))
    if not link or link.get("kind") != "moonraker" or not single:
        return {"ok": False, "text": _i18n.tr("Spooler can only set the spool on a single-extruder Klipper printer.")}
    base = link["ip"]
    try:
        doc, heads = moon_poll(base)  # read again: the printer decides, not the page
        # A printer that once reported its own spools (U1, lane_data, Happy Hare) keeps them, even when one
        # answer comes back empty: never set Moonraker's active spool on it.
        if heads or "vt_tray" not in doc["print"] or (_printers._moon_found.get(str(pid)) or {}).get("managed"):
            with _live_updates._live_lock:
                moon_mark(str(pid), doc, heads)
            return {"ok": False, "text": _i18n.tr("{printer} manages its own spools; Spooler only reads them.", printer=link["name"])}
        if expected is not _NO_EXPECTATION:
            # The active spool can change during either confirmation.
            active = (doc["print"].get("vt_tray") or {}).get("spool_id")
            if spool_id is not None or type(expected) is not int or expected <= 0 or str(active) != str(expected):
                return {"ok": False, "text": _i18n.tr("Spooler could not finish that. Check the spool in Spoolman.")}
        busy = str(doc["print"].get("gcode_state") or "").upper()
        if busy in _rfid.LIVE_STATES and not confirmed:
            return {"ok": False, "confirm": True, "state": busy,
                    "text": _i18n.tr("{printer} is paused in a print: Moonraker would book the rest of this print to the "
                               "new spool. Confirm to change it anyway." if busy == "PAUSE" else
                               "{printer} is running a print: Moonraker would book the rest of this print to the "
                               "new spool. Confirm to change it anyway.", printer=link["name"])}
        # Body per https://moonraker.readthedocs.io/en/latest/external_api/integrations/#set-active-spool
        # {"spool_id": <id>} sets the active spool; {"spool_id": null} clears it and stops tracking.
        _moon_post(base, "/server/spoolman/spool_id", {"spool_id": spool_id})
        doc, heads = moon_poll(base)
    except Exception as exc:  # the page waits for an answer: any failure is one
        _core.log.warning("Could not set the spool on %s: %s", link["name"], exc)
        return {"ok": False, "text": _i18n.tr("Could not set the spool on {printer}: {error}", printer=link["name"], error=exc)}
    _live_updates.live_apply(str(pid), link["name"], doc, link=str(pid), full=True)
    with _live_updates._live_lock:
        moon_mark(str(pid), doc, heads)
    if spool_id is None:
        return {"ok": True, "text": _i18n.tr("{printer}: no active spool, Moonraker stopped booking usage.", printer=link["name"])}
    return {"ok": True, "text": _i18n.tr("{printer} now books its usage to spool {spool}.", printer=link["name"], spool=_rfid.spool_word(spool_id))}


def start_moon_spool(data: object, post) -> None:
    """Run moon_set_spool off the UI thread, then post the result and the refreshed live state."""
    data = data if isinstance(data, dict) else {}

    def work():
        selection = {"expected": data["expected"]} if "expected" in data else {}
        with _spoolman_sync.pinned_origin():   # the list check and the spool lookup against one server
            if "spool" not in data:  # Only an explicit null asks to clear the active spool.
                result = {"ok": False, "text": _i18n.tr("Spooler could not finish that. Check the spool in Spoolman.")}
            elif _editor.stale_list(data):
                result = {"ok": False, "text": _i18n.tr(_editor.STALE_LIST)}
            else:
                result = moon_set_spool(data.get("id"), data["spool"], data.get("confirm") is True, **selection)
        # The origin goes back with it: a confirmed resend names the list the spool was picked from.
        post({"type": "moon_spool", "id": data.get("id"), "spool": data.get("spool"), "origin": data.get("origin"), **selection, **result})
        post({"type": "live", "live": _live_updates.live_snapshot(), "usage": _netprinters.usage_state()})
    _filament_profiles.spawn(work)


def is_moonraker(base: str) -> bool:
    """True when the host answers like Moonraker. Raises URLError when it can't be reached, MoonAuthError when it is
    a Moonraker that needs a login (401 or 403)."""
    try:
        info = _moon_get(base, "/server/info")
    except urllib.error.HTTPError as exc:
        if exc.code in (401, 403):
            raise MoonAuthError(base, exc.code) from None
        return False
    except ValueError:
        return False
    return "klippy_state" in info or "moonraker_version" in info


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import capabilities as _capabilities  # noqa: E402
from . import core as _core  # noqa: E402
from . import editor as _editor  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import netprinters as _netprinters  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
