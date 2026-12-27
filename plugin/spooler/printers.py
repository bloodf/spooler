# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""The printers Spooler knows: settings, slots and their saved state."""

import re
import threading

PRINTER_SLOTS = {"ams": 4, "ht": 1, "ext": 1, "tool": 1}
# Manual printers: Bambu (Live Link over MQTT, the default) or a network printer read over HTTP.
NET_KINDS = ("prusalink", "octoprint")
# Flashforge (Creator 5 Pro, AD5X, Adventurer 5M): its LAN API on port 8898, with the serial number and check code.
PRINTER_TYPES = ("bambu",) + NET_KINDS + ("flashforge",)
# Printers whose prints are always asked before booking, never booked automatically: their report
# can't say which toolhead printed, some already book to Spoolman themselves, and a Flashforge has no
# job file to read (its grams come from the last slice).
ASK_ONLY = NET_KINDS + ("moonraker", "flashforge")


def clean_host(value: object, port: bool = False) -> str:
    """A printer address as typed: host, or host:port (and an https:// prefix kept) when port is
    allowed; '' when it isn't a usable address. http:// is dropped, it is the default."""
    text = str(value or "").strip()[:96]
    if not port:
        return text if len(text) <= 64 and re.fullmatch(r"[A-Za-z0-9.\-]+", text) else ""  # never a cut-short host
    scheme = ""
    low = text.lower()
    if low.startswith("https://"):
        scheme, text = "https://", text[8:]
    elif low.startswith("http://"):
        text = text[7:]
    text = text.rstrip("/")
    return scheme + text if re.fullmatch(r"[A-Za-z0-9.\-]+(:\d{1,5})?", text) and port_ok(text) else ""


def port_ok(netloc: str) -> bool:
    """No port, or one from 1 to 65535."""
    port = netloc.rpartition(":")[2] if ":" in netloc else ""
    return not port or (port.isdigit() and 1 <= int(port) <= 65535)


def _slot_spool(value: object, seen: set) -> str | None:
    """A slot's spool id as saved, or None; a spool already in another slot is dropped here."""
    spool = str(value)[:64] if value not in (None, "") else None
    if spool in seen:
        return None
    if spool:
        seen.add(spool)
    return spool


MAX_MANUAL = 16   # printers added by hand (owner, 2026-12-13: room for a print farm); ui/src/logic/printers.ts too


def parse_printers(value: object, seen: set | None = None) -> list[dict]:
    """Cleaned printers; a spool sits in at most one slot."""
    if not isinstance(value, list):
        return []
    seen = set() if seen is None else seen
    printers = []
    # The cap counts printers added by hand only: the page's list also holds the ones found from presets ("auto").
    for item in [i for i in value if isinstance(i, dict) and not i.get("auto")][:MAX_MANUAL]:
        units = []
        for unit in (item.get("units") if isinstance(item.get("units"), list) else [])[:8]:
            kind = unit.get("kind") if isinstance(unit, dict) else None
            if kind not in PRINTER_SLOTS or (kind == "ext" and any(u["kind"] == "ext" for u in units)):
                continue
            raw = unit.get("slots") if isinstance(unit.get("slots"), list) else []
            slots = [_slot_spool(raw[index] if index < len(raw) else None, seen)
                     for index in range(PRINTER_SLOTS[kind])]
            units.append({"kind": kind, "slots": slots})
        name = str(item.get("name") or "").strip()[:40] or "Printer"
        kind = item.get("type") if item.get("type") in PRINTER_TYPES else "bambu"
        net = kind in NET_KINDS
        serial = "" if net else re.sub(r"[^A-Za-z0-9]", "", str(item.get("serial") or ""))[:32]
        user = re.sub(r"[\x00-\x1f]", "", str(item.get("user") or "")).strip()[:64] if kind == "prusalink" else ""
        printers.append({"id": str(item.get("id") or f"p{len(printers) + 1}")[:32], "name": name, "units": units,
                         "ip": clean_host(item.get("ip"), port=net), "serial": serial, "type": kind, "user": user,
                         "slice_fill": item.get("slice_fill") is not False})
    return printers


MOON_TOOLS = 8   # extruder, extruder1 ... extruder7
MOON_GATES = 16  # MMU gates assigned by hand
# What the last poll of each Klipper printer found: {"tools": extruders, "managed": True when the printer
# reports its own spools (Snapmaker U1, AFC / Happy Hare lane_data, Anycubic ACE), so nothing is set by hand}.
_moon_found: dict = {}


def parse_moon_slots(value: object, seen: set) -> dict:
    """Spools assigned by hand to Klipper printers found from the presets ("auto-..." ids), by printer:
    one per toolhead (2 to 8 extruders) or per MMU gate (up to 16), and the slice fill switch."""
    out: dict = {}
    for item in value if isinstance(value, list) else []:
        pid = str(item.get("id") or "")[:48] if isinstance(item, dict) else ""
        # A printer reporting its own spools (or not polled yet) shows no slots: what it had stays saved.
        if not pid.startswith("auto-") or pid in out or len(out) >= 16 or item.get("managed"):
            continue
        tools: list = []
        gates: list = []
        for unit in (item.get("units") if isinstance(item.get("units"), list) else [])[:MOON_TOOLS + 1]:
            if not isinstance(unit, dict):
                continue
            raw = unit.get("slots") if isinstance(unit.get("slots"), list) else []
            if unit.get("kind") == "tool" and len(tools) < MOON_TOOLS:
                tools.append(_slot_spool(raw[0] if raw else None, seen))
            elif unit.get("kind") == "gate" and not gates:
                gates = [_slot_spool(v, seen) for v in raw[:MOON_GATES]]
        out[pid] = {"tools": tools, "gates": gates, "slice_fill": item.get("slice_fill") is not False}
    return out


def _slots_origin(settings: dict) -> str:
    """The spool source the slot assignments are for now: the Spoolman address (as origin_tag keeps it) or "bambu"."""
    return _spoolman_sync.origin_tag(_spoolman_sync._origin_key(settings))


def _foreign(settings: dict) -> bool:
    """The saved assignments were made for another Spoolman: its spool ids are other spools here. Saves from
    before Spooler noted the Spoolman (no origin) count as this one's."""
    noted = settings.get("slots_origin")
    noted = noted.get(_sources.source()) if isinstance(noted, dict) else None
    return isinstance(noted, str) and noted != _slots_origin(settings)


def _cleared(units: list[dict]) -> list[dict]:
    return [dict(u, slots=[None] * len(u["slots"])) for u in units]


def moon_saved(settings: dict | None = None) -> dict:
    """The saved hand assignments of the Klipper printers (parse_moon_slots), for this spool source."""
    settings = settings or _core.get_settings()
    saved = settings.get("moon_slots")
    mine = saved.get(_sources.source()) if isinstance(saved, dict) else None
    items = [dict(v, id=k, units=[{"kind": "tool", "slots": [s]} for s in v.get("tools") or []]
                  + [{"kind": "gate", "slots": v.get("gates") or []}])
             for k, v in (mine.items() if isinstance(mine, dict) else ()) if isinstance(v, dict)]
    out = parse_moon_slots(items, set())
    if _foreign(settings):   # set by hand again for this Spoolman
        out = {k: dict(v, tools=[None] * len(v["tools"]), gates=[None] * len(v["gates"])) for k, v in out.items()}
    return out


def moon_entry(printer: dict, saved: dict | None) -> dict:
    """A Klipper printer found from the presets, with the slots set by hand: one per toolhead when it has
    2 to 8 extruders, else its MMU gates; none on a printer that reports its own spools (managed)."""
    saved = saved or {}
    found = _moon_found.get(printer["id"]) or {}
    # Not polled yet: what the printer reports is unknown, so nothing is set by hand or filled until it is.
    entry = dict(printer, slice_fill=saved.get("slice_fill", True), managed=found.get("managed", True))
    if entry["managed"]:
        return entry
    count = found.get("tools", len(saved.get("tools") or []))
    # One extruder slot when Moonraker has no Spoolman integration to hold the active spool (found["solo"]).
    solo = bool(found.get("solo")) and count < 2 and not saved.get("gates")
    tools = (list(saved.get("tools") or []) + [None] * MOON_TOOLS)[:max(count, 1)] if count >= 2 or solo else []
    gates = [] if tools else list(saved.get("gates") or [])
    entry["units"] = [{"kind": "tool", "slots": [s]} for s in tools] + ([{"kind": "gate", "slots": gates}] if gates else [])
    return entry


def printers_cfg() -> list[dict]:
    """Saved printers, then the Moonraker printers found in OrcaSlicer's printer presets."""
    settings = _core.get_settings()
    saved = settings.get("printers")
    printers = parse_printers(saved.get(_sources.source())) if isinstance(saved, dict) else []
    if _foreign(settings):   # the printers stay; their spools are set by hand again for this Spoolman
        printers = [dict(p, units=_cleared(p["units"])) for p in printers]
    moon = moon_saved(settings)
    # A PrusaLink or OctoPrint printer added for a preset's address takes it over: the card found from the preset
    # (which can't link it: "not a Moonraker, Anycubic or Centauri Carbon printer") goes (SPL-014).
    taken = {_host_key(p.get("ip")) for p in printers if p.get("type") in NET_KINDS and p.get("ip")}
    # A Flashforge added by hand takes over its host whatever port the preset names (its API is on 8898).
    flash = {_host_key(p.get("ip")) for p in printers if p.get("type") == "flashforge" and p.get("ip")}
    return unique_names(printers + [moon_entry(p, moon.get(p["id"])) for p in _moonraker._auto_printers
                                    if _host_key(p["ip"]) not in taken and _host_key(p["ip"]).split(":")[0] not in flash])


def _host_key(ip: object) -> str:
    """host[:port], no scheme, lower case: as the page's hostKey."""
    return re.sub(r"^https?://", "", str(ip or "").strip().lower()).rstrip("/")


def unique_names(printers: list[dict]) -> list[dict]:
    """The printers with distinct names, so History and Recent bookings can tell them apart: the first keeps its
    name, a later one with the same name gets the first free number ("Prusa MK4 2")."""
    taken = {p["name"].casefold() for p in printers}
    seen: set = set()
    out = []
    for printer in printers:
        key = printer["name"].casefold()
        if key in seen:
            n = 2
            while f"{printer['name'][:36]} {n}".casefold() in taken:
                n += 1
            printer = dict(printer, name=f"{printer['name'][:36]} {n}")
            taken.add(printer["name"].casefold())
        seen.add(printer["name"].casefold())
        out.append(printer)
    return out


def save_printers(value: object, ask: bool = False, stale: bool = False, origin: str | None = None) -> bool:
    """Save the printers from the page (or a slice fill): the ones added by hand, and the slots set by hand on
    Klipper printers found from the presets. A Klipper printer missing from value keeps what it had. stale: the page
    held a list from before the spool source last changed (another server, or the same one with new credentials):
    nothing is saved, and the page is sent the saved printers to redraw from. origin: the source key the slots were
    chosen for; checked again in the locked write, so a Settings change just before it saves nothing either.
    False when nothing was saved."""
    if stale:
        bump_printers_rev()
        return False
    with _printers_lock:
        return _save_printers(value, ask, origin)


def save_from_page(data: dict) -> bool:
    """The Printer tab's save. Refused (False) when the list its spools were picked from, or the printers it edited,
    came from a source Settings left since: their spool ids are another server's."""
    key, gen = _spoolman_sync.current_origin()
    stale = any(isinstance(o, int) and not isinstance(o, bool) and o != gen for o in (data.get("origin"), data.get("cfg_origin")))
    return save_printers(data.get("printers"), ask=True, stale=stale, origin=key)


def _save_printers(value: object, ask: bool = False, origin: str | None = None) -> bool:
    moved = []

    def changes(settings: dict) -> dict:
        if origin is not None and _spoolman_sync._origin_key(settings) != origin:
            moved.append(True)
            return {}
        return _printer_changes(settings, value)
    if not _core.update_settings(changes) or moved:   # not written, or Settings moved to another source meanwhile:
        bump_printers_rev()                              # nothing saved; the page redraws from what is
        return False
    _moonraker.rename_auto(_core.get_settings())
    _live_updates.prune_codes()  # a printer removed takes its access code with it
    if ask:   # on the UI thread, before _local_sync starts a link that would reach a new address first
        ask_net_origins()
    _live_updates._local_sync()
    return True


_asked: set = set()   # PrusaLink, OctoPrint and Flashforge addresses asked for this session


def ask_net_origins() -> None:
    """On the UI thread, after the Printer tab saved: a PrusaLink or OctoPrint printer's address is asked for now, once
    for the whole host. Asked later from the poll thread, OrcaSlicer would ask for each URL apart (urllib) and the
    request would fail while the prompt is open."""
    for printer in printers_cfg():
        if printer.get("type") in NET_KINDS + ("flashforge",) and printer.get("ip"):
            base = _flashforge.ff_base(printer["ip"]) if printer["type"] == "flashforge" else _moonraker.moon_base(printer["ip"])
            if base and base not in _asked:
                _asked.add(base)
                _core.ask_origin(base)


def remove_auto(host: object, gone: bool = True) -> bool:
    """Remove a printer found from the presets from the Printer tab (gone), or add it back. It stays removed,
    across restarts and new preset snapshots, until added back. False when no such printer is found, or the
    settings could not be saved."""
    with _printers_lock:
        pool = _moonraker._auto_printers if gone else _moonraker._removed_printers
        if not isinstance(host, str) or host not in {p["ip"] for p in pool}:
            return False
        if not _core.update_settings(lambda settings: {"printer_removed": sorted(
                (_moonraker.removed_hosts(settings) | {host}) if gone else (_moonraker.removed_hosts(settings) - {host}))}):
            return False   # not saved: the list stays as it was, and the page redraws from it
        _moonraker.set_removed(host, gone)
        _printers_rev["n"] += 1  # every open page takes the new list
        _live_updates.prune_codes()
        _live_updates._local_sync()  # a removed printer's connection stops; one added back starts
        return True


def removed_printers() -> list[dict]:
    """The printers found from the presets that the user removed, to offer adding them back."""
    return [{"ip": p["ip"], "name": p["name"]} for p in _moonraker._removed_printers]


def _printer_changes(settings: dict, value: object) -> dict:
    """The printers and moon_slots keys after saving value over these settings."""
    saved = dict(settings["printers"]) if isinstance(settings.get("printers"), dict) else {}
    seen: set = set()
    saved[_sources.source()] = parse_printers(value, seen)
    moon = dict(settings["moon_slots"]) if isinstance(settings.get("moon_slots"), dict) else {}
    old = moon_saved(settings)
    new = parse_moon_slots(value, seen)
    for pid, entry in new.items():
        # Slots the page didn't show stay: toolheads past the extruders found now, and the gates of a printer
        # showing toolheads. Only the gate count chosen on the page removes gates.
        before = old.get(pid) or {}
        tail = [_slot_spool(v, seen) for v in (before.get("tools") or [])[len(entry["tools"]):]]
        entry["tools"] = (entry["tools"] + tail)[:MOON_TOOLS]
        if len(entry["tools"]) >= 2 and not entry["gates"]:
            entry["gates"] = [_slot_spool(v, seen) for v in before.get("gates") or []]

    def free(ids: list) -> list:
        return [None if s in seen else s for s in ids]
    kept = {k: dict(v, tools=free(v["tools"]), gates=free(v["gates"])) for k, v in old.items()
            if k not in new}
    moon[_sources.source()] = {**kept, **new}
    noted = dict(settings["slots_origin"]) if isinstance(settings.get("slots_origin"), dict) else {}
    noted[_sources.source()] = _slots_origin(settings)
    return {"printers": saved, "moon_slots": moon, "printer_names": _name_changes(settings, value), "slots_origin": noted}


def _name_changes(settings: dict, value: object) -> dict:
    """The names given to printers found from the presets, by host address, after saving value: an entry
    carrying "custom_name" sets it, or clears it when empty. Hosts no preset has now keep theirs."""
    names = _moonraker.printer_names(settings)
    hosts = {p["ip"] for p in _moonraker._auto_printers}
    for item in value if isinstance(value, list) else []:
        if isinstance(item, dict) and item.get("auto") and "custom_name" in item and item.get("ip") in hosts:
            custom = re.sub(r"[\x00-\x1f]", " ", str(item.get("custom_name") or "")).strip()[:40]
            names = {k: v for k, v in names.items() if k != item["ip"]} | ({item["ip"]: custom} if custom else {})
    return names


_printers_rev = {"n": 0}  # bumped when Spooler itself changes the saved printers (slice fill)
# One writer of the saved printers at a time: the page, a slice fill and a pick answer run on different threads.
_printers_lock = threading.RLock()


def bump_printers_rev() -> None:
    with _printers_lock:
        _printers_rev["n"] += 1


def printer_state() -> dict:
    codes = _live_updates.read_codes()
    # Every printer stays listed, a preset's host that is neither Moonraker nor Anycubic too (link "none", said on
    # its card): hiding it made the printers found from the presets vanish once the first probe answered.
    printers = [dict(p, has_code=p.get("kind") == "moonraker" or bool(codes.get(_live_updates._code_key(p["id"]))))
                for p in printers_cfg()]
    live = any(p["ip"] and p["has_code"] for p in printers)
    return {"printers": printers, "printers_origin": _spoolman_sync.current_origin()[1], "removed_printers": removed_printers(), "live_ok": live, "usage": _netprinters.usage_state(), "progress": _core.progress_settings(),
            "stats": _core.stats_settings(), "printers_rev": _printers_rev["n"], "slice_picks": list(_netprinters._slice_picks),
            "slice_map": _netprinters.slice_map(), "printer_presets": list(_filament_profiles._ui_snap.get("presets") or [])}


def live_message() -> dict:
    """The Printer tab's poll reply: live state, the booking list, and the saved printers when
    Spooler changed them itself (a slice filled the toolheads), so the page doesn't save over it."""
    msg = {"type": "live", "live": _live_updates.live_poll(), "usage": _netprinters.usage_state(), "printers_rev": _printers_rev["n"],
           "slice_picks": list(_netprinters._slice_picks), "printer_presets": list(_filament_profiles._ui_snap.get("presets") or []), "rfid": _rfid.rfid_offers()}
    if _printers_rev["n"]:
        state = printer_state()
        msg["printers"], msg["printers_origin"] = state["printers"], state["printers_origin"]
        msg["removed_printers"] = removed_printers()
    return msg


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import core as _core  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import flashforge as _flashforge  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import netprinters as _netprinters  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
