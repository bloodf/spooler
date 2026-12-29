# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Card actions on the Spools tab and the spool editor (Add Spool, Edit Spool)."""

import copy
import datetime
import json
import math
import re
import time
import urllib.error
import urllib.parse
import uuid

from . import core as _core
from . import filament_profiles as _filament_profiles

# --- Card actions on the Spools tab --------------------------------------------------------
# One message from either UI host: {"type": "spool_action", "action": ..., "id": ...}. The page is
# untrusted input, so everything is checked here before it reaches Spoolman.
SPOOL_ACTIONS = ("weigh", "use", "archive", "unarchive", "move", "add", "open", "dried", "clear_dried",
                 "comment", "remaining", "bind", "unbind")
MAX_GRAMS = 100000.0
LOCATION_MAX = 64  # Spoolman's own limit
COMMENT_MAX = 1024  # Spoolman's own limit
ADD_MAX = 20  # spools added in one go (a multi-pack); more is a typo


def _action_grams(value: object, zero: bool = False) -> float | None:
    """A positive (or, with zero, not negative), finite gram count up to MAX_GRAMS, from a number or
    numeric text (a decimal comma too); else None."""
    if isinstance(value, bool) or not isinstance(value, (int, float, str)):
        return None
    # "1,250" or "1.250": a thousands sign in English or German, so 1250 as the page shows it; text can't say which
    # (the page sends the number it read in its language), so neither is taken as 1.25. Nor is more than one sign.
    if isinstance(value, str) and (re.fullmatch(r"\s*\d+[.,]\d{3}\s*", value) or len(re.findall(r"[.,]", value)) > 1):
        return None
    try:
        grams = float(value.strip().replace(",", ".") if isinstance(value, str) else value)
    except (ValueError, OverflowError):  # OverflowError: an int too large for a float
        return None
    if not math.isfinite(grams):
        return None
    grams = round(grams, 1)  # what Spoolman is sent: 0.04 g is 0.0 g, never a "Used 0.0 g" that changed nothing
    low_ok = grams >= 0 if zero else grams > 0
    return grams if math.isfinite(grams) and low_ok and grams <= MAX_GRAMS else None


def _pos_int(value: object) -> int | None:
    return value if isinstance(value, int) and not isinstance(value, bool) and value > 0 else None


def today() -> datetime.date:
    return datetime.date.today()


DRIED_NO_VERSION = ("Spooler couldn't read Spoolman's version, so it can't tell whether changing the dried date "
                    "would erase this spool's other extra fields. Nothing was written; check the connection and try again.")
DRIED_NO_CLEAR = ("This Spoolman can't remove a spool's dried date; Spoolman 0.26 or newer can. Nothing was written; "
                  "mark it dried again to change the date.")
DRIED_NO_EXTRA = ("Spooler couldn't read this spool's extra fields, and this Spoolman version replaces all of them "
                  "on a change. Nothing was written.")


def _dried_extra(sid: int, value: str | None) -> dict | str:
    """The extra map to PATCH for the dried date, or why nothing may be written.

    From Spoolman 0.22.0 the map is merged key by key: only the dried key is sent. Only from 0.26.0
    does a null remove it, so on 0.22 to 0.25 the date can be set but not removed. Before 0.22 a
    PATCH replaced the whole map, so the spool's extra fields are read again and sent back whole,
    with only the dried key changed. A change made by someone else between that read and the PATCH
    can still be lost there: Spoolman's PATCH has no precondition.
    """
    version = _spoolman_sync.spoolman_version(fresh=True)
    if version is None:
        return _i18n.tr(DRIED_NO_VERSION)
    if version >= _spoolman_sync.SPOOLMAN_EXTRA_MERGE or (version >= _spoolman_sync.SPOOLMAN_EXTRA_PARTIAL and value is not None):
        return {_core.DRIED_FIELD: value}
    if version >= _spoolman_sync.SPOOLMAN_EXTRA_PARTIAL:
        return _i18n.tr(DRIED_NO_CLEAR)
    spool = _spoolman_sync.spoolman_call("GET", f"spool/{sid}")
    extra = spool.get("extra") if isinstance(spool, dict) else None
    if not isinstance(extra, dict) or not all(isinstance(k, str) and isinstance(v, str) for k, v in extra.items()):
        return _i18n.tr(DRIED_NO_EXTRA)
    kept = {k: v for k, v in extra.items() if k != _core.DRIED_FIELD}
    return {**kept, _core.DRIED_FIELD: value} if value is not None else kept


def _binds(location: object, letter: str, names: tuple, number: int, others: tuple = (), exact: bool = False) -> bool:
    """Whether a Spoolman location binds slot <letter><number> on this printer; exact: only under one of its
    names (a U1's loose "ends in U1" form counts only when not exact, and never for another printer's name)."""
    if letter == "T":
        return _moonraker._bound_here(location, names, number, others) > (1 if exact else 0)
    return _moonraker._location_key(location) in {_moonraker._location_key(_moonraker.location_for(name, letter, number)) for name in names}


def _slot_spool(sid: int) -> dict | None:
    """Read the location just before changing it. Never clear a slot based on cached data."""
    item = _spoolman_sync.spoolman_call("GET", f"spool/{sid}")
    if isinstance(item, dict) and _pos_int(item.get("id")) == sid and not item.get("archived"):
        return item
    return None


def slot_bind(sid: int, pid: object, slot: object, on: bool) -> dict:
    """Link spool sid to a live printer's slot, or unlink it, as the spool's Spoolman location, read back by
    whoever shows the slot: "<printer name> T<n>" for a Snapmaker U1 toolhead (U1 Control), "<printer name> S<n>"
    for an Anycubic Kobra ACE or spool holder slot (Kobra Control) and "<printer name> C<n>" for an Elegoo CANVAS
    slot (Spooler itself; C1 is also the spool holder of a Centauri Carbon with no CANVAS); n = unit id * 4 + slot + 1. "<printer name> A<n>" for a Bambu printer on Live Link
    (Spooler itself), n = the printer's tray number + 1 (254 the external spool), and for a Flashforge printer on
    Live Link, n = 1 to 16 and only a slot its card offers (flashforge.ff_offers). Linking clears that location from any other spool that
    holds it, so one spool is in each slot. Nothing is sent to the printer. Refused for every other printer:
    their slots are the printer's own (Bambu, Happy Hare, AFC) or set on the printer's card."""
    no = lambda text: {"ok": False, "text": text}  # noqa: E731
    with _live_updates._live_lock:
        state = copy.deepcopy(_live_updates._live["printers"].get(str(pid)) or {})
    letter = state.get("bind") or ""
    bambu = letter == _live_updates.BAMBU_LINK   # slot: the printer's tray number, 254 the external spool
    top = 255 if bambu else _moonraker.LANE_MAX
    number = slot + 1 if isinstance(slot, int) and not isinstance(slot, bool) and 0 <= slot < top else 0
    printer = next((p for p in (_printers.printers_cfg() if bambu else _moonraker._auto_printers) if p["id"] == str(pid)), None)
    if printer is None or letter not in ("T", "S", "C", "A") or not number or (letter == "T" and number > _printers.MOON_TOOLS):
        return no(_i18n.tr("Spooler can only link a spool to a Snapmaker U1 toolhead, an Anycubic Kobra ACE or spool holder slot, an Elegoo CANVAS slot, or a slot of a Bambu or Flashforge printer on Live Link."))
    # A Flashforge card offers A1 to A16, only the slots the printer reports: anything else is refused before Spoolman is read.
    if printer.get("type") == "flashforge" and not _flashforge.ff_offers(state, slot, on):
        return no(_i18n.tr("That slot isn't on the printer's card now. Refresh and check the slot before trying again."))
    source = state.get("slot_source") if letter == "S" else None
    if bambu:   # Spooler's own link, under the card's name: no other plugin reads it
        names, others, exact = (printer["name"],), (), True
        location = _moonraker.location_for(printer["name"], letter, number)
    else:
        # A CANVAS slot is Spooler's own: it links under the card's name. U1 and Kobra slots under the name the peer
        # publishes for this address, else as before (the peer's name for the printer it shows, else the model).
        host, fallback = printer["ip"], printer["name"]
        target, own = _peers.target_for_host(host), fallback if letter == "C" else ""
        plugin = {"T": _peers.U1CONTROL, "S": _peers.KOBRACONTROL}.get(letter, "")
        names, others, write = _peers.slot_locations(target, host, own, plugin=plugin, fallback=fallback, source=source)
        if not write:
            return no(_i18n.tr("Another printer uses this slot name. Give the printers distinct names and refresh."))
        exact = _peers.location_known(host, own)
        location = _moonraker.location_for(write, letter, number)

    def still_current(clearing: dict | None = None) -> bool:
        if letter not in ("T", "S"):
            return True
        # Spoolman reads can outlive a handover. Never hold the live lock across I/O.
        if letter == "S":
            held = _peers.kobra_holds(host)
            if held is not None and not held["connected"]:
                return False
            if (_peers.kobra_source(held) if held else None) != source:
                return False
        publications = _peers.slot_publications() if source is None else None
        current_names, current_others, current_write = _peers.slot_locations(
            target, host, plugin=plugin, fallback=fallback, source=source, publications=publications)
        if (current_names, current_write) != (names, write):
            return False
        # An older companion can leave the same model as a fallback when it moves to another address.
        key = _moonraker._location_key
        claimed = {key(n) for n in current_others} - {key(n) for n in others}
        if any(key(n) in claimed for n in names):
            return False
        # A loose U1 suffix may have acquired an owner even though our own names stayed the same.
        if letter == "T" and clearing is not None:
            known = bool(any(publications[0].values()) or current_others)
            if not _binds(clearing.get("location"), letter, names, number, current_others, exact=on and known):
                return False
        with _live_updates._live_lock:
            now = _live_updates._live["printers"].get(str(pid)) or {}
            card = next((p for p in _moonraker._auto_printers if p["id"] == str(pid)), None)
            return (now.get("bind") == letter and now.get("slot_source") == source
                    and card is not None and (card["ip"], card["name"]) == (host, fallback)
                    and _peers.target_for_host(host) == target)

    spools = _core._spool_cache["spools"] or []
    spool = _moonraker._spool_by_id(sid, spools)
    current = _slot_spool(sid) if spool is not None else None
    if current is None:
        return no(_i18n.tr("That spool isn't in Spoolman, or it is archived."))
    # A fresh location can match the first of several active rows for the same spool.
    if _moonraker._duplicate_spool_id(current["id"], spools):
        return no(_i18n.tr("Spooler could not finish that. Check the spool in Spoolman."))
    if _moonraker._location_key(spool.get("location")) != _moonraker._location_key(current.get("location")):
        return no(_i18n.tr("The spool's location changed. Refresh and check the slot before trying again."))
    if not on and not _binds(current.get("location"), letter, names, number, others):
        return no(_i18n.tr("Spool {spool} isn't linked to {slot}.", spool=_rfid.spool_word(sid), slot=location))
    if not still_current(None if on else current):
        return no(_i18n.tr("That slot isn't on the printer's card now. Refresh and check the slot before trying again."))
    if not on:
        _spoolman_sync.spoolman_call("PATCH", f"spool/{sid}", {"location": None})
        _core.place_spools({sid: None})   # the page's next list is the cached one, already right
        _peers.links_changed()
        _elegoo.redraw(str(pid))
        return {"ok": True, "patched": True, "text": _i18n.tr("Spool {spool} is no longer linked to {slot}.", spool=_rfid.spool_word(sid), slot=location)}
    _spoolman_sync.spoolman_call("PATCH", f"spool/{sid}", {"location": location})
    # The kept lists change once, at the end: a live report made meanwhile never sees two spools in the slot.
    moves = {sid: location}
    # Re-read all occupants after the link and each previous occupant before unlinking. An unavailable
    # list is never permission to fall back to the cache, which could erase another window's move.
    try:
        live = _spoolman_sync.spoolman_call("GET", "spool")
        if not isinstance(live, list) or not all(isinstance(s, dict) and _pos_int(s.get("id")) for s in live):
            raise ValueError("Invalid spool list")
        linked = _moonraker._spool_by_id(sid, live)
        if (not linked or not still_current() or _moonraker._duplicate_spool_id(sid, live)
                or _moonraker._location_key(linked.get("location")) != _moonraker._location_key(location)):
            raise ValueError("Link no longer current")
        for other in live:
            # A loose "<anything> U1 T<n>" may be another U1's. When names are known only exact links count.
            oid = other["id"]
            if oid == sid or other.get("archived") or not _binds(other.get("location"), letter, names, number, others, exact):
                continue
            fresh = _slot_spool(oid)
            if fresh is None or _moonraker._duplicate_spool_id(oid, live):
                raise ValueError("Could not verify slot occupant")
            if not still_current(other):
                raise ValueError("Slot publisher changed")
            if _moonraker._location_key(fresh.get("location")) != _moonraker._location_key(other.get("location")):
                moves[oid] = fresh.get("location")
                continue
            _spoolman_sync.spoolman_call("PATCH", f"spool/{oid}", {"location": None})
            moves[oid] = None
    except Exception as exc:  # the link was saved, even when cleanup failed
        _core.log.warning("Could not verify the other slot links: %s", exc)
        return {"ok": False, "patched": True, "text": _i18n.tr(
            "Spoolman accepted the link, but other links could not be verified. Refresh and check {slot} in Spoolman.", slot=location)}
    finally:
        _core.place_spools(moves)
        _peers.links_changed()
        _elegoo.redraw(str(pid))
    return {"ok": True, "patched": True, "text": _i18n.tr("Spool {spool} linked to {slot}.", spool=_rfid.spool_word(sid), slot=location)}


def _new_spool_word(sid: object, added: object, fid: object, typed: dict | None = None) -> str:
    """How a spool just added is named: from Spoolman's answer, else its filament as cached or as typed."""
    if isinstance(added, dict) and added.get("filament"):
        return _rfid.spool_word(sid, added)
    known = next((s for s in _core._spool_cache["spools"] or [] if (s.get("filament") or {}).get("id") == fid), None)
    return _rfid.spool_word(sid, known or {"filament": {k: v for k, v in (typed or {}).items() if k in ("name", "material")}})


def _spool_write(action: str, sid: int, data: dict) -> dict:
    no = lambda text: {"ok": False, "text": text}  # noqa: E731
    if action in ("weigh", "use"):
        grams = _action_grams(data.get("grams"))
        if grams is None:
            return no(_i18n.tr("Enter a weight between 0 and {max} g.", max=_i18n.fmt_num(MAX_GRAMS, group=True)))
        if action == "use":
            # The cached list as it stands, read once and before the write: two active rows for this id are not told
            # apart by their order, and a list read while the PUT is in flight must not rename or reprice what it booked.
            cached = _core._spool_cache["spools"] or []
            if _moonraker._duplicate_spool_id(sid, cached):
                return no(_i18n.tr("Spooler could not finish that. Check the spool in Spoolman."))
            known = copy.deepcopy(_moonraker._spool_by_id(sid, cached))   # None: not in the catalogue
            word = _rfid.spool_word(sid, known if known is not None else {})   # {}: no second read of the cache for a spool not in it
            _rfid.spoolman_use(sid, grams)
            text = _i18n.tr("Used {grams} g of spool {spool}.", grams=_i18n.fmt_num(grams, 1, group=True), spool=word)
            return {"ok": True, "text": " ".join(filter(None, [text, _note_use(sid, grams, {sid: known} if known else {})]))}
        _spoolman_sync.spoolman_call("PUT", f"spool/{sid}/measure", {"weight": round(grams, 1)})
        return {"ok": True, "text": _i18n.tr("Spool {spool} set from a scale weight of {grams} g.", spool=_rfid.spool_word(sid), grams=_i18n.fmt_num(grams, 1, group=True))}
    if action in ("archive", "unarchive"):
        _spoolman_sync.spoolman_call("PATCH", f"spool/{sid}", {"archived": action == "archive"})
        return {"ok": True, "text": _i18n.tr("Spool {spool} archived." if action == "archive" else "Spool {spool} unarchived.", spool=_rfid.spool_word(sid))}
    if action == "move":
        location = data.get("location")
        if not isinstance(location, str) or len(location.strip()) > LOCATION_MAX:
            return no(_i18n.tr("A location is text of at most {max} characters.", max=LOCATION_MAX))
        location = " ".join(location.split())
        _spoolman_sync.spoolman_call("PATCH", f"spool/{sid}", {"location": location or None})
        _core.place_spools({sid: location or None})   # the page's next list is the cached one, already right
        _peers.links_changed()   # a location typed here may link or unlink a slot of U1 Control or Kobra Control
        _elegoo.redraw_all()
        return {"ok": True, "patched": True, "text": _i18n.tr("Spool {spool} moved to {location}.", spool=_rfid.spool_word(sid), location=location) if location
                else _i18n.tr("Spool {spool} has no location now.", spool=_rfid.spool_word(sid))}
    if action in ("bind", "unbind"):
        return slot_bind(sid, data.get("printer"), data.get("slot"), action == "bind")
    if action in ("dried", "clear_dried"):
        _filament_profiles.ensure_fields()
        value = json.dumps(f"{today().isoformat()}T00:00:00+00:00") if action == "dried" else None
        extra = _dried_extra(sid, value)
        if isinstance(extra, str):
            return no(extra)
        _spoolman_sync.spoolman_call("PATCH", f"spool/{sid}", {"extra": extra})
        return {"ok": True, "text": _i18n.tr("Spool {spool} marked as dried today." if action == "dried"
                                       else "Spool {spool} has no dried date now.", spool=_rfid.spool_word(sid))}
    if action == "remaining":
        grams = _action_grams(data.get("grams"), zero=True)
        if grams is None:
            return no(_i18n.tr("Enter the grams left, from 0 to {max} g.", max=_i18n.fmt_num(MAX_GRAMS, group=True)))
        _spoolman_sync.spoolman_call("PATCH", f"spool/{sid}", {"remaining_weight": round(grams, 1)})
        return {"ok": True, "text": _i18n.tr("Spool {spool} now has {grams} g left.", spool=_rfid.spool_word(sid), grams=_i18n.fmt_num(grams, 1, group=True))}
    if action == "comment":
        text = data.get("comment")
        if not isinstance(text, str) or len(text.strip()) > COMMENT_MAX:
            return no(_i18n.tr("A note is text of at most {max} characters.", max=COMMENT_MAX))
        text = text.strip()
        _spoolman_sync.spoolman_call("PATCH", f"spool/{sid}", {"comment": text or None})
        return {"ok": True, "text": _i18n.tr("Saved the note on spool {spool}." if text else "Spool {spool} has no note now.", spool=_rfid.spool_word(sid))}
    if action == "add":
        fid = _pos_int(data.get("filament"))
        if fid is None:
            return no(_i18n.tr("That spool has no filament to copy."))
        count = data.get("count", 1)
        if _pos_int(count) is None or count > ADD_MAX:
            return no(_i18n.tr("Add 1 to {max} spools at a time.", max=ADD_MAX))
        made: list = []
        for _ in range(count):
            try:
                added = _spoolman_sync.spoolman_call("POST", "spool", {"filament_id": fid})
                made.append(added if isinstance(added, dict) else {})
            except Exception as exc:
                if not made:
                    raise
                # Each POST is its own spool: say how many exist, so none is added twice by a retry.
                _core.log.warning("Adding spool %d of %d failed: %s", len(made) + 1, count, exc)
                if _rfid.maybe_applied(exc):   # the next one may exist too: checked before a retry adds it again
                    return no(_i18n.tr(ADD_MAYBE, added=len(made), count=count, name=_new_spool_word(made[0].get("id"), made[0], fid),
                                       error=_rfid._spoolman_error(exc)))
                return no(_i18n.tr("Added {added} of {count} spools of {name}, then Spoolman refused the next one: {error}",
                                   added=len(made), count=count, name=_new_spool_word(made[0].get("id"), made[0], fid), error=_rfid._spoolman_error(exc)))
        name = _new_spool_word(made[0].get("id"), made[0], fid)
        if count == 1:
            return {"ok": True, "text": _i18n.tr("Added a spool of {name}.", name=name)}
        return {"ok": True, "text": _i18n.tr("Added {count} spools of {name}.", count=count, name=name)}
    url = getattr(_spoolman_sync._op, "origin", None)[0] if getattr(_spoolman_sync._op, "origin", None) else _sources.clean_url(_core.get_settings().get("spoolman_url"))
    # The plain address (owner, 2026-12-09): never a user name and password in it; the browser asks for the login.
    url = _core.split_auth(url)[0]
    # Only a web address: a file:// or other scheme synced in as Spoolman's would launch whatever it names.
    if urllib.parse.urlsplit(url).scheme in ("http", "https") and _plate_check.open_url(f"{url}/spool/show/{sid}", notify=False):
        return {"ok": True, "text": _i18n.tr("Opened spool {spool} in Spoolman.", spool=_rfid.spool_word(sid))}
    return no(_i18n.tr("Could not open {url}.", url=f"{url}/spool/show/{sid}"))


# --- Spool editor: Add Spool and Edit Spool ----------------------------------------------------
# Every value from the page is checked against these tables of Spoolman's own fields before
# anything is sent. An edit sends only the fields the user changed, after reading Spoolman again:
# a field someone changed in Spoolman since the editor read it keeps Spoolman's value.
# kind, then (low, high) for numbers or the most characters for text. "pos" excludes the low end;
# "need" is "pos" that can't be cleared (Spoolman requires it), "grams" is "num" that can't be:
# Spoolman computes with a spool's weights and fails on an empty one.
SPOOL_FORM = {"initial_weight": ("grams", 0, MAX_GRAMS), "remaining_weight": ("grams", 0, MAX_GRAMS),
              "location": ("text", LOCATION_MAX), "lot_nr": ("text", 64), "price": ("num", 0, 1e7),
              "comment": ("text", COMMENT_MAX), "archived": ("bool",)}
FILAMENT_FORM = {"name": ("text", 64), "material": ("text", 64), "color_hex": ("hex",), "multi_color_hexes": ("hexes",),
                 "multi_color_direction": ("choice", "coaxial", "longitudinal"), "diameter": ("need", 0, 10),
                 "density": ("need", 0, 100), "settings_extruder_temp": ("int", 0, 600), "settings_bed_temp": ("int", 0, 300),
                 "weight": ("pos", 0, MAX_GRAMS), "spool_weight": ("num", 0, MAX_GRAMS), "vendor": ("text", 64)}
COLOUR_KEYS = ("color_hex", "multi_color_hexes", "multi_color_direction")
EDITOR_OWN = {"tag", _filament_profiles.ORCA_SETTINGS_FIELD, _core.DRIED_FIELD, _filament_profiles.USE_WITH_FIELD, _filament_profiles.PRESET_LINK_FIELD, *_filament_profiles.CALIBRATION_FIELDS}  # Spooler's own fields: never from the editor
EDITOR_INVALID = "The value for {field} isn't valid; nothing was written."
EDITOR_NO_VERSION = ("Spooler couldn't read Spoolman's version, so it can't tell how this Spoolman saves extra fields. "
                     "Nothing was written; check the connection and try again.")
EDITOR_NO_CLEAR = "This Spoolman can't empty an extra field ({fields}); Spoolman 0.26 or newer can. Nothing was written."
EDITOR_NO_EXTRA = ("Spooler couldn't read the extra fields Spoolman holds, and this Spoolman version replaces all of them "
                   "on a change. Nothing was written.")
_BAD = object()


def _form_value(spec: tuple, value: object) -> object:
    """One form value checked against its spec: the value to send (None clears), or _BAD."""
    kind = spec[0]
    if kind == "bool":
        return value if isinstance(value, bool) else _BAD
    if value is None or (isinstance(value, str) and not value.strip()):
        return _BAD if kind in ("need", "grams") else None
    if kind == "text":
        if not isinstance(value, str) or len(value.strip()) > spec[1]:
            return _BAD
        # A note keeps its line breaks; a one-line field gets single spaces.
        return value.strip() if spec[1] == COMMENT_MAX else " ".join(value.split())
    if kind == "choice":
        return value if value in spec[1:] else _BAD
    if kind == "hex":
        text = str(value).strip().lstrip("#").upper() if isinstance(value, str) else ""
        return text if re.fullmatch(r"[0-9A-F]{6}([0-9A-F]{2})?", text) else _BAD
    if kind == "hexes":
        parts = [_form_value(("hex",), x) for x in value.split(",")] if isinstance(value, str) else [_BAD]
        return ",".join(parts) if len(parts) > 1 and all(isinstance(p, str) for p in parts) else _BAD
    if isinstance(value, bool) or not isinstance(value, (int, float, str)):
        return _BAD
    try:
        number = float(value.strip().replace(",", ".") if isinstance(value, str) else value)
    except (ValueError, OverflowError):  # OverflowError: an int too large for a float
        return _BAD
    low_ok = number > spec[1] if kind in ("pos", "need") else number >= spec[1]
    if not (math.isfinite(number) and low_ok and number <= spec[2]) or (kind == "int" and number != int(number)):
        return _BAD
    return int(number) if kind == "int" else round(number, 4)


def _extra_value(field: dict, value: object) -> object:
    """A typed extra-field value as the JSON text Spoolman keeps (None removes it), or _BAD."""
    kind, choices = field.get("field_type"), field.get("choices") or []
    if value is None or value == "" or value == []:
        return None
    whole = kind in ("integer", "integer_range")
    # An int is checked by size: math.isfinite overflows on one too large for a float (Spoolman keeps int64).
    number = lambda x: (not isinstance(x, bool) and isinstance(x, (int, float))  # noqa: E731
                        and (abs(x) < 2 ** 63 if isinstance(x, int) else math.isfinite(x)) and (not whole or x == int(x)))
    as_int = lambda x: int(x) if whole and x is not None else x  # noqa: E731  Spoolman wants 3, not 3.0
    if kind == "boolean":
        ok = isinstance(value, bool)
    elif kind in ("integer", "float"):
        ok = number(value)
        value = as_int(value) if ok else value
    elif kind in ("integer_range", "float_range"):
        ok = (isinstance(value, list) and len(value) == 2
              and all(x is None or number(x) for x in value) and value != [None, None])
        value = [as_int(x) for x in value] if ok else value
    elif kind == "choice" and field.get("multi_choice"):
        ok = isinstance(value, list) and all(isinstance(x, str) and x in choices for x in value)
    elif kind == "choice":
        ok = isinstance(value, str) and value in choices
    elif kind == "datetime":
        try:
            ok = isinstance(value, str) and datetime.datetime.fromisoformat(value.strip()) is not None
        except ValueError:
            ok = False
    else:
        ok = isinstance(value, str) and len(value) <= COMMENT_MAX
    return json.dumps(value) if ok else _BAD


def _clean_form(form: dict, values: object, fields: list | None) -> dict | str:
    """The checked {field: value} of a page form ({"extra": {...}} inside), or the error text."""
    if not isinstance(values, dict):
        return _i18n.tr(EDITOR_INVALID, field="form")
    known = {f.get("key"): f for f in fields or [] if isinstance(f, dict)}
    out: dict = {}
    for key, value in values.items():
        if key == "extra":
            if not isinstance(value, dict):
                return _i18n.tr(EDITOR_INVALID, field=key)
            extra = {}
            for name, raw in value.items():
                text = _extra_value(known[name], raw) if name in known and name not in EDITOR_OWN else _BAD
                if text is _BAD:
                    return _i18n.tr(EDITOR_INVALID, field=name)
                extra[name] = text
            out["extra"] = extra
            continue
        clean = _form_value(form[key], value) if key in form else _BAD
        if clean is _BAD:
            return _i18n.tr(EDITOR_INVALID, field=key)
        out[key] = clean
    return out


def _vendor_id(name: str | None) -> int | None:
    """The Spoolman vendor of that name (case and spacing ignored), added when there is none."""
    if not name:
        return None
    for vendor in _spoolman_sync.spoolman_call("GET", "vendor") or []:
        if isinstance(vendor, dict) and _plate_check._norm(vendor.get("name")) == _plate_check._norm(name) and _pos_int(vendor.get("id")):
            return vendor["id"]
    return _spoolman_sync.spoolman_call("POST", "vendor", {"name": name})["id"]


def _for_spoolman(clean: dict, now: dict | None = None) -> dict:
    """A checked filament form as Spoolman's fields: the vendor by id, and the colour as one group.
    Spoolman checks the three colour fields together on every write (one colour and no direction,
    or several with one), so a change to any of them sends all three, the rest as Spoolman has them."""
    body = dict(clean)
    if "vendor" in body:
        body["vendor_id"] = _vendor_id(body.pop("vendor"))
    if any(key in body for key in COLOUR_KEYS):
        for key in COLOUR_KEYS:
            body.setdefault(key, (now or {}).get(key))
        if body["multi_color_hexes"]:
            body.update(color_hex=None, multi_color_direction=body["multi_color_direction"] or "coaxial")
        else:
            body.update(multi_color_hexes=None, multi_color_direction=None)
    return body


def _create_body(clean: dict) -> dict:
    """A create sends no empty field: Spoolman's defaults stand for them."""
    body = {k: v for k, v in clean.items() if v is not None}
    if body.get("extra"):
        body["extra"] = {k: v for k, v in body["extra"].items() if v is not None}
    return {k: v for k, v in body.items() if v != {}}


def _editor_fields() -> dict:
    return {kind: [f for f in _spoolman_sync.spoolman_call("GET", f"field/{kind}") or [] if isinstance(f, dict)]
            for kind in ("spool", "filament")}


def _error_text(exc: Exception) -> str:
    """Spoolman's refusal with the reason it gives, when it gives one."""
    detail = ""
    if isinstance(exc, urllib.error.HTTPError):
        try:
            detail = json.loads(exc.read().decode("utf-8")).get("message") or ""
        except Exception:
            detail = ""
    error = _rfid._spoolman_error(exc)
    return _i18n.tr("{text}: {detail}", text=error, detail=detail) if isinstance(detail, str) and detail else error


def editor_data(sid: int | None) -> dict:
    """What the editor needs: Spoolman's extra-field definitions, its filaments and vendors, and the
    spool being edited as Spoolman has it now."""
    filaments = [f for f in _spoolman_sync.spoolman_call("GET", "filament") or [] if isinstance(f, dict)]
    vendors = sorted({str(v.get("name")) for v in _spoolman_sync.spoolman_call("GET", "vendor") or [] if isinstance(v, dict) and v.get("name")},
                     key=str.casefold)
    spool = _spoolman_sync.spoolman_call("GET", f"spool/{sid}") if sid else None
    printers = [{"target": p["target"], "label": p["label"]} for p in _filament_profiles._ui_snap.get("printers") or []]
    # Use with: shown while presets are made per spool, or once the spool has a value.
    chosen = _filament_profiles.use_with(spool, printers) if isinstance(spool, dict) else None
    # OrcaSlicer preset: your own filament presets, as the last snapshot read them on the UI thread.
    link = {"presets": list(_filament_profiles._ui_snap.get("user_filaments") or []),
            "spool": _filament_profiles._link_text(spool), "filament": _filament_profiles._link_text((spool or {}).get("filament") if isinstance(spool, dict) else None)}
    return {"fields": _editor_fields(), "filaments": filaments, "vendors": vendors, "spool": spool,
            "use_with": {"on": _filament_profiles.presets_settings()["per_spool"], "printers": printers, "value": chosen},
            "preset_link": link,
            # Price unit: the currency set in Settings, else Spoolman's own; empty until it is known.
            "cur_code": _stats.resolved_currency(),
            # Add Spool > Find a community preset runs at once when the user already agreed to contact the Open Filament Database.
            "ofd_consent": _filament_profiles.presets_settings()["ofd"],
            # Preset: the parent Spooler's presets of this filament copy, per printer, and the other candidates.
            "preset_match": _filament_profiles.preset_match((spool or {}).get("filament") if isinstance(spool, dict) else None,
                                                            _filament_profiles._ui_snap)}


def _merge_edit(changes: dict, was: dict, now: dict) -> tuple[dict, list, dict]:
    """The changed fields whose Spoolman value is still the one the editor read (the PATCH body,
    extra apart), the fields kept as Spoolman has them, and the changed extra keys."""
    patch, kept = {}, []
    for key, value in changes.items():
        if key == "extra":
            continue
        old = was.get(key)
        if value == old:
            continue  # sent along, not changed by the user (a starting weight's grams left)
        has = (now.get("vendor") or {}).get("name") if key == "vendor" else now.get(key)
        if has != old and has != value:
            kept.append(key)
        elif has != value:
            patch[key] = value
    now_extra, was_extra = now.get("extra", {}), was.get("extra") or {}
    if changes.get("extra") and not isinstance(now_extra, dict):
        raise RuntimeError(_i18n.tr(EDITOR_INVALID, field="extra"))
    extra = {}
    for key, value in (changes.get("extra") or {}).items():
        if now_extra.get(key) != was_extra.get(key) and now_extra.get(key) != value:
            kept.append(key)
        elif now_extra.get(key) != value:
            extra[key] = value
    return patch, kept, extra


def _extra_patch(extra: dict, now: dict, version: tuple | None, *, filament: bool) -> dict:
    """Spoolman merges spool fields from 0.22, filament fields and null removals from 0.26.
    On versions that replace the entire map, send the latest values with the changes on top."""
    if version is None:
        raise RuntimeError(_i18n.tr(EDITOR_NO_VERSION))
    if version >= _spoolman_sync.SPOOLMAN_EXTRA_MERGE:
        return extra
    if version >= _spoolman_sync.SPOOLMAN_EXTRA_PARTIAL:
        cleared = sorted(k for k, v in extra.items() if v is None)
        if cleared:
            raise RuntimeError(_i18n.tr(EDITOR_NO_CLEAR, fields=", ".join(cleared)))
        if not filament:
            return extra
    now_extra = now.get("extra")
    if not isinstance(now_extra, dict) or not all(isinstance(k, str) and isinstance(v, str) for k, v in now_extra.items()):
        raise RuntimeError(_i18n.tr(EDITOR_NO_EXTRA))
    return {k: v for k, v in {**now_extra, **extra}.items() if v is not None}


def _use_with_text(chosen: object) -> str | None:
    """The Use with field as Spoolman keeps it (JSON text of a JSON list of printer presets; an empty
    text for the default, so Spoolman 0.22 to 0.25, which can't empty a field, take it too), or None
    when the page sent something else."""
    if chosen is None or chosen == []:
        return json.dumps("")
    if not isinstance(chosen, list) or len(chosen) > _filament_profiles.USE_WITH_MAX or \
            not all(isinstance(x, str) and x.strip() and len(x) <= 2 * _filament_profiles.PARENT_MAX for x in chosen):
        return None
    return json.dumps(json.dumps(list(dict.fromkeys(" ".join(x.split()) for x in chosen))))


def editor_save(sid: int, data: dict) -> dict:
    """Edit Spool: the spool's changed fields, and its filament's (shared by its other spools)."""
    no = lambda text: {"ok": False, "text": text}  # noqa: E731
    spool_data = data.get("spool") or {}
    spool_data = dict(spool_data) if isinstance(spool_data, dict) else spool_data
    chosen = spool_data.pop("use_with", _spoolman_sync._MISSING) if isinstance(spool_data, dict) else _spoolman_sync._MISSING
    fil_data = data.get("filament") or {}
    fil_data = dict(fil_data) if isinstance(fil_data, dict) else fil_data
    # The OrcaSlicer preset linked to the spool, and to its filament: None or "" unlinks.
    links = {kind: part.pop("preset_link", _spoolman_sync._MISSING) if isinstance(part, dict) else _spoolman_sync._MISSING
             for kind, part in (("spool", spool_data), ("filament", fil_data))}
    fields = _editor_fields()
    wanted = ([("spool", _filament_profiles.USE_WITH_FIELD, _filament_profiles.USE_WITH_DEF)] if chosen is not _spoolman_sync._MISSING else []) + \
        [(kind, _filament_profiles.PRESET_LINK_FIELD, _filament_profiles.PRESET_LINK_DEF) for kind, link in links.items() if link is not _spoolman_sync._MISSING]
    missing = [w for w in wanted if w[1] not in {f.get("key") for f in fields[w[0]]}]
    for kind, key, body in missing:
        try:  # Spoolman takes only extra keys it has a field for
            _spoolman_sync.spoolman_call("POST", f"field/{kind}/{key}", body)
            _core.log.info("Added the %s field to Spoolman", key)
        except _spoolman_sync.NotSent:
            raise
        except Exception as exc:
            return no(_i18n.tr(_filament_profiles.USE_WITH_NO_FIELD if key == _filament_profiles.USE_WITH_FIELD else _filament_profiles.PRESET_LINK_NO_FIELD, error=_error_text(exc)))
    if missing:
        fields = _editor_fields()
    spool_changes = _clean_form(SPOOL_FORM, spool_data, fields["spool"])
    fil_changes = _clean_form(FILAMENT_FORM, fil_data, fields["filament"])
    for found in (spool_changes, fil_changes):
        if isinstance(found, str):
            return no(found)
    was = data.get("was") if isinstance(data.get("was"), dict) else {}
    was_spool = was.get("spool") if isinstance(was.get("spool"), dict) else {}
    if chosen is not _spoolman_sync._MISSING:
        text = _use_with_text(chosen)
        if text is None:
            return no(_i18n.tr(EDITOR_INVALID, field=_filament_profiles.USE_WITH_FIELD))
        spool_changes["extra"] = {**(spool_changes.get("extra") or {}), _filament_profiles.USE_WITH_FIELD: text}
        old = was_spool.get(_filament_profiles.USE_WITH_FIELD)
        was_spool = {**was_spool, "extra": {**(was_spool.get("extra") or {}), _filament_profiles.USE_WITH_FIELD: old if isinstance(old, str) else None}}
    was_fil = was.get("filament") if isinstance(was.get("filament"), dict) else {}
    for kind, link in links.items():
        if link is _spoolman_sync._MISSING:
            continue
        text = _filament_profiles._link_value(link)
        if text is None:
            return no(_i18n.tr(EDITOR_INVALID, field=_filament_profiles.PRESET_LINK_FIELD))
        part = spool_changes if kind == "spool" else fil_changes
        part["extra"] = {**(part.get("extra") or {}), _filament_profiles.PRESET_LINK_FIELD: text}
        had = was_spool if kind == "spool" else was_fil
        old = had.get("preset_link")  # the page sends the link as Spoolman stored it, under this key
        had = {**had, "extra": {**(had.get("extra") or {}), _filament_profiles.PRESET_LINK_FIELD: old if isinstance(old, str) else None}}
        was_spool, was_fil = (had, was_fil) if kind == "spool" else (was_spool, had)
    now = _spoolman_sync.spoolman_call("GET", f"spool/{sid}")
    if not isinstance(now, dict) or _pos_int(now.get("id")) != sid:
        return no(_i18n.tr(EDITOR_INVALID, field="id"))
    filament = now.get("filament") if isinstance(now.get("filament"), dict) else {}
    fid = _pos_int(filament.get("id"))
    s_patch, kept, s_extra = _merge_edit(spool_changes, was_spool, now)
    if fil_changes and (fid is None or fid != was_fil.get("id")):
        # The spool has another filament in Spoolman now: these changes were made to the old one.
        f_patch, f_extra = {}, {}
        kept += [key for key in fil_changes if key != "extra"] + list(fil_changes.get("extra") or {})
    else:
        f_patch, f_kept, f_extra = _merge_edit(fil_changes, was_fil, filament)
        kept += f_kept
    keep_left = 0.0
    if "initial_weight" in s_patch and "remaining_weight" not in s_patch and now.get("remaining_weight") is not None:
        # Spoolman keeps the used grams and works out what is left, so a new starting weight alone would move the
        # grams left. The difference is booked as use in one step on Spoolman's side after the patch, so use booked
        # by a print meanwhile is never undone (an absolute remaining_weight would write over it). Taking grams
        # back needs SPOOLMAN_ATOMIC_USE; an older Spoolman gets the grams left as read.
        base = _filament_profiles._num(now.get("initial_weight") if now.get("initial_weight") is not None else filament.get("weight"))
        keep_left = round(s_patch["initial_weight"] - base, 1) if base is not None else 0.0
        # fresh: the shape of this write depends on the version, and Spoolman may have been downgraded meanwhile.
        if base is None or (keep_left < 0 and not _spoolman_sync.spoolman_at_least(_spoolman_sync.SPOOLMAN_ATOMIC_USE, fresh=True)):
            s_patch["remaining_weight"], keep_left = now["remaining_weight"], 0.0
    if s_extra or f_extra:
        version = _spoolman_sync.spoolman_version(fresh=True)
        if s_extra:
            s_patch["extra"] = _extra_patch(s_extra, now, version, filament=False)
        if f_extra:
            f_patch["extra"] = _extra_patch(f_extra, filament, version, filament=True)
    if f_patch:
        _spoolman_sync.spoolman_call("PATCH", f"filament/{fid}", _for_spoolman(f_patch, filament))
    if s_patch:
        try:
            _spoolman_sync.spoolman_call("PATCH", f"spool/{sid}", s_patch)
        except Exception as exc:
            if not f_patch:
                raise
            _core.log.warning("Saving spool #%s after its filament failed: %s", sid, exc)
            return no(_i18n.tr("Saved the filament of spool {spool}, but Spoolman refused the spool: {error}", spool=_rfid.spool_word(sid), error=_error_text(exc)))
        if "location" in s_patch:   # a location may link or unlink a printer slot, as Move does
            _core.place_spools({sid: s_patch["location"]})
            _peers.links_changed()
            _elegoo.redraw_all()
        if keep_left:
            try:
                _rfid.spoolman_use(sid, keep_left)
            except Exception as exc:
                _core.log.warning("Keeping the grams left of spool #%s after a new starting weight failed: %s", sid, exc)
                return no(_i18n.tr("{text} ({detail})", text=_i18n.tr(KEEP_LEFT_FAILED, spool=_rfid.spool_word(sid)),
                                   detail=_error_text(exc)))
            dates = {key: now.get(key) for key in ("first_used", "last_used")}
            try:   # the use above is no print: the spool's use dates stay as they were
                _spoolman_sync.spoolman_call("PATCH", f"spool/{sid}", dates)
            except Exception as exc:   # dates only: the grams are right
                _core.log.warning("Could not put back the use dates of spool #%s: %s", sid, exc)
    names = {f.get("key"): f.get("name") or f.get("key") for f in fields["spool"] + fields["filament"]}
    notes = []
    if f_patch:
        notes.append(_i18n.tr("Saved spool {spool} and its filament.", spool=_rfid.spool_word(sid)))
    elif s_patch:
        notes.append(_i18n.tr("Saved spool {spool}.", spool=_rfid.spool_word(sid)))
    elif not kept:
        notes.append(_i18n.tr("Spool {spool} had no changes to save.", spool=_rfid.spool_word(sid)))
    if kept:
        notes.append(_i18n.tr("Kept Spoolman's newer value for {fields}: it changed there while you were editing.",
                        fields=", ".join(str(names.get(key, key)) for key in kept)))
    return {"ok": True, "text": _i18n._sentences(notes)}


def _rfid_tag_extra(value: object, spool_fields: list) -> dict | str:
    """{"tag": <JSON text>} for a new spool's RFID tag, or why it can't be stored. Spoolman takes
    only extra fields it knows, so a missing text field "tag" is added first; a spool that already
    carries the tag stops it, as two would leave the tray matching neither."""
    tags = _netprinters._tag_ids(value) if isinstance(value, str) else set()
    if len(tags) != 1:
        return _i18n.tr(EDITOR_INVALID, field=_rfid.TAG_FIELD)
    tag = min(tags)
    # Archived spools too: one still carrying the tag would make two, and the tray would match neither.
    holder = next((s for s in _spoolman_sync.spoolman_call("GET", "spool?allow_archived=true") or [] if isinstance(s, dict) and tag in _netprinters.spool_tags(s)), None)
    if holder is not None and holder.get("archived"):
        return _i18n.tr("Archived spool {spool} carries this RFID tag; unarchive it instead. Nothing was written.", spool=_rfid.spool_word(holder.get("id"), holder))
    if holder is not None:
        return _i18n.tr("Spool {spool} already carries this RFID tag; nothing was written.", spool=_rfid.spool_word(holder.get("id"), holder))
    field = next((f for f in spool_fields if f.get("key") == _rfid.TAG_FIELD), None)
    if field is None:
        _spoolman_sync.spoolman_call("POST", f"field/spool/{_rfid.TAG_FIELD}", {"name": "RFID tag", "field_type": "text", "order": 101})
        _core.log.info("Added the %s field to Spoolman", _rfid.TAG_FIELD)
    elif field.get("field_type") != "text":
        return _i18n.tr("Spoolman's spool field \"tag\" isn't a text field, so the RFID tag can't be stored; nothing was written.")
    return {_rfid.TAG_FIELD: json.dumps(tag)}


def editor_create(data: dict) -> dict:
    """Add Spool: a spool of an existing filament (stock), or of a new filament made first."""
    no = lambda text: {"ok": False, "text": text}  # noqa: E731
    fields = _editor_fields()
    spool = _clean_form(SPOOL_FORM, data.get("spool") or {}, fields["spool"])
    if isinstance(spool, str):
        return no(spool)
    first, left = spool.get("initial_weight"), spool.get("remaining_weight")
    if first is not None and left is not None and left > first:
        return no(_i18n.tr(EDITOR_INVALID, field="remaining_weight"))
    if data.get("tag") is not None:  # a new RFID spool from the Printer tab
        tag = _rfid_tag_extra(data["tag"], fields["spool"])
        if isinstance(tag, str):
            return no(tag)
        spool["extra"] = {**(spool.get("extra") or {}), **tag}
    fid, made = _pos_int(data.get("filament_id")), None
    if fid is None:
        new = _clean_form(FILAMENT_FORM, data.get("filament"), fields["filament"])
        if isinstance(new, str):
            return no(new)
        for key in ("density", "diameter"):  # Spoolman needs both for a filament
            if new.get(key) is None:
                return no(_i18n.tr(EDITOR_INVALID, field=key))
        fid = made = _spoolman_sync.spoolman_call("POST", "filament", _create_body(_for_spoolman(new)))["id"]
    try:
        added = _spoolman_sync.spoolman_call("POST", "spool", {"filament_id": fid, **_create_body(spool)})
    except Exception as exc:
        if made is None:
            raise
        _core.log.warning("Adding a spool of new filament #%s failed: %s", made, exc)
        # The filament exists now: the page offers it as the existing filament, so a retry adds no second one.
        if _rfid.maybe_applied(exc):   # the spool may exist too
            return {**no(_i18n.tr(CREATE_MAYBE, filament=_rfid.spool_word(made, {"filament": new}), error=_error_text(exc))),
                    "filament": made}
        return {**no(_i18n.tr("Created filament {filament}, but Spoolman refused the spool: {error}",
                        filament=_rfid.spool_word(made, {"filament": new}), error=_error_text(exc))), "filament": made}
    sid = (added or {}).get("id", "?") if isinstance(added, dict) else "?"
    word = _new_spool_word(sid, added, fid, new if made is not None else None)
    text = (_i18n.tr("Added spool {spool} with the new filament.", spool=word) if made is not None
            else _i18n.tr("Added spool {spool}.", spool=word))
    if isinstance(data.get("ofd"), str):   # Find a community preset: the preset picked there, for the filament on every printer it fits
        text += " " + _ofd_after_create(fid, data["ofd"])
    return {"ok": True, "text": text, "spool": sid}


OFD_NOT_SAVED = ("Spooler couldn't save the Open Filament Database preset choice, so it picks the preset itself. "
                 "Edit the spool and pick it again with Change under Based on.")


def _ofd_after_create(fid: int, ofd: str) -> str:
    """Remember the OFD preset picked in Add Spool for the spool's filament; what to add to the result text."""
    try:
        filament = _spoolman_sync.spoolman_call("GET", f"filament/{fid}")
        done = _filament_profiles.remember_ofd(filament, ofd) if isinstance(filament, dict) else []
    except Exception as exc:   # the spool is added; only the preset choice is lost (filmatch's OSError: not saved)
        _core.log.warning("Remembering OFD preset %s for filament #%s failed: %s", ofd, fid, exc)
        return _i18n.tr(OFD_NOT_SAVED)
    if done:
        return _i18n.tr("Its presets use the Open Filament Database preset on {printers}.", printers=", ".join(done))
    return _i18n.tr("The Open Filament Database preset fits none of your printers, so Spooler picks the preset itself.")


STALE_LIST = "The spool source changed since this list was read; nothing was written. Refresh and try again."


def stale_list(data: dict) -> bool:
    """Whether a page message carries the origin of a list read from a source the settings left.
    No origin (null) means the page has no list yet, so nothing in it was picked from an old one.
    Inside a pinned_origin block it is checked against that pin, the server the block's writes go to: a check
    made before the pin could pass for one server and the writes go to the next."""
    origin = data.get("origin")
    pinned = getattr(_spoolman_sync._op, "origin", None) or _spoolman_sync.current_origin()
    return isinstance(origin, int) and not isinstance(origin, bool) and origin != pinned[1]


KEEP_LEFT_FAILED = "Saved spool {spool}, but Spoolman may not have kept its grams left. Check them in Spoolman."
MAYBE_APPLIED = "Spoolman may have applied this anyway. Check the spool in Spoolman before you try again."
CREATE_MAYBE = ("Created filament {filament}, but Spoolman may have added the spool anyway. Check Spoolman before you "
                "try again. ({error})")
ADD_MAYBE = ("Added {added} of {count} spools of {name}, but Spoolman may have added the next one anyway. Check "
             "Spoolman before you try again. ({error})")


def spool_action(data: object) -> dict:
    """Run one card action; {"ok": bool, "text": str} (plus "locations" for that action). Never raises."""
    data = data if isinstance(data, dict) else {}
    action = data.get("action")
    if action == "show_archived":
        on = data.get("on") is True   # read under the settings lock: another display change isn't undone
        if not _core.update_settings(lambda now: {"display": _core.parse_display({**_core.parse_display(now.get("display")), "archived": on})}):
            return {"ok": False, "text": _i18n.tr("Could not write settings to {file}. Check that this folder is writable.", file=_core.SETTINGS_FILE)}
        return {"ok": True, "text": ""}
    if action not in ("locations", "editor", "create", "save", "match_parent", "ofd_suggest") and action not in SPOOL_ACTIONS:
        return {"ok": False, "text": _i18n.tr("Unknown spool action.")}
    if _sources.source() != "spoolman":
        return {"ok": False, "text": _i18n.tr("Spool actions need Spoolman as the source.")}
    sid = _pos_int(data.get("id"))
    if sid is None and action not in ("locations", "editor", "create", "match_parent", "ofd_suggest"):
        return {"ok": False, "text": _i18n.tr("No spool chosen.")}
    try:
        with _spoolman_sync.pinned_origin():
            if action != "ofd_suggest" and stale_list(data):
                return {"ok": False, "text": _i18n.tr(STALE_LIST)}
            if action == "locations":
                found = _spoolman_sync.spoolman_call("GET", "location")
                return {"ok": True, "text": "",
                        "locations": [x for x in found if isinstance(x, str)] if isinstance(found, list) else []}
            if action == "editor":
                return {"ok": True, "text": "", "editor": editor_data(sid)}
            if action == "create":
                return editor_create(data)
            if action == "save":
                return editor_save(sid, data)
            if action == "ofd_suggest":   # Add Spool > Find a community preset
                key = data.get("key") if isinstance(data.get("key"), str) else ""   # the page's lookup, sent back
                return {**_filament_profiles.ofd_suggest(data.get("vendor"), data.get("material"), data.get("name"), retry=data.get("retry") is True), "key": key}
            if action == "match_parent":
                fid = _pos_int(data.get("filament"))
                filament = _spoolman_sync.spoolman_call("GET", f"filament/{fid}") if fid else None
                ofd = data.get("ofd") if isinstance(data.get("ofd"), str) else None
                return _filament_profiles.pick_parent(filament, data.get("target"), data.get("name"), ofd)
            return _spool_write(action, sid, data)
    except Exception as exc:
        _core.log.warning("Spool action %s on #%s failed: %s", action, sid, exc)
        if action in ("use", "add", "create", "save") and _rfid.maybe_applied(exc):
            # Not idempotent: a retry of a use Spoolman did apply deducts the grams twice, of an add makes another spool;
            # a save with a new starting weight that did apply would skip its keep-grams-left step on a retry (SPL-069).
            return {"ok": False, "text": _i18n.tr("{text} ({detail})", text=_i18n.tr(MAYBE_APPLIED), detail=_error_text(exc))}
        return {"ok": False, "text": _error_text(exc)}


def start_spool_action(data: object, post) -> None:
    """Run a card action off the UI thread and post {"type": "action_result", ...}. The page asks
    for a refresh when it gets it, so the list is re-read on the UI thread."""
    action = data.get("action") if isinstance(data, dict) else None
    if action == "ofd_suggest" and data.get("consent") is True and not _filament_profiles.presets_settings()["ofd"]:
        # The user's click on Find a community preset is the consent: kept, and OFD's address asked for, here on the UI
        # thread. Not orca.request_permissions: outside register_capabilities it raises (GitHub #168).
        # Kept only when OrcaSlicer granted the address: kept without it, the next load would declare OFD, and
        # declining that aborts the whole plugin load.
        if _core.ask_origin(_filament_profiles.OFD_ORIGIN):
            _filament_profiles.set_ofd_consent(True)

    def work():
        result = spool_action(data)
        if action not in ("locations", "editor", "ofd_suggest"):
            _core._spool_cache["time"] = float("-inf")
            _rfid._archived_tags["time"] = float("-inf")  # an archive or unarchive changes them
        # A dialog can submit more than once. Its ref identifies the editor, request the individual write.
        ids = {k: data[k] for k in ("ref", "request") if isinstance(data, dict) and type(data.get(k)) is int}
        if action == "locations" and type(data.get("origin")) is int:
            ids["origin"] = data["origin"]
        post({"type": "action_result", "action": action, **result, **ids})
    _filament_profiles.spawn(work)


ORIGIN_TEXT = ("This print was recorded for another spool source, or before Spooler noted which Spoolman "
               "it belongs to, so Spooler won't book it here. If it is still owed, book it in Spoolman by hand.")


def _book_state(entry: dict) -> str:
    """The print's state after booking, undoing or resolving a row: unknown while a row's result is unknown; pending
    while a row is still to book (it stays in Recent bookings with its Book button); else booked while any row is
    booked, undone when none is."""
    rows = entry["rows"]
    if any(row["state"] in ("unknown", "sending") for row in rows):
        return "unknown"
    if any(row["state"] not in ("booked", "undone") for row in rows):   # "open"
        return "pending"
    return "booked" if any(row["state"] == "booked" for row in rows) else "undone"


def _slot_unknown(entry: dict, row: dict) -> bool:
    """A job file can repeat a slot. The user's answer identifies only the print and slot."""
    return any(r["state"] == "unknown" and r.get("slot") == row.get("slot") for r in entry["rows"])


def _send_row(data: dict, row: dict, op: str, request) -> bool:
    """One row's write with its intent saved first: "sending" is on disk before the request, and
    the outcome after it. A request that may have been applied leaves the row unknown, never
    retried by itself. Returns whether it was applied. Raises OSError when state can't be saved."""
    before = {key: row.get(key) for key in ("state", "error", "op")}
    row.update(state="sending", op=op, error="")
    try:
        _netprinters.usage_save(data)
    except OSError:
        row.update(before)
        raise
    try:
        request()
    except Exception as exc:
        if _rfid.maybe_applied(exc):
            row.update(state="unknown", error=_i18n.tr("{text} ({detail})", text=_i18n.tr(_netprinters.UNKNOWN_TEXT), detail=_rfid._spoolman_error(exc)))
        else:
            row.update(state=before["state"], error=_rfid._spoolman_error(exc))
        _core.log.warning("Usage %s for spool %s failed: %s", op, row.get("spool"), exc)
        _netprinters.usage_save(data)
        return False
    return True


def usage_book(entry_id: str, chosen: list | None) -> str:
    """Book the open rows to their spools; chosen holds manual picks. Returns a notice for the
    page, "" when there is none. Raises OSError when the booking state can't be saved."""
    wanted = {}
    missing = []
    for item in chosen if isinstance(chosen, list) else []:
        if isinstance(item, dict):
            wanted[_live_updates._int(item.get("slot"))] = item
    with _spoolman_sync.pinned_origin() as origin:
        url = origin[0]
        spools = (_plate_check.plate_spools(url) if url and url != _sources.BAMBU_KEY else None) or []
        by_id = {sp.get("id"): sp for sp in spools}
        with _netprinters._usage_lock:
            data = _netprinters.usage_load(strict=True)
            entry = next((e for e in data["prints"] if e.get("id") == entry_id), None)
            if entry is None or entry.get("state") == "unknown":
                return ""
            if not url or _spoolman_sync.origin_tag(entry.get("origin")) != _spoolman_sync.origin_tag(url):
                return _i18n.tr(ORIGIN_TEXT)
            for row in entry["rows"]:
                if row["state"] in ("booked", "undone", "unknown", "sending") or _slot_unknown(entry, row):
                    continue   # only open rows: an undone one was taken back on purpose and is never booked again
                pick = wanted.get(row["slot"], {})
                spool = _live_updates._int(pick.get("spool")) if pick.get("spool") not in (None, "") else row["spool"]
                if spool is None and isinstance(row.get("tray"), dict) and by_id:
                    # Ended while Spoolman was away: the tray's tag or spool id matched now, as at the print's end.
                    found = _netprinters.match_spool(row["tray"], spools)
                    spool = found["id"] if found else None
                if isinstance(pick.get("grams"), bool):
                    continue   # true is no weight
                try:
                    grams = float(pick["grams"] if "grams" in pick else row["grams"])   # None: not entered yet (SPL-009)
                except (TypeError, ValueError, OverflowError):
                    continue  # An unreadable weight books nothing; 0 would mark the row booked.
                if not (math.isfinite(grams) and 0 <= grams <= 5000):
                    continue
                grams = round(grams, 1)   # as Spoolman is sent it: 0.04 g is 0, so nothing is sent
                if grams == 0:
                    # Set to 0 g on the page: nothing was used from this slot, so nothing is sent.
                    row.update(grams=0.0, state="booked", error="")
                    _netprinters.usage_save(data)
                    continue
                if not isinstance(spool, int) or isinstance(spool, bool) or spool <= 0:
                    missing.append(_i18n.tr("Choose a spool for slot {slot} to book its weight.", slot=row["slot"]))
                    continue
                if _moonraker._duplicate_spool_id(spool, spools):   # two active spools share this id: by_id keeps the last
                    missing.append(_i18n.tr("Spooler could not finish that. Check the spool in Spoolman."))
                    continue
                picked = {key: row.get(key) for key in ("spool", "label")}
                # Named before the request: a row left unknown says which spool to check in Spoolman.
                label = (_rfid._spool_label(by_id[spool]) if spool in by_id else
                         row.get("label") if spool == row["spool"] and row.get("label") else _rfid.spool_word(spool))
                row.update(spool=spool, grams=round(grams, 1), label=label)
                # Save only the display and cost fields needed to restore history after an interrupted write.
                row.pop("booking_detail", None)
                if by_id.get(spool):
                    row["booking_detail"] = _stats._history_detail(row, by_id[spool])
                if not _send_row(data, row, "book", lambda: _rfid.spoolman_use(spool, grams)):
                    if row["state"] == "open":   # certainly not applied: the slot's own spool or the picker again
                        row.update(picked)
                        row.pop("booking_detail", None)
                        _netprinters.usage_save(data)
                    continue
                row.update(state="booked", error="")
                _core.log.info("Booked %.1f g to Spoolman spool %s", grams, spool)
                entry.update(state=_book_state(entry), history_pending=True)
                _netprinters.usage_save(data)
            entry["state"] = _book_state(entry)
            # The whole entry is written again: a row confirmed earlier with a repeated id must not take a copy's name.
            return " ".join(filter(None, [*missing, _finish_history(data, entry, _peers._history_spools(spools)[0])]))


def _note_use(sid: int, grams: float, by_id: dict | None = None) -> str:
    """Grams used typed on a spool count in Stats and the spool's history like a booked print with no file name.
    by_id is the spool as the click started with it ({} when it was not in the catalogue); without it the cached list
    is read, and a spool that list repeats is not priced or named. Returns a notice when the history file can't be
    written ("" otherwise); Spoolman already has the use."""
    origin = getattr(_spoolman_sync._op, "origin", None)
    url = origin[0] if origin else _sources.clean_url(_core.get_settings().get("spoolman_url"))
    if by_id is None:
        cached = _core._spool_cache["spools"] or []
        spool = None if _moonraker._duplicate_spool_id(sid, cached) else _moonraker._spool_by_id(sid, cached)
        by_id = {sid: spool} if spool else {}
    entry = {"id": "use-" + uuid.uuid4().hex, "time": time.time(), "name": "", "printer": "", "result": "",
             "rows": [{"spool": sid, "grams": round(grams, 1), "state": "booked"}], **({"origin": _spoolman_sync.origin_tag(url)} if url else {})}
    try:
        with _netprinters._usage_lock:
            return _hist_after(entry, by_id)
    except _core.LockBusy:
        return _i18n.tr("Spoolman has the change, but Spooler could not update its history file.")


def _hist_after(entry: dict, by_id: dict) -> str:
    try:
        _stats.hist_note(entry, by_id)
    except OSError:
        _core.log.exception("Could not write %s", _stats.HISTORY_FILE)
        return _i18n.tr("Spoolman has the change, but Spooler could not update its history file.")
    return ""


def usage_undo(entry_id: str, spool: int | None = None, grams: object = None) -> str:
    """Add a booked print's grams back to its spools, or to that one spool only (undone from the spool's details).
    Returns a notice, "" when there is none."""
    with _spoolman_sync.pinned_origin() as origin:
        with _netprinters._usage_lock.thread:   # a first look; the undo itself re-reads under the full lock
            entry = next((e for e in _netprinters.usage_load()["prints"] if e.get("id") == entry_id), None)
        if not _undoable(entry):
            return ""
        if _spoolman_sync.origin_tag(entry.get("origin")) != _spoolman_sync.origin_tag(origin[0]):
            return _i18n.tr(ORIGIN_TEXT)
        if not _spoolman_sync.spoolman_at_least(_spoolman_sync.SPOOLMAN_ATOMIC_USE):
            return _i18n.tr("Undo needs Spoolman 0.18 or newer, which adds grams back in one step without losing use "
                      "booked meanwhile. Spooler couldn't confirm this Spoolman's version, so nothing changed; "
                      "adjust the spools in Spoolman by hand.")
        with _netprinters._usage_lock:
            data = _netprinters.usage_load(strict=True)
            entry = next((e for e in data["prints"] if e.get("id") == entry_id), None)
            if not _undoable(entry):
                return ""
            if _spoolman_sync.origin_tag(entry.get("origin")) != _spoolman_sync.origin_tag(origin[0]):
                return _i18n.tr(ORIGIN_TEXT)
            rows = [r for r in entry["rows"] if r["state"] == "booked" and (spool is None or r.get("spool") == spool)]
            # Another window may have booked more slots since the confirmation was shown.
            if grams is not None and (type(grams) not in (int, float) or
                                      round(sum(r.get("grams") or 0 for r in rows), 1) != grams):
                return _i18n.tr("The booked weight changed. Refresh and check the total before undoing.")
            for row in rows:
                if _slot_unknown(entry, row):
                    continue
                if not row.get("grams"):   # 0 g: nothing was booked, nothing to add back
                    row.update(state="undone", error="")
                    continue
                if not _send_row(data, row, "undo", lambda: _rfid.spoolman_unuse(row["spool"], row["grams"])):
                    continue
                row.update(state="undone", error="")
                _core.log.info("Added %.1f g back to Spoolman spool %s", row["grams"], row["spool"])
                # History is written once for the whole print. A stop before the next intent must
                # leave the remaining weight and the need to update history together on disk.
                entry.update(state=_book_state(entry), history_pending=True)
                _netprinters.usage_save(data)
            entry["state"] = _book_state(entry)
            return _finish_history(data, entry, {})


def _finish_history(data: dict, entry: dict, by_id: dict) -> str:
    """Clear the local recovery flag only after history has caught up with the ledger."""
    notice = _hist_after(entry, by_id)
    if notice:
        entry["history_pending"] = True
    else:
        entry.pop("history_pending", None)
    _netprinters.usage_save(data)
    return notice


def _undoable(entry: dict | None) -> bool:
    """A print with something booked: all of it, or part (a partial booking stays "pending")."""
    return entry is not None and entry.get("state") in ("booked", "pending") and \
        any(r.get("state") == "booked" for r in entry.get("rows") or [])


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import elegoo as _elegoo  # noqa: E402
from . import flashforge as _flashforge  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import netprinters as _netprinters  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import printers as _printers  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
from . import stats as _stats  # noqa: E402
