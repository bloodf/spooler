# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Flashforge printers on the local network: Creator 5 Pro, AD5X, Adventurer 5M and 5M Pro.

Added by hand on the Printer tab (IP address, serial number, check code), read over plain HTTP: POST /detail on port
8898 with {"serialNumber", "checkCode"}. The answer carries the print (status, file, progress, layers, time left) and,
on printers with a material station or several toolheads, what each slot holds and which one prints now. It names no
job file Spooler can read, so prints are booked from the last slice and always asked first (printers.ASK_ONLY).

The serial number and check code go to the printer only: never to the page, the log or an error text."""

import json
import math
import re
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path

from . import core as _core

FF_PORT = 8898
FF_MAX = 1024 * 1024       # bytes of a /detail answer (a few kB in practice)
FF_SLOTS = 16              # slots read from matlStationInfo at most
FF_POLL = 3.0              # seconds between polls while a print runs
FF_IDLE = 15.0             # seconds between polls otherwise
# /detail "status" as a Bambu gcode_state. "cancel" is what the Creator 5 Pro (firmware 2.0.0) reports after an abort.
# Anything else ("" or an unknown word) gives no state: it says nothing about the print, so nothing is ended for it.
FF_STATES = {"printing": "RUNNING", "paused": "PAUSE", "pausing": "PAUSE", "pause": "PAUSE",
             "completed": "FINISH", "finished": "FINISH", "complete": "FINISH",
             "cancel": "FAILED", "cancelled": "FAILED", "canceled": "FAILED", "error": "FAILED", "failed": "FAILED",
             "ready": "IDLE", "idle": "IDLE", "busy": "PREPARE", "heating": "PREPARE", "preparing": "PREPARE"}


class FlashforgeAuthError(Exception):
    """The printer refused the serial number or check code."""


def ff_base(ip: object) -> str:
    """http://host:8898 for a printer address as saved (host only), or '' when it isn't one."""
    host = _printers.clean_host(ip)
    return f"http://{host}:{FF_PORT}" if host else ""


def ff_detail(link: dict) -> dict:
    """The printer's /detail object. Raises FlashforgeAuthError when it refuses the credentials, URLError when it
    can't be reached, ValueError for an answer that isn't one."""
    base = ff_base(link.get("ip"))
    if not base:
        raise ValueError("not a usable printer address")
    body = json.dumps({"serialNumber": str(link.get("serial") or ""), "checkCode": str(link.get("code") or "")}).encode("utf-8")
    req = urllib.request.Request(base + "/detail", data=body, method="POST",
                                 headers={"Content-Type": "application/json", "Accept": "application/json"})
    try:
        # Straight to the printer (no proxy), no redirect followed: the credentials go nowhere else.
        with _core.lan_urlopen(req, timeout=_core.TIMEOUT, redirects=0) as resp:
            raw = _core.read_capped(resp, FF_MAX, time.monotonic() + _core.TIMEOUT * _core.READ_TIME_FACTOR)
    except urllib.error.HTTPError as exc:
        if exc.code in (401, 403):
            raise FlashforgeAuthError("the printer refused the serial number or check code") from None
        raise urllib.error.URLError(f"the printer answered HTTP {exc.code}") from None
    try:
        data = json.loads(raw.decode("utf-8") or "{}")
    except (ValueError, RecursionError):
        raise ValueError("the printer's answer isn't JSON") from None
    if not isinstance(data, dict):
        raise ValueError("the printer's answer isn't an object")
    code = data.get("code")
    if code not in (0, "0"):
        # The firmware answers a wrong serial number or check code with a non-zero code; its message is not kept.
        raise FlashforgeAuthError("the printer refused the serial number or check code")
    detail = data.get("detail")
    if not isinstance(detail, dict):
        raise ValueError("the printer's answer has no detail")
    return detail


def _ff_num(value: object) -> float | None:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        try:
            value = float(str(value).strip()) if isinstance(value, str) and value.strip() else None
        except ValueError:
            return None
        if value is None:
            return None
    try:
        number = float(value)
    except OverflowError:
        return None
    return number if math.isfinite(number) and number >= 0 else None


def _ff_whole(value: object) -> int:
    number = _ff_num(value)
    return int(number) if number is not None and number < 1e9 else 0


def job_name(file: str) -> str:
    """The print's name from its file: "Part_PLA @C5PRO_15m.gcode.3mf" -> "Part_PLA @C5PRO_15m"."""
    name = Path(file.replace("\\", "/")).name
    while True:
        stem, dot, ext = name.rpartition(".")
        if not dot or ext.lower() not in ("3mf", "gcode", "gx", "g"):
            return name
        name = stem


def ff_job(detail: dict) -> dict:
    """Bambu-shaped job fields from /detail."""
    raw = str(detail.get("status") or "").strip().lower()
    state = FF_STATES.get(raw, "")
    layer, layers = _ff_whole(detail.get("printLayer")), _ff_whole(detail.get("targetPrintLayer"))
    progress = _ff_num(detail.get("printProgress"))
    pct = round(min(progress, 1.0) * 100) if progress is not None else 0
    if state == "RUNNING" and layer < 1 and pct == 0:
        state = "PREPARE"   # "printing" at layer 0 with no progress: heating and levelling before the first layer
    if state == "FINISH":
        pct = 100   # a finished print reports printProgress 0.0 again (printLayer == targetPrintLayer)
    file = str(detail.get("printFileName") or "").strip()[:255]
    out = {**({"gcode_state": state} if state else {}), "mc_percent": pct, "subtask_name": job_name(file)[:120],
           "gcode_file": file}
    if layers:
        out.update(layer_num=layer, total_layer_num=layers)
    left = _ff_num(detail.get("estimatedTime"))   # seconds left while printing (printDuration + estimatedTime ~ the slice's time)
    if left is not None and state in _rfid.LIVE_STATES:
        out["mc_remaining_time"] = round(left / 60)
    return out


def _slot_tray(index: int, info: dict) -> dict:
    """One material station slot as a Bambu tray; just its id when it is empty."""
    kind = re.sub(r"[\x00-\x1f]", "", str(info.get("materialName") or "")).strip()[:32]
    colour = _sources._hex6(info.get("materialColor"))
    if info.get("hasFilament") is False or not (kind or colour):
        return {"id": str(index)}
    return {"id": str(index), "tray_type": kind, "tray_color": colour + "FF" if colour else "", "tray_sub_brands": kind}


def ff_slots(detail: dict) -> tuple[list[dict], int]:
    """(trays in slot order, the 0-based slot printing now or -1). Printers with a material station or several
    toolheads list their slots (matlStationInfo.slotInfos, currentSlot 1-based, 0 for none); a single-nozzle one
    without (Adventurer 5M) has one tray, the material its nozzle reports."""
    station = detail.get("matlStationInfo") if isinstance(detail.get("matlStationInfo"), dict) else {}
    infos = [i for i in station.get("slotInfos") or [] if isinstance(i, dict)] if isinstance(station.get("slotInfos"), list) else []
    if infos:
        by_id = {}
        for info in infos:
            sid = _ff_whole(info.get("slotId"))
            if 1 <= sid <= FF_SLOTS:
                by_id.setdefault(sid, info)
        count = min(FF_SLOTS, max([_ff_whole(station.get("slotCnt"))] + list(by_id)))
        current = _ff_whole(station.get("currentSlot"))
        return [_slot_tray(i, by_id.get(i + 1, {})) for i in range(count)], current - 1 if 1 <= current <= count else -1
    kinds = [k.strip() for k in str(detail.get("rightFilamentType") or detail.get("leftFilamentType") or "").split(";")]
    kind = re.sub(r"[\x00-\x1f]", "", kinds[0])[:32] if kinds and kinds[0] else ""
    return [{"id": "0", "tray_type": kind, "tray_sub_brands": kind} if kind else {"id": "0"}], 0


def ff_doc(detail: dict) -> tuple[dict, bool, int, str]:
    """(Bambu-shaped report, toolheads, slot count, unit label) for a /detail answer. A printer with several nozzles
    (Creator 5 Pro: one per slot) or none listed shows toolheads; a single nozzle fed by a material station (AD5X)
    shows the station as one unit of slots ("IFS")."""
    job = ff_job(detail)
    trays, now = ff_slots(detail)
    heads = (_ff_whole(detail.get("nozzleCnt")) > 1 or len(trays) == 1) and len(trays) <= 4
    units = [{"id": str(u), "tray": [dict(t, id=str(i % 4)) for i, t in enumerate(trays) if i // 4 == u]}
             for u in range((len(trays) + 3) // 4)]
    report = {**job, "ams": {"ams": units, "tray_now": str(now if now >= 0 else 255)}, "vt_tray": {"id": "254"}}
    return {"print": report}, heads, len(trays), "" if heads else "IFS"


def ff_offers(state: dict, slot: object, on: bool) -> bool:
    """Whether a live Flashforge card offers slot (0-based, "<printer> A<slot + 1>", A1 to A16): one of the slots the
    printer reported on its last poll, in a unit it reported. To link, the slot must also hold filament, as the card
    offers Assign spool only there; a slot left out or reported empty is a gap. Unlinking takes any reported slot.
    A single-nozzle printer's one slot takes a spool also while it reports no filament type ("single", #240)."""
    if not isinstance(slot, int) or isinstance(slot, bool) or not 0 <= slot < min(_ff_whole(state.get("slot_count")), FF_SLOTS):
        return False
    unit, index = (0, slot) if state.get("heads") else divmod(slot, 4)
    slots = (state.get("units") or {}).get(unit)
    return isinstance(slots, dict) and (not on or index in slots or bool(state.get("single")))


def _ff_run(pid: str, link: dict, stop: threading.Event) -> None:
    """Poll a Flashforge printer while the Printer tab is open or a print on it may be booked."""
    fails = 0
    who = f"Printer {link['name']}"
    live = _live_updates
    while live._live_active() and not stop.is_set():
        busy = False
        try:
            detail = ff_detail(link)
            if stop.is_set():
                break
            doc, heads, count, label = ff_doc(detail)
            busy = doc["print"].get("gcode_state") in _rfid.LIVE_STATES
            if fails:
                with live._live_lock:
                    state = live._live["printers"].get(pid)
                    if state is not None:
                        state["fresh"] = True   # back after a dropped link: a print may have ended meanwhile
            live.live_apply(pid, link["name"], doc, link=pid, full=True)
            with live._live_lock:
                if stop.is_set():
                    live.drop_stopped(pid, stop)
                elif pid in live._live["printers"]:
                    # Its slots take a spool by hand, as a Bambu printer's trays do ("<printer> A<n>", slot_bind).
                    live._live["printers"][pid].update(heads=heads, head_count=count if heads else 0, unit_label=label,
                                                       bind=live.BAMBU_LINK, slot_count=count, single=count == 1)
            live._live["links"][pid] = "live"
            fails = 0
            _core._report(who, None)
        except FlashforgeAuthError as exc:
            live._live["links"][pid] = "auth"
            _core._report(who, str(exc))
            return   # wait for new credentials (_local_sync starts a new link) or Refresh
        except Exception as exc:
            fails += 1
            live._live["links"][pid] = "unreachable"
            _core._report(who, "not reachable" if isinstance(exc, (urllib.error.URLError, OSError)) else str(exc))
        stop.wait((FF_POLL if busy else FF_IDLE) if not fails else live.LIVE_RETRY[min(fails - 1, len(live.LIVE_RETRY) - 1)])
    live._link_done(pid, stop)


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import live_updates as _live_updates  # noqa: E402
from . import printers as _printers  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
