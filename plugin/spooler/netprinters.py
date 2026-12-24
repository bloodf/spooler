# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Network printers: PrusaLink and OctoPrint."""

import json
import math
import re
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

from . import core as _core

# --- Network printers: PrusaLink and OctoPrint -------------------------------------------
# Added by hand on the Printer tab (address and password or API key), read over plain HTTP and fed
# into the same live state as a Bambu Live Link: progress, and the spool assigned to each toolhead.
# Neither reports which toolhead is printing, so their prints are always asked before booking.
# APIs: PrusaLink v1 (https://github.com/prusa3d/Prusa-Link-Web/blob/master/spec/openapi.yaml) and
# OctoPrint's REST API (https://docs.octoprint.org/en/master/api/job.html).

NET_POLL = 3.0      # seconds between polls while a print runs
NET_IDLE = 15.0     # seconds between polls otherwise
NET_TAIL = 512 * 1024          # bytes read from the end of a job's G-code: the footer and settings block
NET_STREAM_MAX = 512 * 1024 * 1024  # a server that ignores Range is read through at most this far
PL_STATES = {"PRINTING": "RUNNING", "PAUSED": "PAUSE", "ATTENTION": "PAUSE", "BUSY": "PREPARE",
             "FINISHED": "FINISH", "STOPPED": "FAILED", "ERROR": "FAILED", "IDLE": "IDLE", "READY": "IDLE"}


class NetAuthError(Exception):
    """The printer refused the password or API key."""


def net_base(link: dict) -> str:
    return _moonraker.moon_base(link.get("ip"))


class _SameHostRedirect(urllib.request.HTTPRedirectHandler):
    """urllib copies every header onto a redirect, X-Api-Key included: follow one only on the host it
    started on."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if not _core.same_place(newurl, req.full_url):   # same scheme, host and port: no TLS downgrade, no other port
            raise urllib.error.HTTPError(req.full_url, code, "the printer redirected to another host", headers, fp)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _net_request(link: dict, path: str, headers: dict | None = None, timeout: float = _core.TIMEOUT):
    """Open path on the printer, authenticated: PrusaLink with HTTP digest (username and password),
    or an X-Api-Key header (OctoPrint, and PrusaLink without a username). Only paths on the printer
    itself are opened: a reference the printer hands back can't point Spooler at another host."""
    base = net_base(link)
    if not base or not path.startswith("/") or path.startswith("//"):
        raise ValueError(f"not a path on the printer: {path[:80]}")
    url = base + urllib.parse.quote(path, safe="/?&=%:@!$'()*+,;~-._")
    req = urllib.request.Request(url, headers=dict(headers or {}))
    handlers = []
    if link.get("kind") == "prusalink" and link.get("user"):
        mgr = urllib.request.HTTPPasswordMgrWithDefaultRealm()
        mgr.add_password(None, base, link["user"], link.get("code") or "")
        handlers.append(urllib.request.HTTPDigestAuthHandler(mgr))
    else:
        req.add_header("X-Api-Key", link.get("code") or "")
    try:
        # ProxyHandler({}): straight to the printer on the LAN, like every other printer request (a system proxy would
        # get the API key and fail anyway).
        return urllib.request.build_opener(urllib.request.ProxyHandler({}), *handlers, _SameHostRedirect).open(req, timeout=timeout)
    except urllib.error.HTTPError as exc:
        if exc.code in (401, 403):
            raise NetAuthError(f"the printer refused the {'password' if handlers else 'API key'}") from exc
        raise


def net_json(link: dict, path: str) -> dict:
    """A JSON answer as a dict; {} for 204 No Content (PrusaLink's /job while nothing prints)."""
    with _net_request(link, path, {"Accept": "application/json"}) as resp:
        if getattr(resp, "status", 200) == 204:
            return {}
        raw = resp.read(4 * 1024 * 1024 + 1)
    if len(raw) > 4 * 1024 * 1024:
        raise ValueError("answer too large")
    data = json.loads(raw.decode("utf-8") or "{}")
    return data if isinstance(data, dict) else {}


def _pos_num(value: object) -> float | None:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    try:
        number = float(value)
    except OverflowError:   # a JSON integer can exceed the range of a float
        return None
    return number if math.isfinite(number) and number >= 0 else None


def prusalink_job(status: dict, job: dict) -> dict:
    """Bambu-shaped job fields from PrusaLink's /api/v1/status and /api/v1/job answers."""
    printer = status.get("printer") if isinstance(status.get("printer"), dict) else {}
    job = job if isinstance(job, dict) else {}
    brief = status.get("job") if isinstance(status.get("job"), dict) else {}
    file = job.get("file") if isinstance(job.get("file"), dict) else {}
    raw = str(printer.get("state") or "").upper()
    state = PL_STATES.get(raw, "IDLE")
    if state == "PREPARE" and not (job or brief):
        state = "IDLE"  # BUSY with no job: homing or a menu action, not a print starting
    name = str(file.get("display_name") or file.get("name") or "")
    folder = str(file.get("path") or "").rstrip("/")
    pct = _pos_num(job.get("progress", brief.get("progress")))
    left = _pos_num(job.get("time_remaining", brief.get("time_remaining")))
    out = {"gcode_state": state, "mc_percent": round(min(pct, 100)) if pct is not None else 0,
           "subtask_name": Path(name).stem if name else "",
           "gcode_file": f"{folder}/{file['name']}" if file.get("name") else "",
           "task_id": str(job.get("id", brief.get("id")) or "")}
    if left is not None and state in _rfid.LIVE_STATES:
        out["mc_remaining_time"] = round(left / 60)
    ref = (file.get("refs") or {}).get("download") if isinstance(file.get("refs"), dict) else None
    if isinstance(ref, str):
        out["download"] = ref
    return out


def octoprint_state(text: object, completion: float | None, has_file: bool) -> str:
    """OctoPrint's state text as a Bambu gcode_state."""
    s = str(text or "").strip().lower()
    if s.startswith("printing") or s in ("finishing", "resuming"):
        return "RUNNING"
    if s.startswith(("starting", "sending file")):
        return "PREPARE"
    if s in ("pausing", "paused"):
        return "PAUSE"
    if s.startswith(("cancelling", "error")) or "after error" in s:
        return "FAILED"
    if s.startswith("operational") and has_file and completion is not None and completion >= 100:
        return "FINISH"
    if s.startswith("operational"):
        return "IDLE"
    # Offline, Closed, Opening serial connection, Connecting...: OctoPrint lost the printer's serial link.
    # That says nothing about the print, so it is not read as the print ending (it would book as cancelled).
    return ""


def octoprint_job(answer: dict) -> dict:
    """Bambu-shaped job fields from OctoPrint's /api/job answer."""
    job = answer.get("job") if isinstance(answer.get("job"), dict) else {}
    prog = answer.get("progress") if isinstance(answer.get("progress"), dict) else {}
    file = job.get("file") if isinstance(job.get("file"), dict) else {}
    path = str(file.get("path") or file.get("name") or "")
    pct = _pos_num(prog.get("completion"))
    state = octoprint_state(answer.get("state"), pct, bool(path))
    name = str(file.get("display") or file.get("name") or "")
    out = {**({"gcode_state": state} if state else {}), "mc_percent": round(min(pct, 100)) if pct is not None else 0,
           "subtask_name": Path(name).stem if name else "", "gcode_file": path,
           # The file's upload time tells two uploads of one name apart, and stays the same for a whole print.
           "task_id": f"{path}@{file.get('date')}" if path and file.get("date") else path}
    left = _pos_num(prog.get("printTimeLeft"))
    if left is not None and state in _rfid.LIVE_STATES:
        out["mc_remaining_time"] = round(left / 60)
    if path and str(file.get("origin") or "local") == "local":
        out["download"] = "/downloads/files/local/" + urllib.parse.quote(path.lstrip("/"), safe="/")   # % ? & stay in the name
    return out


def net_trays(printer: dict, spools: list[dict], target: str) -> tuple[list[dict], dict | None]:
    """(toolhead trays, external spool tray) from the spools assigned on the Printer tab."""
    heads, ext = [], None
    for unit in printer.get("units") or []:
        for spool_id in unit["slots"]:
            spool = _moonraker._spool_by_id(spool_id, spools)
            if unit["kind"] == "ext":
                ext = _moonraker._spool_tray(_moonraker.MOON_EXT, spool, target) if spool else {"id": str(_moonraker.MOON_EXT)}
                continue
            slot = len(heads)
            heads.append(_moonraker._spool_tray(slot, spool, target) if spool else {"id": str(slot)})
    return heads, ext


def net_doc(job: dict, printer: dict, spools: list[dict], target: str = "") -> tuple[dict, bool]:
    """(Bambu-shaped report, has toolheads) for a network printer."""
    heads, ext = net_trays(printer, spools, target)
    report = {k: v for k, v in job.items() if k != "download"}
    if heads:
        report["ams"] = {"ams": [{"id": "0", "tray": heads}]}
        if len(heads) == 1:
            report["ams"]["tray_now"] = "0"  # one toolhead: it is the one printing
    elif ext is not None:
        report["ams"] = {"tray_now": "254"}
    report["vt_tray"] = ext if ext is not None else {"id": str(_moonraker.MOON_EXT)}
    return {"print": report}, bool(heads)


def net_poll(link: dict) -> dict:
    """The printer's current job fields (with 'download', the job file's path, when known)."""
    if link.get("kind") == "prusalink":
        status = net_json(link, "/api/v1/status")
        job = net_json(link, "/api/v1/job") if isinstance(status.get("job"), dict) and status["job"] else {}
        return prusalink_job(status, job)
    return octoprint_job(net_json(link, "/api/job"))


def _net_run(pid: str, link: dict, stop: threading.Event) -> None:
    """Poll a PrusaLink or OctoPrint printer while the Printer tab is open or a print may be booked."""
    fails = 0
    who = f"Printer {link['name']}"
    while _live_updates._live_active() and not stop.is_set():
        busy = False
        try:
            job = net_poll(link)
            if stop.is_set():
                break
            busy = job.get("gcode_state") in _rfid.LIVE_STATES
            printer = next((p for p in _printers.printers_cfg() if p["id"] == pid), {"units": []})
            doc, heads = net_doc(job, printer, _core.current_spools(), _peers.target_for_host(net_base(link)))
            with _live_updates._live_lock:
                state = _live_updates._live["printers"].setdefault(pid, {"name": link["name"], "units": {}, "ext": {},
                                                           "time": 0.0, "link": pid})
                if job.get("download") or job.get("gcode_file"):
                    # A finished PrusaLink print drops its job: the last one's file stays, for its end to read
                    # (net_fetch_job takes it only for that same print).
                    state["download"] = job.get("download") or ""
                    state["download_job"] = _rfid.job_ident(job)   # the print that path is the file of
                if fails:
                    state["fresh"] = True   # back after a dropped link: a print may have ended and another begun meanwhile
            _live_updates.live_apply(pid, link["name"], doc, link=pid, full=True)
            with _live_updates._live_lock:
                if stop.is_set():
                    _live_updates.drop_stopped(pid, stop)
                elif pid in _live_updates._live["printers"]:
                    _live_updates._live["printers"][pid]["heads"] = heads
                    _live_updates._live["printers"][pid]["head_count"] = len(doc["print"]["ams"]["ams"][0]["tray"]) if heads else 0
            _live_updates._live["links"][pid] = "live"
            fails = 0
            _core._report(who, None)
        except NetAuthError as exc:
            _live_updates._live["links"][pid] = "auth"
            _core._report(who, str(exc))
            return  # wrong password or key: wait for it to be changed (_local_sync starts a new link)
        except Exception as exc:
            fails += 1
            _live_updates._live["links"][pid] = "unreachable"
            reason = "not reachable" if isinstance(exc, (urllib.error.URLError, OSError)) else str(exc)
            _core._report(who, reason)
        stop.wait((NET_POLL if busy else NET_IDLE) if not fails else _live_updates.LIVE_RETRY[min(fails - 1, len(_live_updates.LIVE_RETRY) - 1)])
    _live_updates._link_done(pid, stop)


def read_http_tail(resp, size: int = NET_TAIL, cap: int = NET_STREAM_MAX) -> bytes | None:
    """The last size bytes of an answer to a Range request. A 206 is the tail already; a server that
    ignored Range sends everything (200), which is read through keeping only the end. None past cap."""
    if getattr(resp, "status", 200) == 206:
        return resp.read(size + 1)[-size:]
    buf = bytearray()
    total = 0
    while True:
        chunk = resp.read(256 * 1024)
        if not chunk:
            return bytes(buf[-size:])
        total += len(chunk)
        if total > cap:
            return None
        buf += chunk
        if len(buf) > 2 * size:
            del buf[:-size]


def parse_gcode_tail(lines, *, min_slots: int = 0) -> list[dict] | None:
    """Grams per slot from the footer. When checking a possible total against known slots, keep
    [] for a conflicting or empty reading. Only None allows the caller to use the total."""
    found: dict = {}
    keys = {"filament used [g]": "grams", "filament used [mm]": "mm", "filament_type": "material",
            "filament_colour": "colour", "filament_settings_id": "preset"}
    for raw in lines:
        line = raw.decode("utf-8", "replace") if isinstance(raw, bytes) else raw
        if not line.startswith(";") or "=" not in line:
            continue
        key, value = (part.strip() for part in line[1:].split("=", 1))
        if key in keys:
            found[keys[key]] = value
    lists = {k: _plate_check.split_list(found.get(k, "")) for k in ("material", "colour", "preset")}
    if min_slots:
        min_slots = max(min_slots, found.get("mm", "").count(",") + 1, *map(len, lists.values()))
    if "grams" not in found:
        return [] if min_slots > 1 else None
    # A replacement character can stand for a damaged digit, including at the end of the line.
    grams = _plate_check.usage_values(found["grams"])
    if len(grams) < min_slots:
        return []

    def at(name: str, i: int) -> str:
        return lists[name][i] if i < len(lists[name]) else ""
    # usage_finish rounds once, after applying the share of a cancelled print.
    items = [{"n": i + 1, "grams": g, "preset": at("preset", i), "colour": _sources._hex6(at("colour", i)),
              "material": at("material", i)} for i, g in enumerate(grams) if g is not None and g > 0]
    return items if min_slots else items or None


def _gcode_tail_items(link: dict, path: str, opener, *, min_slots: int = 0) -> list[dict] | None:
    if path.lower().endswith((".bgcode", ".bgc")):
        return None  # Prusa binary G-code: its metadata is compressed; the slice plan is used instead
    with opener(link, path, {"Range": f"bytes=-{NET_TAIL}"}) as resp:
        if getattr(resp, "status", 200) not in (200, 206):
            return [] if min_slots else None
        tail = read_http_tail(resp)
    if tail is None:   # read cap reached
        return [] if min_slots else None
    if tail.startswith(b"GCDE"):
        return None
    return parse_gcode_tail(tail.decode("utf-8", "replace").splitlines(), min_slots=min_slots)


def net_fetch_job(link: dict, job: dict, pid: str = "") -> list[dict] | None:
    """Grams per slot of a PrusaLink or OctoPrint print, from the end of its G-code file."""
    with _live_updates._live_lock:
        state = _live_updates._live["printers"].get(pid) or {}
        # Only the recorded print's own file: the printer may have another one selected by now. No path (an
        # OctoPrint SD-card job, a PrusaLink job without a download ref) leaves the slice plan to be used.
        path = (state.get("download") or "") if _rfid.same_job(state.get("download_job"), job) else ""
    return _gcode_tail_items(link, path, _net_request) if path else None


def _moon_open(link: dict, path: str, headers: dict | None = None):
    base = _moonraker.moon_base(link.get("ip"))
    req = urllib.request.Request(base + urllib.parse.quote(path, safe="/?&=%"), headers=dict(headers or {}))
    return _moonraker.moon_open(base, req)


def _moon_length(meta: dict, items: list[dict]) -> list[dict] | None:
    """Keep the full length for cancelled prints even when the grams came from the footer."""
    if not items:
        return None
    total = _pos_num(meta.get("filament_total"))
    return [dict(item, total_mm=total) for item in items] if total else items


def _moon_lists(meta: dict) -> tuple[list[str], list[str], list[str]]:
    def values(key: str) -> list[str]:
        value = meta.get(key)
        # Moonraker can return a JSON array inside a string for per-tool names and materials.
        if isinstance(value, str) and value.lstrip().startswith("["):
            try:
                value = json.loads(value)
            except (ValueError, RecursionError):
                pass  # A single preset name may also start with a bracket.
        if isinstance(value, list):
            return [v if isinstance(v, str) else "" for v in value]
        value = value if isinstance(value, str) else ""
        # The U1 can strip the outer quotes from "white";"green";"red";"blue".
        if key == "filament_name" and re.fullmatch(r'[^";]*(?:"\s*;\s*"[^";]*)+', value):
            value = f'"{value}"'
        return _plate_check.split_list(value)

    colours = values("filament_colour")
    if meta.get("filament_colors") is not None:
        primary = values("filament_colors")
        # Keep evidence of extra slots without mixing two sets of colours.
        colours = primary + [""] * (len(colours) - len(primary))
    return values("filament_type"), colours, values("filament_name")


def moon_items(meta: dict, any_total: bool = True) -> list[dict] | None:
    """Read per-slot weights. Allow an older Moonraker's total only for a possible single slot."""
    weights = meta.get("filament_weights")
    singular = meta.get("filament_weight")
    total = _pos_num(meta.get("filament_weight_total"))
    # An explicit but unreadable U1 vector must not turn into a total on tool one.
    if weights is None and "filament_weight" in meta:
        weights = singular
    elif weights is None and any_total and total:
        weights = [total]
    if not isinstance(weights, list) or not weights:
        return None
    types, colours, names = _moon_lists(meta)
    # Compare widths before dropping zeros or missing readings. A short vector may have lost a slot.
    width = len(singular) if isinstance(singular, list) else 0
    if len(weights) < max(width, len(types), len(colours), len(names)):
        return None
    items = []
    for i, g in enumerate(weights):
        g = _pos_num(g)
        if g:
            items.append({"n": i + 1, "grams": g, "preset": names[i] if i < len(names) else "",
                          "colour": _sources._hex6(colours[i]) if i < len(colours) else "",
                          "material": types[i] if i < len(types) else ""})
    # Allow half a hundredth of a gram plus float representation error at that boundary.
    if total is not None and abs(sum(i["grams"] for i in items) - total) > 0.005 + math.ulp(total):
        return None
    return _moon_length(meta, items)


def moon_fetch_job(link: dict, job: dict) -> list[dict] | None:
    """Grams per slot of a Klipper print: Moonraker's file metadata, else the end of the G-code."""
    file = str(job.get("file") or "").lstrip("/")
    if not file:
        return None
    base = _moonraker.moon_base(link.get("ip"))
    try:
        meta = _moonraker._moon_get(base, "/server/files/metadata?filename=" + urllib.parse.quote(file))
    except urllib.error.HTTPError as exc:
        if exc.code in (401, 403):
            raise
        meta = {}
    except ValueError:
        meta = {}
    meta = meta if isinstance(meta, dict) else {}
    items = moon_items(meta, any_total=False)
    if items:
        return items
    weights = meta.get("filament_weights")
    singular = meta.get("filament_weight")
    slots = max(1, len(weights) if isinstance(weights, list) else 0,
                len(singular) if isinstance(singular, list) else 0, *map(len, _moon_lists(meta)))
    path = "/server/files/gcodes/" + urllib.parse.quote(file, safe="/")
    tail = _gcode_tail_items(link, path, _moon_open, min_slots=slots)
    # A zero or unreadable distribution must not turn into a positive weight on the first reel.
    if tail is None:
        return moon_items(meta) if weights is None and slots == 1 else None
    return _moon_length(meta, tail)


def _same_host(a: str, b: str) -> bool:
    ha, hb = urllib.parse.urlsplit(_moonraker.moon_base(a)).hostname, urllib.parse.urlsplit(_moonraker.moon_base(b)).hostname
    return bool(ha) and ha == hb


SLICE_MAP_MAX = 64
_slice_picks: list = []  # sliced filaments that matched several spools, until the page's answer
_slice_lock = threading.Lock()
_slice_count = {"n": 0}


def slice_map(value: object = None) -> dict:
    """{printer preset name: printer id}: which linked printer a slice for that preset fills, chosen on the
    Printer tab. The saved one when value is None, else value cleaned."""
    value = _core.get_settings().get("slice_map") if value is None else value
    return {k[:128]: v[:48] for k, v in list(value.items())[:SLICE_MAP_MAX]
            if isinstance(k, str) and isinstance(v, str) and k and v} if isinstance(value, dict) else {}


def save_slice_map(value: object) -> None:
    with _printers._printers_lock:
        if not _core.update_settings({"slice_map": slice_map(value)}):
            _printers.bump_printers_rev()   # not saved: the page redraws from the saved map


def fill_printers(printers: list[dict]) -> list[dict]:
    """The printers a slice can fill: PrusaLink and OctoPrint printers with an address, and Klipper printers
    whose toolheads or gates are set by hand. Bambu printers and printers reporting their own spools never."""
    return [p for p in printers if (p.get("type") in _printers.NET_KINDS and p.get("ip"))
            or (p.get("auto") and p.get("kind") == "moonraker" and not p.get("managed"))]


def fill_places(printer: dict) -> list[tuple[int, int]]:
    """(unit, slot) that sliced filament n goes on, in order: the toolheads, else a Klipper printer's gates."""
    tools = [(i, 0) for i, u in enumerate(printer["units"]) if u["kind"] == "tool"]
    if tools or not printer.get("auto"):
        return tools
    return [(i, s) for i, u in enumerate(printer["units"]) if u["kind"] == "gate" for s in range(len(u["slots"]))]


def fill_target(printers: list[dict], host: str, preset: str = "") -> dict | None:
    """The printer a slice is for: the one chosen for its printer preset, else the one at its host address."""
    able = fill_printers(printers)
    chosen = slice_map().get(preset) if preset else None
    return (next((p for p in able if p["id"] == chosen), None) if chosen else None) or \
        next((p for p in able if host and _same_host(p["ip"], host)), None)


def place_spool(printers: list[dict], printer: dict, unit: int, slot: int, spool_id: str) -> None:
    """Put a spool on a slot, taking it off any other slot first: a spool sits in at most one."""
    for other in printers:
        for u in other["units"]:
            u["slots"] = [None if v == spool_id else v for v in u["slots"]]
    printer["units"][unit]["slots"][slot] = spool_id


def slice_fill(slots: list[dict], host: str, spools: list[dict] | None = None, preset: str = "") -> bool:
    """After a slice for a PrusaLink, OctoPrint or Klipper printer, put the matching spool on each slot the
    plate uses: filament n goes on that printer's n-th toolhead (on a Klipper printer without toolheads, its
    n-th gate). A single match is set (and moved off any other slot); several are left for the page to ask
    which one (_slice_picks), unless the slot already holds one of them; none leaves the slot as it is.
    Bambu printers and printers reporting their own spools are never filled. Returns whether the saved
    printers changed. Runs off the UI thread."""
    used = [s for s in slots if s.get("grams", 0) > 0]
    if not used or not (host or preset) or _sources.source() != "spoolman":
        return False
    url = _spoolman_sync.current_origin()[0]
    if spools is None:   # read before the lock: a save from the Printer tab waits on it, on the UI thread
        spools = (_plate_check.plate_spools(url) if url and url != _sources.BAMBU_KEY else None) or []
    with _printers._printers_lock:
        if _spoolman_sync.current_origin()[0] != url:
            return False   # Settings moved to another Spoolman while the list was read: its ids are other spools
        return _slice_fill(used, host, spools, preset)


def _slice_fill(used: list[dict], host: str, spools: list[dict], preset: str) -> bool:
    key = _spoolman_sync.current_origin()[0]   # the source spools were read for (slice_fill checked it under the lock)
    printers = _printers.printers_cfg()
    printer = fill_target(printers, host, preset)
    if printer is None:
        return False
    with _slice_lock:  # a new slice for this printer: the questions of the last one are void
        _slice_picks[:] = [p for p in _slice_picks if p["printer"] != printer["id"]]
    if not printer.get("slice_fill", True):
        return False
    places = fill_places(printer)
    if max(s["n"] for s in used) > len(places):
        _core.log.info("Slice uses filament %d but %s has %d slots to fill; not filling them",
                 max(s["n"] for s in used), printer["name"], len(places))
        return False
    changed, picks, gen = False, [], _spoolman_sync.current_origin()[1]
    _slice_count["n"] += 1  # under _printers_lock: tells this slice's questions from an earlier one's
    token = _slice_count["n"]
    for slot in used:
        found = _plate_check.match_spools({"vendor": "", "sub_type": "", **slot}, spools)
        unit, index = places[slot["n"] - 1]
        here = printer["units"][unit]["slots"][index]
        ids = [str(s["id"]) for s in found]
        if len(found) > 1 and here not in ids:
            picks.append({"printer": printer["id"], "name": printer["name"], "n": slot["n"], "unit": unit, "slice": token,
                          "slot": index, "material": str(slot.get("material") or ""),
                          "colour": str(slot.get("colour") or ""), "spools": [s["id"] for s in found][:12], "gen": gen})
            _core.log.info("Filament %d matches %d spools; asking which one goes on %s", slot["n"], len(found), printer["name"])
        if len(found) != 1 or here == ids[0]:
            continue
        place_spool(printers, printer, unit, index, ids[0])
        changed = True
        _core.log.info("Slice: put spool %s on %s slot %d", ids[0], printer["name"], slot["n"])
    with _slice_lock:
        _slice_picks.extend(picks)
    if changed:
        _printers.save_printers(printers, origin=key)
        _printers.bump_printers_rev()
    return changed


def take_pick(data: object) -> dict | None:
    """Take the pick the page answered ({"printer", "n", "slice"}) off the list; None when it is gone, or is
    from an earlier slice than the one asking now."""
    data = data if isinstance(data, dict) else {}
    with _slice_lock:
        pick = next((p for p in _slice_picks if p["printer"] == data.get("printer") and p["n"] == data.get("n")
                     and p["slice"] == data.get("slice")), None)
        if pick is not None:
            _slice_picks.remove(pick)
    return pick


def apply_pick(pick: dict | None, data: object) -> bool:
    """Put the answered spool (one of the pick's matches) on its slot; "spool": null leaves the slot as it is.
    Returns whether the saved printers changed."""
    spool = data.get("spool") if isinstance(data, dict) else None
    if pick is None or spool is None or str(spool) not in {str(s) for s in pick["spools"]}:
        return False
    with _printers._printers_lock:
        if pick.get("gen", _spoolman_sync.current_origin()[1]) != _spoolman_sync.current_origin()[1]:
            return False   # its spools are another Spoolman's: Settings moved on since the slice
        printers = _printers.printers_cfg()
        printer = next((p for p in fill_printers(printers) if p["id"] == pick["printer"]), None)
        if printer is None or (pick["unit"], pick["slot"]) not in fill_places(printer):
            return False  # the printer or its slot is gone since the slice
        place_spool(printers, printer, pick["unit"], pick["slot"], str(spool))
        _printers.save_printers(printers, origin=_spoolman_sync.current_origin()[0])
        _printers.bump_printers_rev()
    return True


def slice_pick(data: object) -> bool:
    """The page's answer to a slice pick: {"printer", "n", "slice", "spool"}."""
    return apply_pick(take_pick(data), data)


def slice_dest(ctx) -> tuple[str, str]:
    """(print host, printer preset) a slice is for."""
    def value(key: str) -> object:
        try:
            return ctx.config_value(key)
        except Exception:
            return None
    host = _moonraker.moon_base(value("print_host")) or _filament_profiles._ui_snap.get("host") or ""
    return host, str(value("printer_settings_id") or _filament_profiles._ui_snap.get("preset") or "")


def slice_fill_ctx(ctx, slots: list[dict]) -> None:
    """slice_fill for the printer preset being sliced for, off the slicing thread."""
    host, preset = slice_dest(ctx)
    if (host or preset) and any(s.get("grams", 0) > 0 for s in slots):
        _filament_profiles.spawn(slice_fill, slots, host, None, preset, name="spooler-slice-fill")


USAGE_FILE = _core.DATA_DIR / "usage.json"
USAGE_MODES = ("ask", "auto", "off")
USAGE_PRINTS = 5
USAGE_OWED_MAX = 100   # older prints still to book or check the page lists beyond USAGE_PRINTS; usage.json keeps them all
_usage: dict = {"plan": None}
_usage_lock = _core.SharedLock(lambda: USAGE_FILE)   # also the history: every writer of either holds it


def keep_prints(prints: list) -> list:
    """Keep recent prints and older ones still to book, check or copy to history."""
    owed = [e for e in prints[USAGE_PRINTS:] if isinstance(e, dict) and
            (e.get("state") in ("pending", "unknown") or e.get("history_pending"))]
    return prints[:USAGE_PRINTS] + owed


def usage_mode() -> str:
    value = _core.get_settings().get("book_usage")
    return value if value in USAGE_MODES else "ask"


def usage_load(strict: bool = False) -> dict:
    """usage.json, empty when there is none (or it was damaged with no good copy: kept aside, see read_json_kept).
    strict, for a writer: a file that is there but can't be read raises OSError, so nothing is saved over the
    bookings in it; a reader gets an empty list instead."""
    try:
        data = _filament_profiles.read_json_kept(USAGE_FILE)
    except FileNotFoundError:
        data = {}
    except ValueError:
        data = {}
    except OSError:
        _core.log.exception("Could not read %s", USAGE_FILE)
        if strict:
            raise
        data = {}
    data = data if isinstance(data, dict) else {}
    if "prints" not in data and isinstance(data.get("pending"), list):
        data["prints"] = keep_prints([dict(e, state="pending") for e in data["pending"] if isinstance(e, dict)])
    out = {key: data.get(key) if isinstance(data.get(key), kind) else kind()
           for key, kind in (("prints", list), ("active", dict), ("last", dict), ("done", list))}
    # Only prints and rows of the shape every reader indexes: a hand-edited or damaged one would raise in booking,
    # undo, resolve and at a print's end (and stop that thread for good).
    # A print with no id or state of its own (pending before 0.30) is still owed: it gets one, never dropped.
    out["prints"] = [{**e, "id": e["id"] if isinstance(e.get("id"), str) else f"kept-{i}",
                      "state": e["state"] if isinstance(e.get("state"), str) else "pending",
                      "rows": [r for r in (e["rows"] if isinstance(e.get("rows"), list) else [])
                               if isinstance(r, dict) and isinstance(r.get("state"), str)]}
                     for i, e in enumerate(out["prints"]) if isinstance(e, dict)]
    # A row saved as "sending" was on its way to Spoolman when Spooler stopped (or couldn't save
    # the answer): whether Spoolman applied it is unknown, so it is never sent again by itself.
    # Every reader holds _usage_lock, and booking holds it throughout, so none is mid-send here.
    for entry in out["prints"]:
        if isinstance(entry, dict) and isinstance(entry.get("origin"), str) and entry["origin"]:
            entry["origin"] = _spoolman_sync.origin_tag(entry["origin"])   # never a Spoolman password (before 0.39.27)
        if not isinstance(entry, dict) or not isinstance(entry.get("rows"), list):
            continue
        for row in entry["rows"]:
            if isinstance(row, dict) and row.get("state") == "sending":
                row.update(state="unknown", error=row.get("error") or _i18n.tr(UNKNOWN_TEXT))
        if any(isinstance(r, dict) and r.get("state") == "unknown" for r in entry["rows"]):
            entry["state"] = "unknown"
    if strict:   # only a writer holds the full lock and can finish the local history update
        pending = [e for e in out["prints"] if e.get("history_pending")]
        if pending:
            try:
                _stats.hist_note_many([(e, {}) for e in pending])
            except OSError as exc:
                _core.log.warning("Could not update bookings in history: %s", exc)
            else:
                for entry in pending:
                    entry.pop("history_pending")
    return out


UNKNOWN_TEXT = "Spooler can't tell whether Spoolman applied this. Check the spool in Spoolman, then say which."


def usage_save(data: dict) -> None:
    """Write usage.json in one step (a crash leaves the old or the new file, never half of one).
    Raises OSError: a booking must not go on when its state can't be kept."""
    _filament_profiles._write_json(USAGE_FILE, data, keep=True)


_usage_seen: dict = {"prints": []}


def _booking_for_page(entry: dict) -> dict:
    """The picker needs to know if booking can retry a saved identity. Keep tags and addresses on the host."""
    item = {k: v for k, v in entry.items() if k not in ("origin", "job", "history_pending")}
    if not item.get("rows"):
        return item
    rows = []
    for saved in item["rows"]:
        row = dict(saved)
        row.pop("booking_detail", None)
        tray = row.pop("tray", None)
        if isinstance(tray, dict) and not row.get("spool"):
            row["can_match"] = bool(re.fullmatch(r"[1-9][0-9]*", str(tray.get("spool_id"))) or
                                    _tag_ids([tray.get("tag_uid"), tray.get("tray_uuid")]))
        rows.append(row)
    item["rows"] = rows
    return item


def usage_state() -> dict:
    """The booking list for the page. Called on OrcaSlicer's UI thread, so it never waits: while a booking
    holds _usage_lock (it does so across Spoolman requests, which can take long when Spoolman is slow or
    offline) it answers with the list as last read, and the booking's own reply brings the new one."""
    enabled = _sources.source() == "spoolman"
    if _usage_lock.acquire(blocking=False):
        try:
            _usage_seen["prints"] = usage_load()["prints"]
        finally:
            _usage_lock.release()
    shown = _usage_seen["prints"][:USAGE_PRINTS + USAGE_OWED_MAX]   # the newest first; older owed ones stay saved
    return {"enabled": enabled, "mode": usage_mode(), "prints": [_booking_for_page(e) for e in shown] if enabled else []}


def usage_plan(slots: list[dict], host: str = "", preset: str = "") -> None:
    """Store the latest slice plan for booking the print that follows on the printer it was sliced for: the one
    chosen for its printer preset, else the one at its print host (take_plan)."""
    if _sources.source() != "spoolman":
        return
    used = [{key: slot[key] for key in ("n", "grams", "preset", "colour", "material")}
            for slot in slots if slot["grams"] > 0]
    # No lock: replaced whole in one assignment (take_plan reads it so too). OrcaSlicer's slicing thread calls this,
    # and must never wait for a booking holding _usage_lock across Spoolman requests.
    _usage["plan"] = {"slots": used, "time": time.time(), "printer": slice_map().get(preset, "") if preset else "",
                      "host": _peers._hostname(host)} if used else None
    _live_updates._local_sync()


PLAN_WINDOW = 30 * 60   # seconds after a slice its plan may go to a print that starts (owner, SPL-004)


def take_plan(dev_id: str) -> list | None:
    """The last slice plan's filament for a print starting on dev_id. Kept after use, so a reprint without a new
    slice still has it. Scoped to the printer it was sliced for (chosen for its preset, else at its print host)
    when that is one of the linked printers; a slice naming no linked printer, or a single linked printer, takes
    any print, as before."""
    # No lock: the plan is replaced whole in one assignment, and this runs on the poll thread under _live_lock, which
    # must never wait for a booking holding _usage_lock (the page's live snapshot would wait with it).
    plan = _usage["plan"]
    # ponytail: a time window, not the print's name (OrcaSlicer's slice doesn't know the name the print will carry):
    # a print started more than PLAN_WINDOW after the slice is another print, booked from its job file or by hand.
    if not plan or time.time() - plan.get("time", 0) > PLAN_WINDOW:
        return None
    links = {pid: _peers._hostname((entry.get("link") or {}).get("ip")) for pid, entry in list(_live_updates._local.items())}
    if plan.get("printer") in links:
        meant = {plan["printer"]}
    else:
        meant = {pid for pid, host in links.items() if _peers.same_host(host, plan.get("host") or "")}
    return plan["slots"] if len(links) <= 1 or not meant or dev_id in meant else None


def _tag_ids(value: object) -> set[str]:
    out = set()
    items = value if isinstance(value, list) else [value]
    for item in items:
        if isinstance(item, dict):
            item = item.get("uid") or item.get("id")
        text = str(item or "").strip()
        if text.startswith(('"', "[")):
            try:
                loaded = json.loads(text)
            except ValueError:
                pass
            else:
                if isinstance(loaded, list):
                    out |= _tag_ids(loaded)
                    continue
                text = str(loaded)
        # One field may hold several chips of one spool, e.g. U1's card_uids "0463120E350289,048389EF360289".
        for part in re.split(r"[,;|\n]", text):
            part = re.sub(r"[\s:\-\"]", "", part).upper()
            if len(part) >= 8 and re.fullmatch(r"[0-9A-F]+", part) and part.strip("0"):
                out.add(part)
    return out


def spool_tags(spool: dict) -> set[str]:
    extra = spool.get("extra")
    first = _tag_ids(extra.get("tag") if isinstance(extra, dict) else None)
    if first:
        return first
    tags = _tag_ids(spool.get("tags"))
    filament = spool.get("filament")
    for holder in (spool, filament if isinstance(filament, dict) else {}):
        extra = holder.get("extra")
        for value in (extra.values() if isinstance(extra, dict) else []):
            tags |= _tag_ids(value)
    return tags


def match_spool(tray: dict | None, spools: list[dict]) -> dict | None:
    """The one spool whose RFID tag matches the tray, else None."""
    if not tray:
        return None
    # Klipper lanes and network printers' toolheads name their Spoolman spool directly.
    if tray.get("spool_id") not in (None, ""):
        spool = _moonraker._spool_by_id(tray["spool_id"], spools)
        if spool is not None and not spool.get("archived"):
            return spool
    uids = _tag_ids([tray.get("tag_uid"), tray.get("tray_uuid")])
    found = [sp for sp in spools if not sp.get("archived") and uids & spool_tags(sp)]
    return found[0] if len(found) == 1 else None


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import printers as _printers  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
from . import stats as _stats  # noqa: E402
