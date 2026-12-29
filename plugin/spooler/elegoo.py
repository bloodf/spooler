# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Elegoo Centauri Carbon and Centauri Carbon 2: the CANVAS trays and the running print, read only."""

import contextlib
import json
import os
import re
import socket
import threading
import time
from pathlib import Path

# --- Elegoo Centauri Carbon 2 -------------------------------------------------------------
# LAN mode: the printer answers a UDP probe with its serial, and runs an MQTT broker (plain TCP)
# whose password is the access code on its screen. A client registers, then asks with numbered
# methods and gets status changes pushed. It serves only a few clients, drops one that stops
# pinging, and ignores requests sent back to back. Only these two read methods are ever sent.
# Any connection may subscribe to every client's replies without registering, so Spooler shares what
# OrcaSlicer's own connection (or another app's) is already being told, and takes one of the few
# registrations only for what nobody else is asking.
# Protocol: https://github.com/danielcherubini/elegoo-homeassistant/blob/main/docs/CC2_PROTOCOL.md

PROBE_SECS = 1.5
CC2_DISCOVERY_PORT = 52700
CC2_MQTT_PORT = 1883
CC2_USER = "elegoo"
CC2_OPEN_CODE = "123456"    # the password of a printer with no access code set (token_status 0)
CC2_GET_STATUS = 1002
CC2_GET_CANVAS = 2005
CC2_STATUS_PUSH = 6000
CC2_REGISTER_SECS = 10.0
CC2_LISTEN = 15.0           # first only listening, for the replies other apps get
CC2_QUIET = 45.0            # a reply nobody got for this long is asked for by Spooler
CC2_RETRY = 60.0            # between two registrations
CC2_PING = 10.0
CC2_SILENT = 35.0           # without an answer (a PONG comes every CC2_PING) the registration is gone
UPDATE_GAP = 2.0               # between two requests, and between two updates of the page
CC2_EVERY = {CC2_GET_STATUS: 30.0, CC2_GET_CANVAS: 10.0}  # pushes may be lost: the status is asked again
BUSY_WAIT = 15.0
CC2_TRAYS = 4
CC2_UNITS = 4
CC2_PRINTING = 2            # machine_status.status; sub_status then says what the print is doing
CC2_EMERGENCY = 14
CC2_SUB_STATES = {2501: "PAUSE", 2502: "PAUSE", 2505: "PAUSE", 2077: "FINISH", 2503: "FAILED", 2504: "FAILED"}
CC2_PRINT_STATES = {"printing": "RUNNING", "paused": "PAUSE", "complete": "FINISH",
                    "cancelled": "FAILED", "error": "FAILED"}

# --- Elegoo Centauri Carbon ---------------------------------------------------------------
# The first model speaks SDCP: it answers "M99999" over UDP with its mainboard id, then takes
# JSON commands over a WebSocket, with no password and at most five clients. Its firmware can
# crash, print and all, on commands it doesn't know sent repeatedly: only the status (0) is
# polled, and the CANVAS (324) is asked again only on a printer that answered it.
# Protocol: https://github.com/bjan/pycentauri/blob/main/docs/PROTOCOL.md and
# https://github.com/elegooofficial/elegoo-link

CC_DISCOVERY_PORT = 3000
CC_PORT = 3030
CC_GET_STATUS = 0
CC_GET_CANVAS = 324
CC_EVERY = {CC_GET_STATUS: 5.0, CC_GET_CANVAS: 10.0}
CC_SILENT = 35.0
CC_PRINTING = 1             # in CurrentStatus
CC_PRINT_STATES = {5: "PAUSE", 6: "PAUSE", 7: "FAILED", 8: "FAILED", 9: "FINISH", 13: "RUNNING",
                   14: "FAILED"}    # PrintInfo.Status
_cc_canvas: dict = {}       # by printer: whether it answered the CANVAS command it was sent
_client_ids: dict = {}  # by printer: a reconnect reuses the registration instead of taking another
_shown: dict = {}  # per connected printer, the last (link, canvas, job) drawn


class BusyError(ConnectionError):
    """Every connection the printer serves is taken."""


def _probe(host: str, port: int, message: bytes) -> dict:
    """The JSON object a printer answers a UDP probe with; {} without one."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sock:
            sock.settimeout(PROBE_SECS)
            sock.connect((host, port))  # only this host's answers are received
            for _ in range(2):  # UDP: a first probe is sometimes lost
                sock.send(message)
                try:
                    return _dict(json.loads(sock.recv(4096)))
                except TimeoutError:
                    continue
    except (OSError, ValueError):
        pass
    return {}


def discover(host: str) -> dict | None:
    """A Centauri Carbon 2's answer to the discovery probe ({"sn", "token_status", ...}), or None."""
    info = _dict(_probe(host, CC2_DISCOVERY_PORT, b'{"id": 0, "method": 7000}').get("result"))
    # The serial becomes part of the MQTT topics: no separators or wildcards in it.
    return info if re.fullmatch(r"[A-Za-z0-9]{6,32}", str(info.get("sn") or "")) else None


def discover_cc(host: str) -> str | None:
    """A Centauri Carbon's mainboard id, from its answer to the discovery probe, or None."""
    board = str(_dict(_probe(host, CC_DISCOVERY_PORT, b"M99999").get("Data")).get("MainboardID") or "")
    return board if re.fullmatch(r"[A-Za-z0-9]{6,64}", board) else None


def answers(host: str) -> bool:
    """Whether either Centauri Carbon is at host."""
    return discover(host) is not None or discover_cc(host) is not None


def _dict(value: object) -> dict:
    return value if isinstance(value, dict) else {}


def _number(value: object) -> float | None:
    ok = isinstance(value, (int, float)) and not isinstance(value, bool) and 0 <= value < 1e9
    return value if ok else None


def merge(status: dict, delta: dict) -> dict:
    """The status after a push, which names only what changed."""
    out = dict(status)
    for key, value in delta.items():
        out[key] = merge(out[key], value) if isinstance(value, dict) and isinstance(out.get(key), dict) else value
    return out


def job(status: dict) -> dict:
    """Bambu-shaped job fields; {} while the printer hasn't said what it is doing."""
    machine, task = _dict(status.get("machine_status")), _dict(status.get("print_status"))
    code = machine.get("status")
    if not isinstance(code, int):
        return {}
    if code == CC2_PRINTING:
        state = CC2_SUB_STATES.get(_live_updates._int(machine.get("sub_status")), "RUNNING")
    elif code == CC2_EMERGENCY:
        state = "FAILED"
    else:
        state = CC2_PRINT_STATES.get(str(task.get("state") or "").lower(), "IDLE")
    file = str(task.get("filename") or "")
    percent = _number(machine.get("progress"))
    out = {"gcode_state": state, "gcode_file": file, "subtask_name": Path(file).stem,
           "mc_percent": min(100, round(percent or 0))}
    left, layer = _number(task.get("remaining_time_sec")), _number(task.get("current_layer"))
    if left is not None and state in ("RUNNING", "PAUSE"):
        out["mc_remaining_time"] = round(left / 60)
    if layer is not None:
        out["layer_num"] = int(layer)
    return out


def cc_job(status: dict) -> dict:
    """Bambu-shaped job fields from a Centauri Carbon's status; {} without its PrintInfo."""
    info = _dict(status.get("PrintInfo"))
    code = info.get("Status")
    if not isinstance(code, int):
        return {}
    # "CurrenStatus" is how some firmware spells it.
    machine = status.get("CurrentStatus", status.get("CurrenStatus"))
    busy = isinstance(machine, list) and CC_PRINTING in machine
    state = CC_PRINT_STATES.get(code, "RUNNING" if busy else "IDLE")
    file = str(info.get("Filename") or "")
    out = {"gcode_state": state, "gcode_file": file, "subtask_name": Path(file).stem,
           "mc_percent": min(100, round(_number(info.get("Progress")) or 0))}
    spent, total = _number(info.get("CurrentTicks")), _number(info.get("TotalTicks"))
    if spent is not None and total and state in ("RUNNING", "PAUSE"):
        out["mc_remaining_time"] = round(max(0, total - spent) / 60)
    layer, layers = _number(info.get("CurrentLayer")), _number(info.get("TotalLayer"))
    if layer is not None:
        out["layer_num"] = int(layer)
    if layers:
        out["total_layer_num"] = int(layers)
    return out


def _any_brand(vendor: str, kind: str, colour: str, spools: list[dict]) -> tuple[str, list[dict]]:
    """The brand and spools to match a tray against. A tray often says ELEGOO for another brand's
    filament, so when no spool of that brand fits, the one filament of this material in exactly this
    colour is taken, whatever its brand. Two such filaments are a guess, so neither is."""
    slot = {"preset": "", "vendor": vendor, "material": kind, "colour": colour}
    if _plate_check.match_spools(slot, spools):
        return vendor, spools
    same = [s for s in spools if _sources._hex6((s.get("filament") or {}).get("color_hex")) == colour]
    found = _plate_check.match_spools(dict(slot, vendor=""), same)
    if len({s["filament"].get("id") for s in found}) == 1:
        return "", found
    return vendor, spools


def _tray(slot: int, item: dict, spools: list[dict], target: str, names: tuple = (), number: int = 0) -> dict:
    """One CANVAS tray, matched to a Spoolman spool: the one assigned to slot C<number> on the card, else
    by brand, material and colour (see _any_brand). Status 0 is empty."""
    kind = str(item.get("filament_type") or "").strip()
    colour = _sources._hex6(item.get("filament_color"))
    if not item.get("status") or not (kind or colour):
        return {"id": str(slot)}
    bound = _moonraker.spool_at_slot(spools, names, "C", number) if number else None
    if bound is not None:  # the assigned spool's own name and colour, whatever the tray says
        return _moonraker._spool_tray(slot, bound, target, linked="spooler")
    vendor = str(item.get("brand") or "").strip()
    name = str(item.get("filament_name") or "").strip()
    label = " ".join(part for part in (vendor, name or kind) if part)
    # "PLA Basic" is the type "PLA" with the sub type "Basic", which breaks a tie between spools.
    sub = name[len(kind):].strip() if name.upper().startswith(kind.upper()) else name
    brand, spools = _any_brand(vendor, kind, colour, spools)
    return _moonraker.slot_tray(slot, None, "", brand, kind, colour + "FF" if colour else "", label,
                                spools, target, sub=sub)


def _tray_id(value: object) -> int | None:
    """A tray number as an int, also when firmware sends it as text ("0") or a float; None when it isn't one."""
    if isinstance(value, bool):
        return None
    try:
        number = float(str(value).strip()) if isinstance(value, str) else value
        return int(number) if isinstance(number, (int, float)) and number == int(number) else None
    except (ValueError, OverflowError):
        return None


def report(canvas: dict | None, task: dict, spools: list[dict], target: str = "", names: tuple = ()) -> dict:
    """A Bambu-shaped report from a CANVAS reply and the job fields: one unit of four trays for each
    connected CANVAS, the tray feeding the printer marked active, and the running print. With no CANVAS
    connected the printer's own spool is one slot, the spool holder, linked as C1 like a CANVAS's first
    tray (#240). canvas None: not known yet, so no slot is shown."""
    units: dict = {}
    active = 255  # none
    listed = (canvas or {}).get("canvas_list")
    for unit in listed if isinstance(listed, list) else []:
        number = unit.get("canvas_id") if isinstance(unit, dict) else None
        if not isinstance(number, int) or not 0 <= number < CC2_UNITS or not unit.get("connected", 1):
            continue
        items = unit.get("tray_list")
        by_id = {_tray_id(t.get("tray_id")): t for t in (items if isinstance(items, list) else []) if isinstance(t, dict)}
        trays = [_tray(i, by_id.get(i, {}), spools, target, names, number * CC2_TRAYS + i + 1)
                 for i in range(CC2_TRAYS)]
        units[number] = {"id": str(number), "tray": trays}
        for i in range(CC2_TRAYS):
            if by_id.get(i, {}).get("status") == 2:
                active = number * CC2_TRAYS + i
    if canvas is not None and not units:
        # The printer reports nothing about this spool: the card shows the one assigned to C1, else an empty slot
        # that still takes one (the card's "single" flag).
        bound = _moonraker.spool_at_slot(spools, names, "C", 1)
        tray = _moonraker._spool_tray(0, bound, target, linked="spooler") if bound is not None else {"id": "0"}
        units[0] = {"id": "0", "source": "holder", "box": -1, "size": 1, "tray": [tray]}
        active = 0
    return {"print": {"ams": {"ams": [units[n] for n in sorted(units)], "tray_now": str(active)}, **task}}


def redraw(pid: str) -> None:
    """Match a connected printer's trays again, after a spool was assigned to one or taken off it."""
    held = _shown.get(pid)
    if held:
        _apply(pid, *held)   # with the link's stop: a printer removed since it was drawn is not drawn back


def redraw_all() -> None:
    """A spool's location changed: every connected printer's trays are matched again."""
    for pid in list(_shown):
        redraw(pid)


def _apply(pid: str, link: dict, canvas: dict | None, task: dict, stop: threading.Event | None = None) -> None:
    if stop is not None and stop.is_set():
        return  # the printer was removed (or its link restarted) while this report was on its way
    _shown[pid] = (link, canvas, task, stop)
    target = _peers.target_for_host(link["ip"])
    # The names slot_bind writes a location with: this card's own name first, then the model's while no other
    # card shares its preset (links written under the model name), never another card's name.
    names = _peers.location_names(target, link["ip"], link["name"]) or (link["name"],)
    doc = report(canvas, task, _core.current_spools(), target, names)
    # Not tracked: the printer reports no filament used per tray, so there is nothing to book.
    # single: the spool holder slot takes a spool while it reads empty (the printer never says what it holds).
    single = any(unit.get("source") == "holder" for unit in doc["print"]["ams"]["ams"])
    _live_updates.live_apply(pid, link["name"], doc, link=pid, full=True, track=False,
                             card={"unit_label": "CANVAS", "bind": "C", "single": single})
    _live_updates._live["links"][pid] = "live"
    _core._report(f"Printer {link['name']}", None)


def _session(pid: str, link: dict, serial: str, code: str, stop: threading.Event) -> None:
    """One MQTT session, until stopped or the link drops."""
    client = _client_ids.setdefault(pid, "0cli" + os.urandom(3).hex())
    base = f"elegoo/{serial}"
    mine = f"{base}/{client}"
    state: dict = {"registered": False, "pending": False, "status": {}, "canvas": None, "changed": False}
    # monotonic() counts from boot, so "never" must be -inf, not 0. got: when a reply last came, to
    # anyone; asked: when it came or Spooler last asked for it.
    got = dict.fromkeys(CC2_EVERY, float("-inf"))
    asked = dict(got)
    start = time.monotonic()
    times = {"heard": start, "register": float("-inf"), "registered": float("-inf"), "ping": float("-inf"),
             "request": float("-inf"), "applied": float("-inf")}
    number = 0

    def quiet(since: float) -> bool:
        return time.monotonic() - since > CC2_QUIET

    def on_report(_serial: str, doc: object):
        doc = _dict(doc)
        now = times["heard"] = time.monotonic()
        if doc.get("client_id") == client and "error" in doc:  # the answer to the registration
            state["pending"] = False
            error = str(doc.get("error") or "")
            if error == "too many clients":
                if quiet(got[CC2_GET_CANVAS]):
                    raise BusyError("The printer has no free connection")
                return  # another app's replies still come; the rest waits for a free connection
            if error not in ("ok", "already registered"):
                raise ConnectionError(f"The printer refused to register Spooler ({error[:80] or 'no reason given'})")
            state["registered"], times["registered"] = True, now
            return
        result = _dict(doc.get("result"))
        method, failed = doc.get("method"), result.get("error_code", 0) != 0
        # Any client may publish on this broker: only a number is a method (a list or object would raise below).
        method = method if isinstance(method, int) and not isinstance(method, bool) else None
        if method in CC2_EVERY:
            got[method] = asked[method] = now
        # A first CANVAS answer without trays (or an error) still lets the print show.
        if method == CC2_GET_CANVAS and (state["canvas"] is None or not failed):
            state["canvas"] = _dict(result.get("canvas_info"))
        elif method == CC2_STATUS_PUSH and not failed:
            state["status"] = merge(state["status"], result)
        elif method == CC2_GET_STATUS and not failed:
            state["status"] = result
        else:
            return
        state["changed"] = True

    def register(now: float) -> list:
        """The registration to send, once listening alone leaves something unknown."""
        if state["pending"]:
            if now - times["register"] <= CC2_REGISTER_SECS:
                return []
            if quiet(got[CC2_GET_CANVAS]):
                raise ConnectionError("The printer stopped answering")
            state["pending"] = False
        if now - start < CC2_LISTEN or now - times["register"] < CC2_RETRY or not any(map(quiet, got.values())):
            return []
        state["pending"], times["register"] = True, now
        return [(f"{base}/api_register", json.dumps({"client_id": client, "request_id": client}))]

    def tick():
        nonlocal number
        now = time.monotonic()
        # Other apps' traffic keeps "heard" fresh, so a registration the printer forgot shows as no CANVAS reply.
        forgotten = state["registered"] and quiet(max(got[CC2_GET_CANVAS], times["registered"]))
        if now - times["heard"] > CC2_SILENT or forgotten:
            raise ConnectionError("The printer stopped answering")
        if state["changed"] and state["canvas"] is not None and now - times["applied"] >= UPDATE_GAP:
            state["changed"], times["applied"] = False, now
            _apply(pid, link, state["canvas"], job(state["status"]), stop)
        if not state["registered"]:
            return register(now)
        out = []
        if now - times["ping"] >= CC2_PING:
            times["ping"] = now
            out.append((f"{mine}/api_request", json.dumps({"type": "PING"})))
        due = [m for m, every in CC2_EVERY.items() if now - asked[m] >= every]
        if due and now - times["request"] >= UPDATE_GAP:
            method = min(due, key=asked.get)  # the one waiting longest
            number += 1
            asked[method] = times["request"] = now
            out.append((f"{mine}/api_request", json.dumps({"id": number, "method": method})))
        return out

    with socket.create_connection((_anycubic._host(link["ip"]), CC2_MQTT_PORT), timeout=8) as sock:
        _live_updates._live["links"][pid] = "waiting"
        _live_updates._mqtt_run(sock, CC2_USER, code,
                                [f"{mine}/register_response", f"{base}/+/api_response", f"{base}/api_status"],
                                [], on_report,
                                lambda: _live_updates._live_active() and not stop.is_set(),
                                client_id=client, tick=tick)
        with contextlib.suppress(OSError):   # already closed by the printer: stopping is still clean
            sock.sendall(b"\xe0\x00")  # MQTT DISCONNECT: free the connection at once


def cc_command(board: str, cmd: int, request: str, now_ms: int) -> str:
    """The SDCP envelope of one command without arguments."""
    return json.dumps({"Id": board, "Topic": f"sdcp/request/{board}", "Data": {
        "Cmd": cmd, "Data": {}, "RequestID": request, "MainboardID": board, "TimeStamp": now_ms, "From": 1}})


def _cc_message(payload: bytes) -> dict:
    """A frame as an object; some firmware puts the length in front of it. {} for "pong" and the like."""
    start = payload.find(b"{")
    if start < 0 or payload[:start].strip().strip(b"0123456789"):
        return {}
    try:
        return _dict(json.loads(payload[start:]))
    except ValueError:
        return {}


def _cc_session(pid: str, link: dict, board: str, stop: threading.Event) -> None:
    """One WebSocket session with a Centauri Carbon, until stopped or the link drops."""
    host = _anycubic._host(link["ip"])
    status: dict = {}
    canvas: dict | None = None   # this session's CANVAS answer
    changed = False
    asked = dict.fromkeys(CC_EVERY, float("-inf"))
    canvas_request = ""
    canvas_asked = None   # when this session first asked for the CANVAS
    applied = float("-inf")
    parts: list[bytes] = []
    with socket.create_connection((host, CC_PORT), timeout=8) as sock:
        try:
            _live_updates._ws_handshake(sock, f"ws://{_anycubic.url_host(host)}:{CC_PORT}/websocket", "The printer")
        except ConnectionError as exc:
            if "500" in str(exc):  # its answer to a sixth client
                raise BusyError("The printer has no free connection") from None
            raise
        sock.settimeout(1.0)
        _live_updates._live["links"][pid] = "waiting"
        heard = time.monotonic()
        while _live_updates._live_active() and not stop.is_set():
            now = time.monotonic()
            if now - heard > CC_SILENT:
                raise ConnectionError("The printer stopped answering")
            for cmd, every in CC_EVERY.items():
                # The CANVAS command: once, then only on a printer that answered it. The first one waits for an
                # idle printer: a command its firmware doesn't know can crash it, and the print with it.
                tried = _cc_canvas.get(pid)
                idle = _dict(status.get("PrintInfo")).get("Status") == 0
                if now - asked[cmd] < every or (cmd == CC_GET_CANVAS and (tried is False or (tried is None and not idle))):
                    continue
                request = os.urandom(8).hex()
                if cmd == CC_GET_CANVAS:
                    canvas_request = request
                    canvas_asked = now if canvas_asked is None else canvas_asked
                    _cc_canvas.setdefault(pid, False)
                asked[cmd] = now
                text = cc_command(board, cmd, request, int(time.time() * 1000))
                sock.sendall(_live_updates._ws_frame(1, text.encode("utf-8")))
            # The first CANVAS answer of a session is waited for (it comes at once when it comes), so a printer with
            # one never shows its spool holder slot in between.
            waiting = canvas is None and canvas_asked is not None and now - canvas_asked < CC_EVERY[CC_GET_CANVAS]
            if changed and status and now - applied >= UPDATE_GAP and not waiting:
                changed, applied = False, now
                # Without an answer: no CANVAS on a printer never asked (it was printing) or that never answered, so
                # its spool holder slot shows; one that answered before shows no slot until it answers again.
                known = canvas if canvas is not None else None if _cc_canvas.get(pid) else {}
                _apply(pid, link, known, cc_job(status), stop)
            frame = _live_updates._ws_read(sock, "The printer")
            if frame is None:
                continue
            final, opcode, data = frame
            if opcode == 9:
                sock.sendall(_live_updates._ws_frame(10, data))
            elif opcode == 8:
                raise ConnectionError("The printer closed the connection")
            if opcode not in (0, 1):
                continue
            parts = parts + [data] if opcode == 0 else [data]
            if sum(map(len, parts)) > _live_updates.WS_MAX:
                raise ConnectionError("The printer sent a message too large")
            if not final:
                continue
            doc = _cc_message(b"".join(parts))
            parts = []
            if isinstance(doc.get("Status"), dict):
                status, changed, heard = doc["Status"], True, time.monotonic()
                continue
            body = _dict(doc.get("Data"))
            if canvas_request and body.get("RequestID") == canvas_request:
                reply = _dict(body.get("Data"))
                found = reply.get("canvas_info", reply)
                if reply.get("Ack", 0) == 0 and isinstance(_dict(found).get("canvas_list"), list):
                    canvas, changed = found, True
                    _cc_canvas[pid] = True
        with contextlib.suppress(OSError):
            sock.sendall(_live_updates._ws_frame(8, b""))


def run(pid: str, link: dict, stop: threading.Event) -> bool:
    """Read either Centauri Carbon until stopped. False when only a (new) access code can get further: the
    card then asks for it, and saving one starts the link again. Raises when the link drops."""
    host = _anycubic._host(link["ip"])
    info = discover(host)
    board = None if info else discover_cc(host)
    if info is None and board is None:
        raise ConnectionError("The printer didn't answer the discovery probe")
    code = link.get("code") or (CC2_OPEN_CODE if info and info.get("token_status") == 0 else "")
    if info and not code:
        _live_updates._live["links"][pid] = "elegoo_code"
        return False
    try:
        if info:
            _session(pid, link, str(info["sn"]), code, stop)
        else:
            _cc_session(pid, link, board, stop)
    except _live_updates.AuthError:
        _live_updates._live["links"][pid] = "elegoo_auth"
        _core.log.warning("%s refused the access code", link["name"])
        return False
    except BusyError:
        _live_updates._live["links"][pid] = "elegoo_busy"
        _core._report(f"Printer {link['name']}", "no free connection")
        stop.wait(BUSY_WAIT)
    finally:
        _shown.pop(pid, None)  # a link that dropped has nothing current to redraw
    return True


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import anycubic as _anycubic  # noqa: E402
from . import core as _core  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import sources as _sources  # noqa: E402
