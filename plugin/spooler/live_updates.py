# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Live spool updates: Bambu printers over local MQTT and the Spoolman WebSocket."""

import base64
import hashlib
import json
import os
import re
import socket
import ssl
import struct
import threading
import time
import urllib.parse
from pathlib import Path

from . import core as _core

LOCAL_PORT = 8883
LIVE_IDLE = 90.0
LIVE_PING = 15.0
LIVE_DEAD = 35.0
LIVE_JUMP = 10.0
LIVE_RETRY = (2.0, 5.0, 15.0)
_live: dict = {"seen": 0.0, "printers": {}, "links": {}, "keep": False}
# Printers whose job-file (FTPS) certificate changed while their status link stays up: shown "cert" on the card over
# the link's own state until Refresh or Printer replaced - trust new certificate.
_cert_refused: set = set()
_local: dict = {}
_live_lock = threading.Lock()


def _mqtt_len(size: int) -> bytes:
    out = bytearray()
    while True:
        digit, size = size % 128, size // 128
        out.append(digit | (128 if size else 0))
        if not size:
            return bytes(out)


def _mqtt_str(text: str) -> bytes:
    raw = text.encode("utf-8")
    return struct.pack("!H", len(raw)) + raw


def _mqtt_packet(first: int, body: bytes) -> bytes:
    return bytes([first]) + _mqtt_len(len(body)) + body


def _mqtt_connect(user: str, password: str, client_id: str = "") -> bytes:
    body = _mqtt_str("MQTT") + b"\x04\xc2" + struct.pack("!H", 60)
    body += _mqtt_str(client_id or "spooler-" + os.urandom(4).hex()) + _mqtt_str(user) + _mqtt_str(password)
    return _mqtt_packet(0x10, body)


def _mqtt_subscribe(topic: str, packet_id: int) -> bytes:
    return _mqtt_packet(0x82, struct.pack("!H", packet_id) + _mqtt_str(topic) + b"\x00")


def _mqtt_publish(topic: str, payload: str) -> bytes:
    return _mqtt_packet(0x30, _mqtt_str(topic) + payload.encode("utf-8"))


MQTT_MAX = 1 << 20     # largest MQTT packet accepted, in bytes; status reports are a few dozen KB
PACKET_SECS = 15.0     # the whole of one packet must arrive within this, however it is split


def _mqtt_exact(sock, size: int, who: str = "The printer", deadline: float | None = None,
                alive=None) -> bytes:
    """Exactly size bytes. Raises TimeoutError once the deadline (absolute, monotonic) passes,
    checked between chunks too, so a sender trickling bytes can't hold it; ConnectionError when
    alive() turns false (the link was stopped) or the peer closes."""
    data = bytearray()
    deadline = time.monotonic() + PACKET_SECS if deadline is None else deadline
    while len(data) < size:
        if time.monotonic() > deadline:
            raise TimeoutError(f"{who} sent a message too slowly")
        if alive is not None and not alive():
            raise ConnectionError("The connection was stopped")
        try:
            chunk = sock.recv(min(size - len(data), 65536))
        except socket.timeout:
            continue
        if not chunk:
            raise ConnectionError(f"{who} closed the connection")
        data += chunk
    return bytes(data)


def _mqtt_read(sock, alive=None) -> tuple[int, bytes] | None:
    """Next packet as (type byte, body), or None on timeout. The size is checked against MQTT_MAX
    before any of the body is read; a length of more than four bytes is refused."""
    try:
        first = sock.recv(1)
    except socket.timeout:
        return None
    if not first:
        raise ConnectionError("The printer closed the connection")
    deadline = time.monotonic() + PACKET_SECS
    size = 0
    for shift in (0, 7, 14, 21):
        digit = _mqtt_exact(sock, 1, deadline=deadline, alive=alive)[0]
        size += (digit & 127) << shift
        if not digit & 128:
            break
    else:
        raise ConnectionError("The printer sent a malformed packet")
    if size > MQTT_MAX:
        raise ConnectionError(f"The printer sent a {size} byte packet, more than Spooler accepts")
    return first[0], _mqtt_exact(sock, size, deadline=deadline, alive=alive) if size else b""


def _mqtt_message(packet: tuple[int, bytes]) -> tuple[str, bytes] | None:
    """(topic, payload) of a PUBLISH packet, or None when it is malformed."""
    first, body = packet
    if len(body) < 2:
        return None
    size = struct.unpack("!H", body[:2])[0]
    start = 2 + size + (2 if first & 0x06 else 0)  # QoS 1 and 2 carry a packet id after the topic
    if len(body) < start:
        return None
    return body[2:2 + size].decode("utf-8", "replace"), body[start:]


# --- Live spool updates -------------------------------------------------------------------
# Spoolman pushes every spool change over a WebSocket. A small RFC 6455 client listens on one
# daemon thread and tells the open page to refresh, so a change made in Spoolman shows within a
# second. The 60 s poll stays for when the socket can't connect (some reverse proxies drop the
# upgrade headers).

WS_GUID = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
WS_MAX = 1 << 20     # largest frame or message accepted, in bytes
WS_KEEP = 30.0       # seconds between keepalive frames; Spoolman answers each one
WS_DEAD = 75.0       # silence after which the socket is taken as dead
WS_RETRY = (2.0, 5.0, 15.0, 60.0, 300.0)   # a proxy that refuses the upgrade isn't asked four times a minute all session
WS_DEBOUNCE = 1.0    # a burst of changes within this many seconds refreshes once
WS_KEY = "Live spool updates"
_ws: dict = {"url": "", "stop": None, "post": None}


def ws_url(spoolman_url: object) -> str:
    """ws(s)://host[:port][/prefix]/api/v1/spool for a Spoolman address, or '' when unusable."""
    try:
        parts = urllib.parse.urlsplit(_sources.clean_url(str(spoolman_url or "")))
        parts.port  # noqa: B018 - raises ValueError for a port that isn't a number
    except ValueError:  # "http://[::1": an address typed half way
        return ""
    if parts.scheme not in ("http", "https") or not parts.hostname:
        return ""
    scheme = "wss" if parts.scheme == "https" else "ws"
    return urllib.parse.urlunsplit((scheme, parts.netloc, parts.path.rstrip("/") + "/api/v1/spool", "", ""))


def _ws_frame(opcode: int, payload: bytes) -> bytes:
    """One final client frame, masked as the protocol requires."""
    size = len(payload)
    if size < 126:
        head = bytes([0x80 | opcode, 0x80 | size])
    elif size < 65536:
        head = bytes([0x80 | opcode, 0xFE]) + struct.pack("!H", size)
    else:
        head = bytes([0x80 | opcode, 0xFF]) + struct.pack("!Q", size)
    mask = os.urandom(4)
    return head + mask + bytes(b ^ mask[i % 4] for i, b in enumerate(payload))


def _ws_read(sock, who: str = "Spoolman") -> tuple[bool, int, bytes] | None:
    """Next frame as (final, opcode, payload), or None on timeout."""
    try:
        first = sock.recv(1)
    except socket.timeout:
        return None
    if not first:
        raise ConnectionError(f"{who} closed the connection")
    second = _mqtt_exact(sock, 1, who)[0]
    size = second & 127
    if size == 126:
        size = struct.unpack("!H", _mqtt_exact(sock, 2, who))[0]
    elif size == 127:
        size = struct.unpack("!Q", _mqtt_exact(sock, 8, who))[0]
    if size > WS_MAX:
        raise ConnectionError(f"{who} sent a {size} byte frame")
    mask = _mqtt_exact(sock, 4, who) if second & 128 else b""
    data = _mqtt_exact(sock, size, who) if size else b""
    if mask:
        data = bytes(b ^ mask[i % 4] for i, b in enumerate(data))
    return bool(first[0] & 0x80), first[0] & 15, data


WS_HANDSHAKE_SECS = 30.0


def _ws_handshake(sock, url: str, who: str = "Spoolman") -> None:
    """Ask for the upgrade and check the server's Sec-WebSocket-Accept; raises ConnectionError."""
    parts = urllib.parse.urlsplit(url)
    key = base64.b64encode(os.urandom(16)).decode("ascii")
    auth = "".join(f"{k}: {v}\r\n" for k, v in _core.split_auth(url)[1].items())
    path = urllib.parse.quote(parts.path or "/", safe="/%:@!$&'()*+,;=~-._")   # a non-ASCII path, percent-encoded
    sock.sendall((f"GET {path} HTTP/1.1\r\nHost: {parts.netloc.rpartition('@')[2].encode('idna').decode('ascii')}\r\n"
                  f"{auth}Upgrade: websocket\r\nConnection: Upgrade\r\n"
                  f"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: 13\r\n"
                  f"User-Agent: {_core.PLUGIN_NAME}/{_core.PLUGIN_VERSION}\r\n\r\n").encode("ascii"))
    head = b""
    deadline = time.monotonic() + WS_HANDSHAKE_SECS   # one limit for the whole answer, not per byte
    while not head.endswith(b"\r\n\r\n"):
        if time.monotonic() > deadline:
            raise ConnectionError(f"{who}'s upgrade answer took too long")  # byte by byte, so no frame is read with the headers
        head += _mqtt_exact(sock, 1, who)
        if len(head) > 16384:
            raise ConnectionError(f"{who}'s upgrade answer is too long")
    lines = head.decode("latin-1").split("\r\n")
    if lines[0].split(" ")[1:2] != ["101"]:
        raise ConnectionError(f"{who} refused the WebSocket ({lines[0].strip()})")
    headers = {k.strip().lower(): v.strip() for k, _, v in (line.partition(":") for line in lines[1:]) if k}
    want = base64.b64encode(hashlib.sha1(key.encode("ascii") + WS_GUID).digest()).decode("ascii")
    if headers.get("sec-websocket-accept") != want:
        raise ConnectionError(f"{who}'s WebSocket answer has the wrong key")


def _ws_change(text: bytes) -> bool:
    """True for a spool added, updated or deleted event."""
    try:
        doc = json.loads(text.decode("utf-8"))
    except ValueError:
        return False
    return (isinstance(doc, dict) and doc.get("resource") == "spool"
            and doc.get("type") in ("added", "updated", "deleted"))


def _ws_notify() -> None:
    post = _ws["post"]
    if post is None:
        return
    try:
        post({"type": "spool_changed"})
    except Exception as exc:  # the window was closed meanwhile
        _core.log.debug("Could not tell the page about a spool change: %s", exc)


def _ws_listen(sock, stop: threading.Event) -> None:
    """Read frames until stop, a close frame or silence. Expects a 1 s socket timeout."""
    heard = sent = time.monotonic()
    due = 0.0
    parts: list[bytes] = []
    while not stop.is_set():
        now = time.monotonic()
        if due and now >= due:
            due = 0.0
            _ws_notify()
        if now - heard > WS_DEAD:
            raise ConnectionError("Spoolman stopped answering")
        if now - sent >= WS_KEEP:
            sock.sendall(_ws_frame(1, b"ping"))
            sent = now
        frame = _ws_read(sock)
        if frame is None:
            continue
        heard = time.monotonic()
        final, opcode, data = frame
        if opcode == 9:
            sock.sendall(_ws_frame(10, data))
        elif opcode == 8:
            sock.sendall(_ws_frame(8, data[:2]))
            return
        elif opcode in (0, 1, 2):
            parts = [data] if opcode else parts + [data]
            if sum(map(len, parts)) > WS_MAX:
                raise ConnectionError("Spoolman sent a message too large")
            if final:
                text, parts = b"".join(parts), []
                # Spooler's own write comes back as an event: the page already has its result (and reads again after it).
                if _ws_change(text) and time.monotonic() - _core._own_write["at"] > _core.ECHO_SECS:
                    _core._spool_cache["time"] = float("-inf")
                    due = due or time.monotonic() + WS_DEBOUNCE


def _ws_session(url: str, stop: threading.Event) -> None:
    parts = urllib.parse.urlsplit(url)
    secure = parts.scheme == "wss"
    with socket.create_connection((parts.hostname, parts.port or (443 if secure else 80)), timeout=8) as raw:
        sock = ssl.create_default_context().wrap_socket(raw, server_hostname=parts.hostname) if secure else raw
        with sock:
            _ws_handshake(sock, url)
            _core._report(WS_KEY, None)
            sock.settimeout(1.0)
            _ws_listen(sock, stop)


def _ws_run(url: str, stop: threading.Event) -> None:
    """Keep the socket open until stop, reconnecting with backoff; each failure is logged once."""
    fails = 0
    while not stop.is_set():
        start = time.monotonic()
        try:
            _ws_session(url, stop)
        except Exception as exc:
            _core._report(WS_KEY, str(exc) or type(exc).__name__)
        fails = 0 if time.monotonic() - start > WS_DEAD else fails + 1
        stop.wait(WS_RETRY[min(fails, len(WS_RETRY) - 1)])


def ws_sync(post) -> None:
    """Match the live-updates socket to the settings; post tells the open page about changes.
    None stops it (the window closed). Called on the UI thread with every refresh."""
    if post is not None and _live.get("stopped"):
        return   # the plugin is unloading
    _ws["post"] = post
    url = ws_url(_core.get_settings().get("spoolman_url")) if post is not None and _sources.source() == "spoolman" else ""
    if url == _ws["url"]:
        return
    if _ws["stop"] is not None:
        _ws["stop"].set()
    _ws.update(url=url, stop=None)
    if url:
        stop = threading.Event()
        _ws["stop"] = stop
        _filament_profiles.spawn(_ws_run, url, stop)


def _int(value: object, default: int = -1) -> int:
    try:
        return int(str(value))
    except ValueError:
        return default


def vir_ext(slots: object) -> dict | None:
    """The external spool in a Bambu report's print.vir_slot (newer firmware, e.g. the A2L, sends it instead
    of vt_tray): the entry with id 254, or 255 on a dual-nozzle printer. None when it has neither."""
    # ponytail: one external slot; a dual-nozzle printer's second holder (255) shows only without a 254.
    found = {_int(s.get("id")): s for s in slots if isinstance(s, dict)} if isinstance(slots, list) else {}
    return found.get(254) or found.get(255)


# A spool linked by hand to a Bambu tray (Assign spool on a Live Link printer): its Spoolman location "<printer> A<n>",
# n being the printer's tray number + 1 (AMS unit * 4 + slot, an AMS HT's unit id, 254 the external spool).
BAMBU_LINK = "A"


def bambu_linked(spools: list[dict], name: str, key: int) -> dict | None:
    """The spool linked by hand to tray key of the Bambu printer called name, else None."""
    return _moonraker.spool_at_slot(spools, (name,), BAMBU_LINK, key + 1) if 0 <= key <= 254 else None


def _bambu_tray(tray: dict, key: int, name: str, spools: list[dict] | None, single: bool = False) -> dict:
    """A Bambu tray with the spool it holds: the one its RFID tag names (linked "rfid"), else the one linked
    to it by hand (linked "spooler"). spools None: not a Bambu printer, the tray as reported. single: the
    printer's one slot (a Flashforge with one nozzle), which shows its linked spool also while it reads empty."""
    if spools is None or not (tray or single):
        return tray
    found = _netprinters.match_spool(tray, spools) if tray else None
    if found is not None:
        return dict(tray, spool_id=found["id"], linked="rfid")
    found = bambu_linked(spools, name, key)
    return _linked_tray(tray, found, single) if found is not None else tray


def _linked_tray(tray: dict, spool: dict, single: bool = False) -> dict:
    """A Bambu tray linked by hand: the spool's own colour, material and name over what the printer's tray reads
    (it still reports the spool loaded before), as Kobra Control's and Elegoo's linked slots show (#226). What the
    spool's filament doesn't say stays the printer's: no colour is never drawn white. A copy: the report is kept.
    An empty tray stays empty (as booking reads it): a link left over from an unloaded spool paints nothing. Not
    on a printer's single slot, whose filament type may just not be set on the printer (#240)."""
    if not (single or tray.get("tray_type") or tray.get("tray_color")):
        return dict(tray, spool_id=spool["id"], linked="spooler")
    filament = spool.get("filament") or {}
    multi = (_sources._hex6(c.strip()) for c in str(filament.get("multi_color_hexes") or "").split(","))
    colour = _sources._hex6(filament.get("color_hex")) or next(filter(None, multi), "")
    return dict(tray, spool_id=spool["id"], linked="spooler",
                tray_color=colour + "FF" if colour else tray.get("tray_color", ""),
                tray_type=str(filament.get("material") or tray.get("tray_type") or ""),
                tray_sub_brands=str(filament.get("name") or _rfid._spool_label(spool) or tray.get("tray_sub_brands") or ""))


def live_apply(dev_id: str, name: str, doc: object, link: str = "", full: bool = False, track: bool = True,
               *, card: dict | None = None) -> None:
    """Merge a printer report into the live state. A Bambu report is a delta: units, slots and the
    external spool it doesn't mention stay. full (Moonraker, Anycubic and Elegoo, which report everything
    each time) replaces them, so a unit or lane that is gone, or a switch between the external
    spool and an MMU, shows at once. track=False shows the print without following it for booking or
    history."""
    report = doc.get("print") if isinstance(doc, dict) else None
    if not isinstance(report, dict):
        return
    with _live_lock:
        state = _live["printers"].setdefault(dev_id, {"name": name, "units": {}, "ext": {}, "time": 0.0, "link": link})
        # Readers must see the slot publisher and its trays in the same snapshot.
        if card:
            state.update(card)
        state["time"] = time.time()
        if full:
            state["units"], state["ext"], state["meta"] = {}, {}, {}
        ams = report.get("ams")
        units = ams.get("ams") if isinstance(ams, dict) else None
        for unit in units if isinstance(units, list) else []:   # odd firmware frames: read nothing, keep the link
            if not isinstance(unit, dict) or _int(unit.get("id")) < 0:
                continue
            slots = state["units"].setdefault(_int(unit["id"]), {})
            if unit.get("source"):  # what feeds the unit (Anycubic: ace or holder) and its slot count, per unit
                state.setdefault("meta", {})[_int(unit["id"])] = {
                    "source": str(unit["source"]), "box": _int(unit.get("box")), "size": max(1, _int(unit.get("size"), 4))}
            for tray in unit["tray"] if isinstance(unit.get("tray"), list) else []:
                if not isinstance(tray, dict) or _int(tray.get("id")) < 0:
                    continue
                if set(tray) <= {"id"}:
                    slots.pop(_int(tray["id"]), None)
                else:
                    slots.setdefault(_int(tray["id"]), {}).update(tray)
        ext = report.get("vt_tray")
        ext = ext if isinstance(ext, dict) else vir_ext(report.get("vir_slot"))
        if isinstance(ext, dict):
            if set(ext) <= {"id"}:
                state["ext"].clear()
            else:
                state["ext"].update(ext)
        job = {k: report[k] for k in ("gcode_state", "mc_percent", "subtask_name", "gcode_file", "mc_filament_mm") + _rfid.JOB_KEYS
               if k in report}
        prog = state.setdefault("prog", {})
        was = str(prog.get("gcode_state") or "").upper()
        if full and "u1" in doc:  # Moonraker polls are snapshots, unlike Bambu deltas.
            for field in ("tray_now", "layer_num", "total_layer_num"):
                prog.pop(field, None)
        prog.update({k: report[k] for k in PROG_KEYS if k in report})
        if isinstance(ams, dict) and "tray_now" in ams:
            prog["tray_now"] = ams["tray_now"]
        dev = report.get("device")
        ex = dev.get("extruder") if isinstance(dev, dict) else None
        if isinstance(ex, dict):
            if "state" in ex:
                prog["ex_now"] = (_int(ex["state"], 0) >> 4) & 0xF
            for e in ex["info"] if isinstance(ex.get("info"), list) else []:
                if isinstance(e, dict) and "snow" in e:
                    prog.setdefault("snow", {})[_int(e.get("id"), 0)] = _int(e["snow"])
        key = tray_key(prog)
        if key != prog.get("key"):
            prog["key"] = key
            _core.log.info("Active tray: %s (tray_now %s, extruder %s, snow %s)", key, prog.get("tray_now"),
                     prog.get("ex_now"), prog.get("snow"))
        events = _rfid._note_heads(dev_id, state, state.get("run"), prog)
        heads = full and doc.get("u1")
        if not heads:
            events += _rfid._note_tray(dev_id, state)
        if "gcode_state" in report:
            gs = str(report["gcode_state"]).upper()
            if gs in ("FINISH", "FAILED"):
                if was in _rfid.LIVE_STATES:
                    prog["end"] = time.time()
            else:
                prog.pop("end", None)
        if job and track:
            state.setdefault("job", {}).update(job)
            events += _rfid.usage_track(dev_id, state, "gcode_state" in report)
            if heads and job.get("gcode_state") == "RUNNING" and job.get("gcode_file"):
                # A full poll may start a new file. Attribute its head only after identifying the run.
                changes = _rfid._note_tray(dev_id, state, heads=True)
                if changes:
                    # Keep the start snapshot current. A later save could clobber fetched metadata.
                    for kind, _, snapshot in reversed(events):
                        if kind in ("start", "save") and snapshot["id"] == state["run"]["id"]:
                            snapshot.update(state["run"])
                            break
                    else:
                        events += changes
    for event in events:
        _rfid.usage_event(*event)


def _live_tray(slot: int, tray: dict) -> dict:
    kind = str(tray.get("tray_type") or "").strip()
    colour = _sources._hex6(tray.get("tray_color"))
    remain = tray.get("remain")
    uid = str(tray.get("tray_uuid") or tray.get("tag_uid") or "")
    return {
        "slot": slot,
        "empty": not kind and not colour,
        "type": kind,
        "name": str(tray.get("tray_sub_brands") or kind).strip(),
        "colour": colour,
        "remain": remain if isinstance(remain, (int, float)) and 0 <= remain <= 100 else None,
        "rfid": bool(uid.strip("0")),
        "spool": tray.get("spool_id"),
        "profile": tray.get("profile") or "",
        "linked": tray.get("linked") or "",
    }


PROG_KEYS = ("gcode_state", "mc_percent", "mc_remaining_time", "layer_num", "total_layer_num",
             "subtask_name", "gcode_file", "stg_cur", "gcode_start_time")
STAGES = {
    1: "Auto Bed Levelling", 2: "Heating Bed", 3: "Sweeping XY Mech Mode", 4: "Changing Filament",
    5: "Paused", 6: "Paused: Filament Runout", 7: "Heating Nozzle", 8: "Calibrating Extrusion",
    9: "Scanning Bed Surface", 10: "Inspecting First Layer", 11: "Identifying Build Plate",
    12: "Calibrating Micro Lidar", 13: "Homing Toolhead", 14: "Cleaning Nozzle Tip",
    15: "Checking Extruder Temperature", 16: "Paused by User", 17: "Paused: Front Cover Removed",
    18: "Calibrating Micro Lidar", 19: "Calibrating Extrusion Flow", 20: "Paused: Nozzle Temperature Fault",
    21: "Paused: Bed Temperature Fault", 22: "Unloading Filament", 23: "Paused: Skipped Step",
    24: "Loading Filament", 25: "Calibrating Motor Noise", 26: "Paused: AMS Lost",
    27: "Paused: Heat Break Fan", 28: "Paused: Chamber Temperature Fault", 29: "Cooling Chamber",
    30: "Paused by G-code", 31: "Motor Noise Showoff", 32: "Paused: Nozzle Covered",
    33: "Paused: Cutter Error", 34: "Paused: First Layer Error", 35: "Paused: Nozzle Clog",
}


def stage_text(code: object) -> str | None:
    """A Bambu print stage (stg_cur) in the page's language; None for a code Spooler doesn't know."""
    stage = STAGES.get(_int(code))
    return _i18n.tr(stage) if stage else None


def tray_key(p: dict) -> int:
    """Printer tray number feeding now: AMS unit*4+slot, AMS HT unit id, 254 external, -1 none.

    H2 printers report it per extruder as snow = ams_id << 8 | slot; others only have tray_now.
    """
    snow = p.get("snow") or {}
    if snow:
        n = snow.get(p.get("ex_now", 0), snow[min(snow)] if len(snow) == 1 else -1)
        unit, slot = n >> 8, n & 0xFF
        if n < 0 or unit == 255:
            return -1
        return 254 if unit == 254 else unit if unit >= 128 else unit * 4 + slot
    t = _int(p.get("tray_now"))
    return t if 0 <= t <= 254 else -1


def _live_prog(state: dict) -> dict | None:
    p = state.get("prog") or {}
    gs = str(p.get("gcode_state") or "").upper()
    if not gs:
        return None
    def num(key: str) -> int | None:
        value = _int(p.get(key))
        return value if value >= 0 else None

    tray = None
    t = tray_key(p)
    if 0 <= t < 128 and state.get("heads"):   # toolheads are one unit with up to MOON_TOOLS slots
        tray = {"unit": 0, "slot": t}
    elif 0 <= t < 128:
        tray = {"unit": t // 4, "slot": t % 4}
    elif 128 <= t < 254:
        tray = {"unit": t, "slot": 0}
    elif t == 254:
        tray = {"unit": "ext", "slot": 0}
    name = str(p.get("subtask_name") or "").strip() or Path(str(p.get("gcode_file") or "")).name
    start, end = num("gcode_start_time"), p.get("end")
    return {"state": gs, "pct": num("mc_percent"), "left": num("mc_remaining_time"), "layer": num("layer_num"),
            "layers": num("total_layer_num"), "name": name[:80], "stage": stage_text(p.get("stg_cur")),
            "tray": tray, "took": round((end - start) / 60) if end and start and end > start else None,
            "end": end}


def live_snapshot() -> dict:
    here = _core.current_spools() if _sources.source() == "spoolman" else None   # read once, before the lock
    with _live_lock:
        printers = []
        for dev_id, state in _live["printers"].items():
            units = []
            # ponytail: matches every tray against every spool per snapshot; index tags and locations if stock gets large.
            spools = here if state.get("bind") == BAMBU_LINK else None
            single = bool(state.get("single"))
            for unit_id in sorted(state["units"]):
                slots = state["units"][unit_id]
                # Toolheads (U1, network printers) are one unit with as many slots as the printer has.
                size = 1 if unit_id >= 128 else (state.get("head_count") or max(4, max(slots, default=-1) + 1)
                                                 if state.get("heads") else 4)
                meta = state.get("meta", {}).get(unit_id) or {}
                size = meta.get("size", size)
                units.append({"id": unit_id, "kind": "ht" if unit_id >= 128 else "ams", **meta,
                              "trays": [_live_tray(i, _bambu_tray(slots.get(i, {}), unit_id if unit_id >= 128 else unit_id * 4 + i,
                                                                   state["name"], spools, single)) for i in range(size)]})
            ext = _live_tray(0, _bambu_tray(state["ext"], 254, state["name"], spools)) if state["ext"] else None
            printers.append({"id": dev_id, "link": state.get("link", ""), "name": state["name"], "age": round(time.time() - state["time"]),
                             "units": units, "ext": ext, "job": _live_prog(state),
                             "heads": bool(state.get("heads")), "unit_label": state.get("unit_label", ""),
                             "spool_set": bool(state.get("spool_set")), "hh": bool(state.get("hh")), "single": single,
                             "bind": state.get("bind") or "", "via": state.get("via") or "",
                             **{k: True for k in ("boxes_reported", "manual_holder") if state.get("via") == "kobracontrol" and state.get(k)}})
        return {"links": {**_live["links"], **{pid: "cert" for pid in list(_cert_refused)}}, "printers": printers}


CODES_FILE = _core.DATA_DIR / "printer_codes.json"
_codes_lock = _core.SharedLock(lambda: CODES_FILE)


def _code_key(pid: str) -> str:
    return f"{_sources.source()}:{pid}"


def read_codes(strict: bool = False) -> dict:
    """The saved access codes and keys. strict, for a writer: a file that is there but can't be read raises OSError,
    so the other printers' codes are never written over."""
    try:
        data = _filament_profiles.read_json_kept(CODES_FILE, mode=0o600)
    except FileNotFoundError:
        return {}
    except ValueError:
        return {}
    except OSError:
        if strict:
            raise
        _core.log.exception("Could not read %s", CODES_FILE)
        return {}
    return {str(k): str(v) for k, v in data.items()} if isinstance(data, dict) else {}


# ---- Printer certificates: trust on first use ---------------------------------------------------------------------
# Bambu (MQTT, FTPS) and Anycubic printers have self-signed certificates no CA can vouch for. The first one a printer
# shows is kept (its SHA-256, per printer and port); a later connection showing another is refused before the access
# code or anything else is sent. "Printer replaced - trust new certificate" on its card forgets the kept one.

PINS_FILE = _core.DATA_DIR / "printer_pins.json"
_pins_lock = _core.SharedLock(lambda: PINS_FILE)
_session_pins: dict = {}   # (printer, port) -> certificate trusted while the pins file couldn't be written
CERT_TEXT = ("the printer's certificate is not the one Spooler trusted when it first connected; if you replaced the "
             "printer, choose Printer replaced - trust new certificate on its card")


class CertChanged(ssl.SSLError):
    """The printer showed another certificate than the one trusted on first use."""


def _read_pins() -> dict:
    """The kept certificates; empty when there are none. A file there but unreadable raises OSError: never a guess."""
    try:
        data = _filament_profiles.read_json_kept(PINS_FILE)
    except FileNotFoundError:
        return {}
    except ValueError:   # damaged with no good copy (kept aside): trusted again on next use
        return {}
    return data if isinstance(data, dict) else {}


def check_pin(pid: str, port: int, sock) -> None:
    """Called right after the TLS handshake, before anything is sent. Raises CertChanged for another certificate
    than the kept one, OSError or LockBusy when the kept ones can't be read or saved. Only a real TLS socket is
    checked (test fakes are not)."""
    if not isinstance(sock, ssl.SSLSocket):
        return
    der = sock.getpeercert(binary_form=True)
    if not der:
        raise CertChanged("the printer showed no certificate")
    seen, key = hashlib.sha256(der).hexdigest(), str(port)
    kept = _session_pins.get((pid, key))
    if kept is None:
        with _pins_lock:
            pins = _read_pins()
            mine = pins.get(pid) if isinstance(pins.get(pid), dict) else {}
            kept = mine.get(key)
            if kept is None:
                kept = seen
                try:
                    _filament_profiles._write_json(PINS_FILE, {**pins, pid: {**mine, key: seen}}, keep=True)
                    _core.log.info("Trusted a printer's certificate on first use (port %s)", port)
                except OSError as exc:   # a full or read-only folder: kept for this session, written next time
                    _core.log.warning("Trusted a printer's certificate for this session only: %s", exc)
                    _session_pins[(pid, key)] = seen
    if kept != seen:
        raise CertChanged(CERT_TEXT)


def forget_pin(pid: str) -> None:
    """The printer was replaced: its next connection is trusted on first use again. Raises OSError or LockBusy."""
    for kept in [k for k in _session_pins if k[0] == pid]:
        _session_pins.pop(kept, None)
    with _pins_lock:
        pins = _read_pins()
        if pid in pins:
            _filament_profiles._write_json(PINS_FILE, {k: v for k, v in pins.items() if k != pid}, keep=True)


def trust_printer(pid: object) -> None:
    """Printer replaced - trust new certificate: forget its kept certificates and connect again now."""
    pid = str(pid or "")[:64]
    try:
        forget_pin(pid)
    except (_core.LockBusy, OSError) as exc:
        _core.log.warning("Could not forget a printer's certificate: %s", exc)
        return
    _core.log.info("A printer's certificate will be trusted again on its next connection")
    _live["links"].pop(pid, None)
    recheck_links()
    _local_sync()


def write_codes(codes: dict) -> None:
    try:
        _filament_profiles._write_json(CODES_FILE, codes, mode=0o600, keep=True)
    except OSError:
        _core.log.exception("Could not write %s", CODES_FILE)


def save_printer_code(pid: object, code: object) -> None:
    """Store a printer access code privately; never sent back to the page."""
    pid = str(pid or "")[:32]
    if pid not in {p["id"] for p in _printers.printers_cfg()}:
        return
    try:
        with _codes_lock:   # another OrcaSlicer window may save a code at the same time
            _save_code(pid, code)
    except _core.LockBusy:
        _core.log.warning("Printer access code not saved: another OrcaSlicer window was saving codes")
    except OSError as exc:
        _core.log.warning("Printer access code not saved: %s could not be read (%s)", CODES_FILE.name, exc)


def _save_code(pid: str, code: object) -> None:
    codes = read_codes(strict=True)
    kind = next((p.get("type") or p.get("kind") for p in _printers.printers_cfg() if p["id"] == pid), "bambu")
    # A Bambu access code is 8 characters; a PrusaLink password, an OctoPrint or a Moonraker API key is longer.
    code = str(code or "").strip()[:128] if kind in _printers.NET_KINDS else \
        re.sub(r"\s", "", str(code or ""))[:_moonraker.KEY_MAX if kind == "moonraker" else 32]
    if code:
        codes[_code_key(pid)] = code
    else:
        codes.pop(_code_key(pid), None)
    write_codes(codes)


def prune_codes() -> None:
    try:
        with _codes_lock:   # a code another window saves meanwhile must not be written back out
            _prune_codes()
    except _core.LockBusy:
        _core.log.info("Printer codes not pruned: another OrcaSlicer window was saving codes")
    except OSError as exc:   # the codes or the saved printers unreadable: no code is taken on a guess
        _core.log.warning("Printer codes not pruned: %s", exc)


def _prune_codes() -> None:
    _core.settings_readable()   # raises when the saved printers can't be read: they'd all look removed
    mine = {_code_key(p["id"]) for p in _printers.printers_cfg() if p.get("ip")}
    codes = read_codes(strict=True)
    source = f"{_sources.source()}:"
    # Until OrcaSlicer's presets are read, the printers found on them aren't listed: their codes stay.
    unread = () if _moonraker._presets_read["done"] else (source + "auto-",)
    kept = {k: v for k, v in codes.items() if not k.startswith(source) or k in mine or k.startswith(unread)}
    if kept != codes:
        write_codes(kept)


class AuthError(Exception):
    pass


class TopicError(Exception):
    pass


PUSHALL = '{"pushing": {"sequence_id": "0", "command": "pushall"}}'


def _mqtt_run(sock, user: str, password: str, topics: list[str], push: list[tuple[str, str]], on_report, keep,
              client_id: str = "", tick=None) -> None:
    """One MQTT session: connect, subscribe, request status, feed reports to on_report. tick, called after
    each read (at least every 5 s), returns further messages to publish."""
    sock.settimeout(5)
    sock.sendall(_mqtt_connect(user, password, client_id))
    packet = _mqtt_read(sock)
    if not packet or packet[0] >> 4 != 2 or len(packet[1]) < 2:
        raise ConnectionError("The printer didn't accept the live connection")
    if packet[1][1] in (4, 5):
        raise AuthError("Wrong access code")
    if packet[1][1] != 0:
        raise ConnectionError("The live connection was refused")
    for number, topic in enumerate(topics, 1):
        sock.sendall(_mqtt_subscribe(topic, number))
    for topic, payload in push:
        sock.sendall(_mqtt_publish(topic, payload))
    ping = heard = mark = time.monotonic()
    wall = time.time()
    while keep():
        packet = _mqtt_read(sock, keep)
        now, clock = time.monotonic(), time.time()
        if (clock - wall) - (now - mark) > LIVE_JUMP:
            raise ConnectionError("The computer woke from sleep")
        mark, wall = now, clock
        if packet:
            heard = now
        elif now - heard > LIVE_DEAD:
            raise ConnectionError("The printer stopped answering")
        if packet and packet[0] >> 4 == 9 and 128 in packet[1][2:]:
            raise TopicError("The printer refused the status topic")
        message = _mqtt_message(packet) if packet and packet[0] >> 4 == 3 else None
        if message:
            topic, payload = message
            dev_id = topic.split("/")[1] if topic.count("/") >= 2 else ""
            try:
                doc = json.loads(payload)
            except ValueError:
                continue
            for reply_topic, payload in on_report(dev_id, doc) or []:
                sock.sendall(_mqtt_publish(reply_topic, payload))
        for topic, payload in (tick() if tick else []):
            sock.sendall(_mqtt_publish(topic, payload))
        if time.monotonic() - ping > LIVE_PING:
            sock.sendall(b"\xc0\x00")
            ping = time.monotonic()


def _live_active() -> bool:
    return time.monotonic() - _live["seen"] < LIVE_IDLE or _live["keep"]


def _cert_serial(sock) -> str:
    """Serial from the printer certificate's subject CN."""
    found = ""
    for part in (sock.getpeercert(binary_form=True) or b"").split(b"\x06\x03\x55\x04\x03")[1:]:
        if len(part) > 2 and part[1] < 128:
            val = part[2:2 + part[1]].decode("ascii", "ignore")
            if re.fullmatch(r"[A-Za-z0-9]{8,32}", val):
                found = val
    return found


def _local_session(pid: str, link: dict, stop: threading.Event) -> None:
    context = ssl.create_default_context()
    context.check_hostname = False
    context.verify_mode = ssl.CERT_NONE
    with socket.create_connection((link["ip"], LOCAL_PORT), timeout=8) as raw:
        with context.wrap_socket(raw, server_hostname=link["ip"]) as sock:
            check_pin(pid, LOCAL_PORT, sock)   # before the access code goes out
            serial = link["serial"]
            if not serial:
                try:
                    serial = _cert_serial(sock)
                except (OSError, ValueError):
                    serial = ""
                _core.log.info("Printer serial %s", "read from its certificate" if serial else "not found, listening for any")
            topics = [f"device/{serial or '+'}/report"]
            push = [(f"device/{serial}/request", PUSHALL)] if serial else []
            asked: set[str] = set()

            def on_report(dev_id: str, doc: object):
                if stop.is_set():
                    return None  # the printer was removed (or its link restarted) while this report was on its way
                _live["links"][pid] = "live"
                live_apply(pid, link["name"], doc, link=pid)
                with _live_lock:
                    if stop.is_set():   # removed while this report was applied: don't leave its state behind
                        drop_stopped(pid, stop)
                        return None
                    if pid in _live["printers"]:
                        _live["printers"][pid]["bind"] = BAMBU_LINK   # its slots take a spool by hand (slot_bind)
                if not serial and dev_id and dev_id not in asked:
                    asked.add(dev_id)
                    return [(f"device/{dev_id}/request", PUSHALL)]
                return None

            _live["links"][pid] = "waiting"
            with _live_lock:
                if pid in _live["printers"]:
                    _live["printers"][pid]["fresh"] = True
            _core.log.info("Live link to a printer on the local network connected")
            _mqtt_run(sock, "bblp", link["code"], topics, push, on_report,
                      lambda: _live_active() and not stop.is_set())


def drop_stopped(pid: str, stop: threading.Event) -> None:
    """Under _live_lock, a stopped link's poll ending: drop the printer's live state it may have just written back,
    unless a newer link for the printer has taken over (an edit restarted it), whose state it is now."""
    entry = _local.get(pid)
    if entry is None or entry["stop"] is stop:
        _live["printers"].pop(pid, None)


def _link_done(pid: str, stop: threading.Event) -> None:
    """A link thread ending: drop its status unless a newer thread for the printer has taken over
    (_local_sync restarted the link with a new stop event), whose status it would hide."""
    entry = _local.get(pid)
    if entry is None or entry["stop"] is stop:
        _live["links"].pop(pid, None)


def _local_run(pid: str, link: dict, stop: threading.Event) -> None:
    fails = 0
    while _live_active() and not stop.is_set():
        _live["links"][pid] = "connecting"
        start = time.monotonic()
        try:
            _local_session(pid, link, stop)
        except AuthError:
            _live["links"][pid] = "auth"
            _core.log.warning("A printer refused the access code")
            return
        except TopicError:
            _live["links"][pid] = "serial"
            _core.log.warning("A printer refused the status topic")
            return
        except CertChanged as exc:   # not retried: the card asks the user (Printer replaced - trust new certificate)
            _live["links"][pid] = "cert"
            _core.log.warning("Live link to a printer refused: %s", exc)
            return
        except Exception as exc:
            fails = 0 if time.monotonic() - start > LIVE_DEAD else fails + 1
            _live["links"][pid] = "unreachable" if fails else "connecting"
            # Once per cause, not every retry: a printer switched off all day would fill the log. A session that ran
            # long enough to count as up was a recovery: said first, so its own end is logged again.
            if not fails:
                _core._report(f"Live link to printer {pid}", None)
            _core._report(f"Live link to printer {pid}", f"stopped: {exc}")
            stop.wait(LIVE_RETRY[min(fails, len(LIVE_RETRY) - 1)])
    _link_done(pid, stop)


_local_lock = threading.Lock()


def _local_sync() -> bool:
    """Match the local connections to the saved printers. Called from the UI thread and from workers at
    once; the lock keeps two callers from each starting a connection to the same printer (two Bambu MQTT
    sessions with one access code knock each other off)."""
    with _local_lock:
        if _live.get("stopped"):   # the plugin is unloading: no link starts after stop_workers
            return False
        return _local_sync_locked()


def same_link(a: dict | None, b: dict | None) -> bool:
    """Whether two link settings differ at most in the printer's name."""
    def bare(link):
        return {k: v for k, v in link.items() if k != "name"} if isinstance(link, dict) else None
    return a is not None and bare(a) == bare(b)


def _local_sync_locked() -> bool:
    try:
        codes = read_codes(strict=True)
    except OSError:   # there but not readable now (another window replacing it): no link is stopped for that
        return bool(_local)
    wanted = {}
    configured = _printers.printers_cfg()
    for printer in configured:
        code = codes.get(_code_key(printer["id"]))
        if printer.get("kind") == "moonraker":
            # A code is saved only for a printer found to need one (Centauri Carbon 2).
            wanted[printer["id"]] = {"ip": printer["ip"], "name": printer["name"], "kind": "moonraker",
                                     **({"code": code} if code else {})}
            continue
        if printer.get("type") == "flashforge":
            # The serial number and check code both go in every request: without either the printer answers nothing.
            if printer.get("ip") and printer.get("serial") and code:
                wanted[printer["id"]] = {"kind": "flashforge", "ip": printer["ip"], "serial": printer["serial"],
                                         "code": code, "name": printer["name"]}
            continue
        if printer.get("type") in _printers.NET_KINDS:
            if printer.get("ip") and code:
                wanted[printer["id"]] = {"kind": printer["type"], "ip": printer["ip"], "user": printer.get("user", ""),
                                         "code": code, "name": printer["name"]}
            continue
        if printer.get("ip") and code:
            wanted[printer["id"]] = {"ip": printer["ip"], "serial": printer["serial"], "code": code,
                                     "name": printer["name"]}
    for pid in list(_local):
        entry = _local[pid]
        if same_link(wanted.get(pid), entry["link"]) and wanted[pid]["name"] != entry["link"]["name"]:
            # Renamed only: keep the link (a restart would lose a running print's booking state), new name.
            entry["link"]["name"] = wanted[pid]["name"]
            with _live_lock:
                if pid in _live["printers"]:
                    _live["printers"][pid]["name"] = wanted[pid]["name"]
        if wanted.get(pid) != entry["link"]:
            entry["stop"].set()
            if pid not in wanted and entry["link"].get("kind") == "moonraker":
                _moonraker.forget_key(entry["link"].get("ip"))
            del _local[pid]
            _live["links"].pop(pid, None)
            _cert_refused.discard(pid)   # removed or its address changed: a refusal there no longer applies
            _anycubic._elegoo._cc_canvas.pop(pid, None)   # nor what an earlier CANVAS command got (SPL-060)
            with _live_lock:
                state = _live["printers"].pop(pid, None) or {}
            if pid not in {p["id"] for p in configured} and _sources.source() == "spoolman":
                # Removed, not just edited: a print it was running is finished as unknown, to book by hand.
                record = pid.startswith("auto-") and not state.get("book_ok")
                _filament_profiles.spawn(_rfid.usage_orphan, pid, entry["link"]["name"], record)
    # Set before any link starts (a new thread checks it at once). Keep the links up while the tab is closed when a print on them may be booked: Bambu and network
    # printers, and Klipper printers once a poll showed Spooler may book them (see usage_track).
    booking = any(link.get("kind") != "moonraker" or (_live["printers"].get(pid) or {}).get("book_ok")
                  for pid, link in wanted.items())
    _live["keep"] = booking and _netprinters.usage_mode() != "off" and _sources.source() == "spoolman"
    for pid, link in wanted.items():
        entry = _local.get(pid)
        if entry and (entry["thread"].is_alive()
                      or _live["links"].get(pid) in ("auth", "serial", "elegoo_code", "elegoo_auth", "cert")):
            continue
        stop = threading.Event()
        run = {"moonraker": _anycubic._moon_run, "prusalink": _netprinters._net_run, "octoprint": _netprinters._net_run,
               "flashforge": _flashforge._ff_run}.get(link.get("kind"), _local_run)
        thread = threading.Thread(target=run, args=(pid, link, stop), daemon=True)
        _local[pid] = {"link": link, "stop": stop, "thread": thread}
        thread.start()
    return bool(wanted)


def stop_workers() -> None:
    """Stop every thread Spooler started for live links and the Spoolman socket (plugin unload).
    Only Spooler's own: each loop ends at its stop event, and nothing posts to a page after."""
    with _local_lock:   # a _local_sync on a worker finishes first, and none starts a link after
        _live.update(keep=False, seen=0.0, stopped=True)
        for pid in list(_local):
            entry = _local.pop(pid, None)
            if entry:
                entry["stop"].set()
    ws_sync(None)


def resume_workers() -> None:
    """Plugin load: links may start again (a reload in the same OrcaSlicer session keeps this module)."""
    _live["stopped"] = False


def recheck_links() -> None:
    """The Refresh button: printers waiting for a login or not recognised are asked again now (#175). A printer refused
    for its certificate is tried again too (trusted in another window, say): a changed one is refused again at once."""
    _live["recheck"] = _live.get("recheck", 0) + 1
    _cert_refused.clear()
    # A Centauri Carbon whose CANVAS reply was lost (or a CANVAS plugged in since): asked once more, still only while
    # the printer is idle (owner, SPL-060).
    for pid in [pid for pid, answered in list(_anycubic._elegoo._cc_canvas.items()) if answered is False]:
        _anycubic._elegoo._cc_canvas.pop(pid, None)
    # A code or serial refused: the cause may have been on the printer (LAN mode switched on, a reboot); one more
    # try with the same values, refused again at once if they are wrong.
    for pid in [pid for pid, state in list(_live["links"].items()) if state in ("cert", "auth", "serial")]:
        _live["links"].pop(pid, None)


def live_poll() -> dict:
    """Keep live links alive while the Printer tab is open; never blocks."""
    _live["seen"] = time.monotonic()
    _local_sync()
    return live_snapshot()


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import anycubic as _anycubic  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import flashforge as _flashforge  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import netprinters as _netprinters  # noqa: E402
from . import printers as _printers  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
