# Spooler - Spoolman inventory for OrcaSlicer
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Receive U1 Control's confirmed toolhead weights. A receipt can update history, never inventory."""

import hashlib
import json
import re

MAX_PRINTS = 200
MAX_BYTES = 1024 * 1024


def _digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8", "replace")).hexdigest()


def job_key(dev_id: str, job: dict) -> str:
    """Same printer address and printer path as U1 Control. A display name alone never identifies a job."""
    link = (_live_updates._local.get(dev_id) or {}).get("link") or {}
    host = _peers.origin_key(link.get("ip"))
    path = str(job.get("file") or "").replace("\\", "/").strip().strip("/").lower().removeprefix("gcodes/")
    return _digest(host + "\0" + path) if host and path else ""


def _number(n: object) -> bool:
    return type(n) in (int, float) and 0 < n < 1e12


def _entry(rec: object, origin: str, server: str) -> dict | None:
    if not isinstance(rec, dict) or rec.get("server") != server:
        return None
    for key, size in (("id", 32), ("job_key", 64)):
        if not isinstance(rec.get(key), str) or len(rec[key]) != size or not re.fullmatch("[a-f0-9]+", rec[key]):
            return None
    start, end, slots = rec.get("started_at"), rec.get("finished_at"), rec.get("slots")
    if not _number(start) or not _number(end) or start > end or not isinstance(slots, list) or not 1 <= len(slots) <= 4:
        return None
    rows, heads = [], set()
    for slot in slots:
        if not isinstance(slot, dict):
            return None
        head, sid, grams = slot.get("head"), slot.get("spool"), slot.get("grams")
        if type(head) is not int or not 0 <= head < 4 or head in heads or type(sid) is not int or sid <= 0 or not _number(grams):
            return None
        heads.add(head)
        rows.append({"spool": sid, "grams": grams, "state": "booked"})
    text = lambda s: " ".join(s.split())[:80] if isinstance(s, str) else ""  # noqa: E731
    return {"id": "u1-" + rec["id"], "receipt": rec["id"], "u1_key": rec["job_key"], "origin": origin,
            "name": text(rec.get("file")).replace("\\", "/").rsplit("/", 1)[-1], "printer": text(rec.get("printer")) or "U1",
            "start": start, "time": end, "result": "finished", "pct": 100, "rows": rows}


def _same_print(a: dict, b: dict) -> bool:
    """Only overlapping observations of a finished job can match. A quick reprint has its own interval."""
    return bool(a.get("u1_key")) and a["u1_key"] == b.get("u1_key") and _peers.same_origin(a.get("origin"), b.get("origin")) \
        and a.get("result") == b.get("result") == "finished" and _number(a.get("time")) and _number(b.get("time")) \
        and abs(a["time"] - b["time"]) < _rfid.TWIN_SECS \
        and (not _number(a.get("start")) or a["start"] <= b["time"]) \
        and (not _number(b.get("start")) or b["start"] <= a["time"])


def _with_waste(confirmed: list, observed: list) -> list:
    """Keep a measured split only when its spool and weight identify one row in each observation."""
    out = []
    for row in confirmed:
        matches = [r for r in observed if r.get("spool") == row["spool"] and r.get("grams") == row["grams"]]
        if len(matches) == 1 and sum(r["spool"] == row["spool"] for r in confirmed) == 1:
            row = {**row, **{k: matches[0][k] for k in ("ws", "wp") if k in matches[0]}}
        out.append(row)
    return out


def pair_live(entry: dict, hist: list) -> dict:
    """The receipt got here first. Keep its confirmed spools and grams, and attach the live run's identity."""
    if entry.get("u1_key"):
        for old in reversed(hist):
            if old.get("receipt") and not old.get("printer_id") and _same_print(old, entry):
                confirmed = [dict(r, state="booked") for r in old["rows"]]
                return {**entry, "id": old["id"], "receipt": old["receipt"], "time": old["time"],
                        "rows": _with_waste(confirmed, entry["rows"])}
    return entry


def _notes(records: list, origin: str, server: str, by_id: dict) -> list:
    hist = _stats.hist_load(strict=True)
    known = {e["receipt"]: e for e in hist if isinstance(e.get("receipt"), str)}
    live = [e for e in hist if e.get("u1_key") and e.get("printer_id") and not e.get("receipt")]
    notes, seen = [], set()
    for rec in reversed(records[-MAX_PRINTS:]):
        entry = _entry(rec, origin, server)
        if entry is None or entry["receipt"] in seen:
            continue
        seen.add(entry["receipt"])
        old = known.get(entry["receipt"])
        if old:
            if old.get("u1_key") != entry["u1_key"] or not _peers.same_origin(origin, old.get("origin")):
                continue
            # A later retry may add a head, but replaying an older copy cannot remove confirmed deductions.
            prev, rows = old["rows"], entry["rows"]
            if len(prev) > len(rows) or (len(prev) == len(rows) and not any(
                    not r.get("label") and r.get("spool") in by_id for r in prev)):
                continue
        else:
            # The live report arrived first. Replace its estimate in place and claim it once only.
            old = min((e for e in live if _same_print(e, entry)), default=None,
                      key=lambda e: abs(e["time"] - entry["time"]))
            if old:
                live.remove(old)
        if old:
            entry.update(id=old["id"], printer_id=old.get("printer_id"), job=old.get("job"))
            entry["rows"] = _with_waste(entry["rows"], old["rows"])
        notes.append((entry, by_id))
    return notes


def note_u1_prints() -> None:
    """Import on the peer beat. Wait for neither the network nor a booking in another window."""
    root = _filament_profiles._orca_data_dir()
    if not root or _netprinters.usage_mode() == "off":
        return
    path = root / _peers.U1CONTROL / "prints.json"
    try:
        info = path.stat()
        if info.st_size > MAX_BYTES:
            return
        url = _spoolman_sync.current_origin()[0]
        if not url or url == _sources.BAMBU_KEY:
            return
        origin = _spoolman_sync.origin_tag(url)
        key = _peers.origin_key(origin)
        if not key:
            return
        cache = _core._spool_cache.copy()
        spools = cache.get("spools") if cache.get("url") == url else None
        stamp = (info.st_mtime_ns, info.st_size, origin, bool(spools))
        if stamp == _peers._peer.get("u1_prints"):
            return
        with path.open("rb") as f:
            raw = f.read(MAX_BYTES + 1)
        if len(raw) > MAX_BYTES:
            return
        doc = json.loads(raw)
    except (OSError, ValueError, RecursionError):
        return
    if not isinstance(doc, dict) or doc.get("schema") != "u1control-prints" or type(doc.get("version")) is not int \
            or doc["version"] != 1 or not isinstance(doc.get("prints"), list):
        return
    if not _netprinters._usage_lock.acquire(blocking=False):
        return
    try:
        by_id = {s["id"]: s for s in spools or [] if isinstance(s, dict) and type(s.get("id")) is int}
        notes = _notes(doc["prints"], origin, _digest(key), by_id)
        if notes:
            _stats.hist_note_many(notes)
        _peers._peer["u1_prints"] = stamp
    except OSError:
        _core.log.exception("Could not save U1 Control's print history. The next check will retry.")
    finally:
        _netprinters._usage_lock.release()


from . import core as _core  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import netprinters as _netprinters  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
from . import stats as _stats  # noqa: E402
