# Spooler - Spoolman inventory for OrcaSlicer
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Receive U1 Control's confirmed toolhead weights. A receipt can update history, never inventory."""

import hashlib
import json
import re
from collections import Counter
from itertools import islice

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


def _unique_fields(pairs: list) -> dict:
    """Never let the last of two head or identity fields silently win."""
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Repeated receipt field")
    return obj


def _valid_rows(rows: object, *, legacy: bool = False) -> bool:
    """Only an older history can omit heads, and only on every row."""
    if not isinstance(rows, list) or not 1 <= len(rows) <= 4:
        return False
    heads = set()
    for row in rows:
        if not isinstance(row, dict) or type(row.get("spool")) is not int \
                or row["spool"] <= 0 or not _number(row.get("grams")):
            return False
        if legacy and "head" not in row:
            continue
        head = row.get("head")
        if type(head) is not int or not 0 <= head < 4 or head in heads:
            return False
        heads.add(head)
    return not heads or len(heads) == len(rows)


def _entry(rec: object, origin: str, server: str) -> dict | None:
    if not isinstance(rec, dict) or rec.get("server") != server:
        return None
    for key, size in (("id", 32), ("job_key", 64)):
        if not isinstance(rec.get(key), str) or len(rec[key]) != size or not re.fullmatch("[a-f0-9]+", rec[key]):
            return None
    start, end, slots = rec.get("started_at"), rec.get("finished_at"), rec.get("slots")
    if not _number(start) or not _number(end) or start > end or not _valid_rows(slots):
        return None
    rows = [{"head": s["head"], "spool": s["spool"], "grams": s["grams"], "state": "booked"} for s in slots]
    text = lambda s: " ".join(s.split())[:80] if isinstance(s, str) else ""  # noqa: E731
    return {"id": "u1-" + rec["id"], "receipt": rec["id"], "u1_key": rec["job_key"], "origin": origin,
            "name": text(rec.get("file")).replace("\\", "/").rsplit("/", 1)[-1], "printer": text(rec.get("printer")) or "U1",
            "start": start, "time": end, "result": "finished", "pct": 100, "rows": rows}


def _same_job(a: dict, b: dict) -> bool:
    return bool(a.get("u1_key")) and a["u1_key"] == b.get("u1_key") and _peers.same_origin(a.get("origin"), b.get("origin")) \
        and a.get("result") == b.get("result") == "finished"


def _resumed_at(live: dict) -> float | None:
    """Last saved RUNNING sample before a long gap and a terminal report on reopening."""
    job = live.get("job")
    if not isinstance(job, dict) or "u1_active_at" not in job:
        return None
    if live.get("receipt") or not live.get("printer_id") or not job.get("file"):
        return None
    active, start, end = job.get("u1_active_at"), live.get("start"), live.get("time")
    if _number(active) and _number(start) and _number(end) and job.get("observed_end") == end \
            and start <= active and end - active >= _rfid.TWIN_SECS:
        return active
    return None


def _same_print(a: dict, b: dict) -> bool:
    """Adjacent runs can touch at a boundary. Equal finishes include a zero-duration observation."""
    if not _number(a.get("time")) or not _number(b.get("time")):
        return False
    live, receipt = (b, a) if a.get("receipt") else (a, b)
    if (active := _resumed_at(live)) is not None:
        # A closer finish may belong to a reprint while the monitor was closed.
        return bool(receipt.get("receipt")) and _number(receipt.get("start")) and receipt["start"] <= live["start"] \
            and receipt["start"] < active < receipt["time"] and receipt["time"] - live["time"] < _rfid.TWIN_SECS \
            and _same_job(live, receipt)
    if abs(a["time"] - b["time"]) >= _rfid.TWIN_SECS or not _same_job(a, b):
        return False
    if a["time"] == b["time"]:
        return True
    return (not _number(a.get("start")) or a["start"] < b["time"]) \
        and (not _number(b.get("start")) or b["start"] < a["time"])


def _closest(entry: dict, candidates) -> dict | None:
    """Use the mean gap between observed times, finish alone for a missing start. Never break ties by order."""
    best = distance = None
    unique_only = False
    for other in candidates:
        if not _same_print(entry, other):
            continue
        # After a long absence, timing cannot rank competing receipts or competing observations.
        unique_only = unique_only or _resumed_at(entry) is not None or _resumed_at(other) is not None
        if unique_only and distance is not None:
            return None
        gap = abs(entry["time"] - other["time"])
        if _number(entry.get("start")) and _number(other.get("start")):
            gap = (gap + abs(entry["start"] - other["start"])) / 2
        if distance is None or gap < distance:
            best, distance = other, gap
        elif gap == distance:
            best = None
    return best


def _with_waste(confirmed: list, observed: list) -> list:
    """Keep a measured split only when its spool and weight identify one row in each observation."""
    out = []
    for row in confirmed:
        matches = [r for r in observed if r.get("spool") == row["spool"] and r.get("grams") == row["grams"]]
        if len(matches) == 1 and sum(r["spool"] == row["spool"] and r["grams"] == row["grams"] for r in confirmed) == 1:
            row = {**row, **{k: matches[0][k] for k in ("ws", "wp") if k in matches[0]}}
        out.append(row)
    return out


def _confirmed(rows: list) -> list:
    """Keep the original details when another head or the live file arrives at a different price."""
    return [dict(r, state="booked", booking_detail=r if r.get("cost") is not None else None) for r in rows]


def _can_fill(row: dict, by_id: dict) -> bool:
    """An estimate can supply a label while its cost is invalid for the confirmed grams."""
    sp = by_id.get(row["spool"])
    return bool(sp) and row.get("cost") is None and (not row.get("label") or _stats._cost(sp, row["grams"]) is not None)


def _merge_rows(saved: list, received: list, by_id: dict) -> list:
    """After eviction U1 can republish just the late heads. Never revise a confirmed head."""
    if not _valid_rows(saved, legacy=True):
        return []
    extra = {r["head"]: r for r in received}
    kept, changed = [], False
    for row in saved:
        if "head" not in row:
            # A legacy receipt needs complete, unambiguous coverage before it can gain heads.
            matches = [h for h, r in extra.items() if r["spool"] == row["spool"] and r["grams"] == row["grams"]]
            if len(matches) != 1:
                return []
            row = dict(row, head=matches[0])
            changed = True
        current = extra.pop(row["head"], None)
        if current and (current["spool"] != row["spool"] or current["grams"] != row["grams"]):
            return []
        # A head absent from this publication keeps even an unknown price.
        fill = current is not None and _can_fill(row, by_id)
        changed = changed or fill
        kept.append(dict(row, state="booked", booking_detail=None if fill else row))
    return kept + list(extra.values()) if extra or changed else []


def pair_live(entry: dict, hist: list) -> dict:
    """The receipt got here first. Keep its confirmed spools and grams, and attach the live run's identity."""
    if not entry.get("u1_key"):
        return entry
    receipts = [e for e in hist if e.get("receipt") and e.get("id")]
    job = entry.get("job") or {}
    for old in receipts:
        saved = old.get("job")
        if not isinstance(saved, dict) or saved.get("u1_run_id") != entry["id"] or not _same_job(old, entry):
            continue
        # A retry after history was saved but before "done" has nothing left to write.
        # _missed can reuse a path-only run id, so a late retry also needs a printer job id.
        shared = any(job.get(k) not in (None, "", "0") and job[k] == saved.get(k) for k in _rfid.JOB_KEYS)
        if _same_print(old, entry) or (shared and _rfid.same_job(saved, job)):
            return {**old, "rows": []}
    old = _closest(entry, (e for e in receipts if not e.get("printer_id")))
    if not old:
        return entry
    return {**old, "printer_id": entry.get("printer_id"), "job": {**job, "u1_run_id": entry["id"]},
            "rows": _with_waste(_confirmed(old["rows"]), entry["rows"])}


def _entries(records: list, origin: str, server: str, pending: dict) -> dict:
    # Conflicting copies of an id have no authoritative file order.
    entries, valid = {}, set()
    for rec in reversed(records[-MAX_PRINTS:]):
        if isinstance(rec, dict) and isinstance(key := rec.get("id"), str):
            entry = _entry(rec, origin, server)
            if entry:
                valid.add(key)
            entries[key] = entry if key not in entries or entries[key] == entry else None
    # A conflict with a valid copy for this server can veto a pending receipt, never start one.
    return {key: e for key, e in entries.items() if e or (key in valid and key in pending)}


def _combine_heads(old: dict | None, new: dict | None) -> dict | None:
    """Across beats only the same print can gain heads. A conflict stays unresolved until retry."""
    if not old or not new or not _same_job(old, new) or old["start"] != new["start"] or old["time"] != new["time"]:
        return None
    rows = {r["head"]: r for r in old["rows"]}
    for row in new["rows"]:
        head = row["head"]
        if head in rows and rows[head] != row:
            return None
        rows[head] = row
    return {**old, "rows": list(rows.values())}


def _retry_batch(pending: dict, current: dict) -> dict:
    # If we have to defer again, keep missing or changed prints first, then
    # new ones in eviction order. Unchanged copies can still be read again.
    batch, repeated = {}, {}
    for key, old in pending.items():
        if key not in current:
            batch[key] = old
        elif old == current[key]:
            repeated[key] = old
        else:
            batch[key] = _combine_heads(old, current[key])
    batch.update((k, e) for k, e in reversed(current.items()) if k not in pending)
    batch.update(repeated)
    return batch


def _defer(source: tuple, batch: dict) -> None:
    if batch:
        _peers._peer["u1_retry"] = source, dict(islice(batch.items(), MAX_PRINTS))


def _notes(entries: dict, by_id: dict) -> list:
    # The writer replaces by id, even for records the Stats view cannot display.
    raw = _stats.hist_raw(strict=True)
    occupied = Counter(e["id"] for e in raw if isinstance(e, dict) and isinstance(e.get("id"), str))

    def unique_id(item):
        value = item.get("id")
        return isinstance(value, str) and bool(value) and occupied[value] == 1

    known = {}
    for item in raw:
        if isinstance(item, dict) and isinstance(key := item.get("receipt"), str):
            known[key] = item if key not in known else None

    entries = {key: e for key, e in entries.items() if key in known or e["id"] not in occupied}

    # Compare each estimate with the whole batch before assigning it to any receipt.
    new = [e for key, e in entries.items() if key not in known]
    claims = {}
    for live in map(_stats._hist_entry, raw):
        if live and live.get("id") and live.get("u1_key") and live.get("printer_id") and not live.get("receipt"):
            match = _closest(live, new)
            if match:
                claims.setdefault(match["receipt"], []).append(live)

    notes = []
    for key, entry in entries.items():
        if key in known:
            old = known[key]
            if not old or not unique_id(old) or not _same_job(old, entry):
                continue
            if any(not _number(old.get(k)) or old[k] != entry[k] for k in ("start", "time")):
                continue
            rows = _merge_rows(old.get("rows"), entry["rows"], by_id)
            if not rows:
                continue
            entry = {**old, "rows": rows}
        elif old := _closest(entry, claims.get(key, ())):
            if not unique_id(old):
                continue
            entry = dict(entry, id=old["id"], printer_id=old.get("printer_id"), job=old.get("job"),
                         rows=_with_waste(entry["rows"], old["rows"]))
        notes.append((entry, by_id))
    return notes


def _history_stamp() -> tuple | None:
    try:
        info = _stats.HISTORY_FILE.stat()
    except FileNotFoundError:
        return None
    return info.st_ino, info.st_mtime_ns, info.st_size, info.st_ctime_ns


def note_u1_prints() -> None:
    """Import on the peer beat. Wait for neither the network nor a booking in another window."""
    root = _filament_profiles._orca_data_dir()
    peer = _peers._peer
    if not root or _netprinters.usage_mode() == "off":
        peer.pop("u1_retry", None)
        return
    path = root / _peers.U1CONTROL / "prints.json"
    try:
        url, generation = _spoolman_sync.current_origin()
        origin = _spoolman_sync.origin_tag(url)
        key = _peers.origin_key(origin)
        if not url or url == _sources.BAMBU_KEY or not key:
            peer.pop("u1_retry", None)
            return
        source = path, origin, generation
        retry = peer.get("u1_retry")
        if retry and retry[0] != source:
            peer.pop("u1_retry", None)
            retry = None
        info = path.stat()
        if info.st_size > MAX_BYTES:
            return
        cache = _core._spool_cache.copy()
        spools = cache.get("spools") if cache.get("url") == url else None
        by_id = {s["id"]: s for s in spools or [] if isinstance(s, dict) and type(s.get("id")) is int}
        # A refreshed list can supply a missing price without changing a single spool id.
        stamp = (info.st_ino, info.st_mtime_ns, info.st_size, info.st_ctime_ns, source, frozenset(by_id), cache.get("time"))
        if not retry and (stamp, _history_stamp()) == peer.get("u1_prints"):
            return
        with path.open("rb") as f:
            raw = f.read(MAX_BYTES + 1)
        if len(raw) > MAX_BYTES:
            return
        doc = json.loads(raw, object_pairs_hook=_unique_fields)
    except (OSError, ValueError, RecursionError):
        return
    if not isinstance(doc, dict) or doc.get("schema") != "u1control-prints" or type(doc.get("version")) is not int \
            or doc["version"] != 1 or not isinstance(doc.get("prints"), list):
        return
    pending = retry[1] if retry else {}
    current = _entries(doc["prints"], origin, _digest(key), pending)
    batch = _retry_batch(pending, current) if pending else current
    if not _netprinters._usage_lock.acquire(blocking=False):
        _defer(source, batch)
        return
    try:
        peer.pop("u1_retry", None)
        # Match all candidates together against the latest history, then save once.
        entries = {k: e for k, e in batch.items() if e}
        if entries and (notes := _notes(entries, by_id)):
            if _filament_profiles._orca_data_dir() != root or _netprinters.usage_mode() == "off" \
                    or _spoolman_sync.current_origin() != (url, generation):
                return
            _stats.hist_note_many(notes)
        peer["u1_prints"] = stamp, _history_stamp()
    except OSError:
        _defer(source, batch)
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
