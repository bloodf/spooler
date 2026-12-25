# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Usage, print history and the Stats tab."""

import csv
import json
import math
import os
import re
import time

from . import core as _core


def usage_resolve(entry_id: str, slot: object, outcome: object) -> str:
    """The user checked Spoolman for a row whose result was unknown: "applied" or "not_applied"."""
    if outcome not in ("applied", "not_applied"):
        return ""
    # The cached list only (no request while usage.json is locked): the history keeps the spool's name and cost.
    url = _spoolman_sync.current_origin()[0]
    cache = _core._spool_cache
    # Only a unique active spool names or prices a row: a repeated id would pick whichever copy comes last.
    by_id = _peers._history_spools(cache["spools"])[0] if url and cache["url"] == url else {}
    with _netprinters._usage_lock:
        data = _netprinters.usage_load(strict=True)
        entry = next((e for e in data["prints"] if e.get("id") == entry_id), None)
        number = _live_updates._int(slot)
        checks = [r for r in (entry or {}).get("rows") or []
                  if r.get("state") == "unknown" and r.get("slot") == number]
        if len(checks) != 1:   # an older ledger may have two indistinguishable requests
            return _i18n.tr(_netprinters.UNKNOWN_TEXT) if checks else ""
        row = checks[0]
        undo = row.get("op") == "undo"
        applied = outcome == "applied"
        row.update(state=("undone" if applied else "booked") if undo else ("booked" if applied else "open"), error="")
        entry["state"] = _editor._book_state(entry)
        # A row from another Spoolman (or one not noted, as usage_book treats it) keeps its history as it was: the
        # same spool id there may be another spool.
        mine = bool(url) and _spoolman_sync.origin_tag(entry.get("origin")) == _spoolman_sync.origin_tag(url)
        entry["history_pending"] = True
        if not undo and not applied:
            row.pop("booking_detail", None)
        _netprinters.usage_save(data)
        return _editor._finish_history(data, entry, by_id if mine else {})


def usage_action(data: dict) -> dict:
    kind = data.get("type")
    if kind == "usage_mode":
        _core.update_settings({"book_usage": data.get("mode") if data.get("mode") in _netprinters.USAGE_MODES else "ask"})
        _live_updates._local_sync()
    notice, tone = "", "warn"   # "error" only when Spooler had to stop; the rest asks the user to check or retry
    try:
        if kind == "usage_book":
            with _spoolman_sync.pinned_origin():   # checked against the server the booking then writes to
                notice = _i18n.tr(_editor.STALE_LIST) if _editor.stale_list(data) else \
                    _editor.usage_book(str(data.get("run") or ""), data.get("rows"))
        elif kind == "usage_undo":
            spool = data.get("spool")
            if "spool" in data and _editor._pos_int(spool) is None:
                notice = _i18n.tr("No spool chosen.")
            else:
                notice = _editor.usage_undo(str(data.get("run") or ""), spool, data.get("grams"))
        elif kind == "usage_resolve":
            notice = usage_resolve(str(data.get("run") or ""), data.get("slot"), data.get("outcome"))
    except _core.LockBusy:
        notice = _i18n.tr("Another OrcaSlicer window is booking right now. Try again in a moment.")
    except OSError:
        _core.log.exception("Could not write %s", _netprinters.USAGE_FILE)
        tone = "error"
        notice = _i18n.tr("Spooler could not save its booking state ({file}), so it stopped. Rows it "
                    "was sending are marked for you to check in Spoolman.", file=_netprinters.USAGE_FILE.name)
    except _spoolman_sync.NotSent as exc:
        notice, tone = str(exc), "error"
    except Exception:  # noqa: BLE001 - the page waits for this answer: it always gets one
        _core.log.exception("Booking action %s failed", kind)
        notice, tone = _i18n.tr("Spooler could not finish that. Check the spool in Spoolman."), "error"
    return {**_netprinters.usage_state(), "notice": notice, "tone": tone}


HISTORY_FILE = _core.DATA_DIR / "history.json"
CUR_SIGNS = {"GBP": "£", "EUR": "€", "USD": "$"}
PERIODS = {"30": 30, "90": 90, "year": 0, "all": -1}
_cur = {"url": "", "code": "", "time": 0.0, "ok": True, "good": None}


def _history_number(text: str) -> float:
    value = float(text)
    if not math.isfinite(value) or (value == 0 and re.search("[1-9]", text.lower().partition("e")[0])):
        raise ValueError("Unrepresentable history number")
    return value


def _history_fields(pairs: list) -> dict:
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("Duplicate history field")
    return fields


def _read_history_list(path) -> list | None:
    """Only malformed JSON or invalid UTF-8 is damage. Never repair an unknown format or a decoder limit."""
    try:
        value = json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=_history_fields,
                           parse_float=_history_number, parse_constant=_history_number)
    except (json.JSONDecodeError, UnicodeDecodeError):
        return None
    except (ValueError, RecursionError) as exc:
        raise OSError(f"Could not decode {path.name}") from exc
    if not isinstance(value, list):
        raise OSError(f"Unrecognized history format in {path.name}")
    return value


def _keep_bad_history(path):
    """Keep the exact bytes before replacing either file, even after an interrupted copy."""
    damaged = path.read_bytes()
    bad = path.with_name(path.name + ".bad")
    if bad.exists():
        if bad.read_bytes() == damaged:
            # A previous attempt may have stopped after flush. Recheck and sync the same descriptor.
            with open(bad, "r+b") as copy:
                if copy.read() != damaged:
                    raise OSError(f"Changed quarantine file {bad.name}")
                os.fsync(copy.fileno())
            return bad
        bad = path.with_name(f"{path.name}.{time.time_ns()}.bad")
    with open(bad, "xb", opener=lambda p, flags: os.open(p, flags, 0o600)) as copy:
        copy.write(damaged)
        copy.flush()
        os.fsync(copy.fileno())
    return bad


def _history_backup() -> list | None:
    try:
        return _read_history_list(HISTORY_FILE.with_name(HISTORY_FILE.name + ".bak"))
    except FileNotFoundError:
        return None


def _save_history(raw: list) -> None:
    """Under _usage_lock, protect the old mirror even when the primary was readable."""
    backup = HISTORY_FILE.with_name(HISTORY_FILE.name + ".bak")
    try:
        damaged = _read_history_list(backup) is None
    except (FileNotFoundError, IsADirectoryError):
        pass  # No file to overwrite. A directory still gets the usual best-effort mirror warning.
    else:
        if damaged:
            _keep_bad_history(backup)
    _filament_profiles._write_json(HISTORY_FILE, raw, keep=True)


def _history_from_disk(*, repair: bool) -> list:
    path = HISTORY_FILE
    try:
        primary = _read_history_list(path)
    except FileNotFoundError:
        return _history_backup() or []
    if primary is not None:
        return primary
    value = _history_backup()
    if not repair:
        if value is not None:
            _core.log.warning("Read the last good copy of %s", path.name)
            return value
        # No good copy. Only quarantine after rechecking under the writer lock, without waiting.
        if not _netprinters._usage_lock.acquire(blocking=False):
            return []
        try:
            return _history_from_disk(repair=True)
        finally:
            _netprinters._usage_lock.release()
    bad = _keep_bad_history(path)
    if value is None:
        path.unlink()
        _core.log.warning("Could not read %s, kept it as %s", path.name, bad.name)
        return []
    _filament_profiles._write_json(path, value)
    return value


def hist_raw(strict: bool = False) -> list:
    """history.json as written, entries the Stats tab can't read included; empty when there is none. strict, for a
    writer: a file that is there but can't be read raises OSError, so nothing is saved over the history (and its
    last good copy)."""
    try:
        return _history_from_disk(repair=strict)
    except OSError as exc:
        if strict:
            raise
        if not isinstance(exc, FileNotFoundError):
            _core.log.exception("Could not read %s", HISTORY_FILE)
        return []


def hist_load(strict: bool = False, *, kept: list | None = None) -> list[dict]:
    """history.json as the Stats tab reads it (_hist_entry). Writers change hist_raw() instead, so what this filter
    hides stays in the file."""
    raw = hist_raw(strict)
    if not strict:
        # A reader cannot take another window's lock or rewrite either file. Project confirmed
        # bookings and credits onto the old history until the next writer finishes the interrupted update.
        if kept is None:
            kept = _netprinters.usage_load()["prints"]
        for entry in kept:
            if entry.get("history_pending"):
                raw, _ = _hist_apply(raw, entry, {})
    return [e for e in (_hist_entry(e) for e in raw) if e]


def _when(e: object) -> float:
    t = e.get("time") if isinstance(e, dict) else None
    return t if isinstance(t, (int, float)) and not isinstance(t, bool) else 0


def _hist_entry(e: object) -> dict | None:
    """One history entry as the Stats tab reads it, or None: a hand-edited entry without its rows,
    or a row without its spool and grams, would otherwise break the whole tab (KeyError)."""
    if not isinstance(e, dict) or not isinstance(e.get("rows"), list):
        return None
    rows = [{"label": "", "colour": "", **r} for r in e["rows"]
            if isinstance(r, dict) and "spool" in r and isinstance(r.get("grams"), (int, float))]
    # The waste split is a pair of numbers or nothing: support without purge broke the tab too.
    rows = [r if all(isinstance(r.get(k), (int, float)) for k in ("ws", "wp"))
            else {k: v for k, v in r.items() if k not in ("ws", "wp")} for r in rows]
    # A time that isn't a plausible unix time (text, a bool, past what Windows' localtime takes) counts as unknown, 0.
    t = e.get("time", 0)
    ok = isinstance(t, (int, float)) and not isinstance(t, bool) and 0 <= t < 32e9
    origin = {"origin": _spoolman_sync.origin_tag(e["origin"])} if isinstance(e.get("origin"), str) and e["origin"] else {}
    return {**e, "rows": rows, **({} if ok else {"time": 0}), **origin}


_scrubbed = {"done": False}


def scrub_origins() -> None:
    """Once a session, after OrcaSlicer's grants: usage.json and history.json written before 0.39.27 kept the
    Spoolman address with its user name and password; rewrite them without."""
    if _scrubbed["done"]:
        return
    _scrubbed["done"] = True
    try:
        with _netprinters._usage_lock:
            data = _netprinters.usage_load(strict=True)   # its origins come back without credentials
            raw = _filament_profiles.read_json_kept(_netprinters.USAGE_FILE) if _netprinters.USAGE_FILE.exists() else {}
            if json.dumps(raw.get("prints") if isinstance(raw, dict) else None) != json.dumps(data["prints"]):
                _netprinters.usage_save(data)
            raw = hist_raw(strict=True)
            dirty = lambda e: isinstance(e, dict) and isinstance(e.get("origin"), str) \
                and e["origin"] != _spoolman_sync.origin_tag(e["origin"])  # noqa: E731
            if any(dirty(e) for e in raw):   # only the origins change: every other entry stays as written
                _save_history([{**e, "origin": _spoolman_sync.origin_tag(e["origin"])}
                               if dirty(e) else e for e in raw])
    except (_core.LockBusy, OSError, ValueError) as exc:
        _scrubbed["done"] = False   # tried again next session start
        _core.log.warning("Could not clean the Spoolman address out of the booking files: %s", exc)


def hist_here(hist: list[dict]) -> list[dict]:
    """The history of the Spoolman in Settings: spool ids are only unique inside one server. Entries
    booked before Spooler noted the Spoolman (no "origin") can't be told apart and stay in."""
    here = _spoolman_sync.origin_tag(_sources.clean_url(_core.get_settings().get("spoolman_url")))
    # Companion receipts identify their server by normalized origin, including an implicit default port.
    return [e for e in hist if not e.get("origin") or _spoolman_sync.origin_tag(e["origin"]) == here
            or ((e.get("receipt") or e.get("kobra_key")) and _peers.same_origin(e["origin"], here))]


def _hex(sp: dict) -> str:
    f = sp.get("filament") or {}
    cs = [c for c in (_sources._hex6(x) for x in str(f.get("multi_color_hexes") or "").split(",")) if c]
    return (cs[0] if len(cs) > 1 else _sources._hex6(f.get("color_hex"))) or ""


def _cost(sp: dict, grams: float) -> float | None:
    f = sp.get("filament") if isinstance(sp.get("filament"), dict) else {}
    price, wt = sp.get("price"), sp.get("initial_weight")
    if price is None:
        # native_value converts a per-kg rate using the filament's own weight.
        # Keep the old initial-weight estimate only when that field is missing.
        price = f.get("price")
        if f.get("weight") is not None:
            wt = f["weight"]
    elif wt is None or (wt == 0 and not isinstance(wt, bool)):
        wt = f.get("weight")
    finite = _filament_profiles._finite
    price, wt, used = finite(price), finite(wt), finite(grams)
    if price is None or price < 0 or wt is None or wt <= 0 or used is None or used < 0:
        return None
    cost = finite(price / wt * used)
    return round(cost, 4) if cost is not None else None


def _history_detail(row: dict, sp: dict) -> dict:
    f = sp.get("filament") or {}
    return {"label": row.get("label") or _rfid._spool_label(sp), "material": f.get("material") or row.get("material") or "",
            "colour": _hex(sp) or _sources._hex6(row.get("colour")), "cost": _cost(sp, row["grams"])}


def hist_note(entry: dict, by_id: dict) -> None:
    """Keep the uncapped history in step with a print's booked rows. Holds _usage_lock. Raises OSError when the
    history can't be read or written."""
    hist_note_many([(entry, by_id)])


def hist_note_many(notes: list, *, kobra: list | None = None) -> None:
    """hist_note for several (entry, by_id) at once: the history is read and written once."""
    raw = hist_raw(strict=True)   # written back as read but these prints' entries: the Stats filter drops nothing
    changed = False
    for entry, by_id in notes:
        if entry.get("u1_key") and entry.get("printer_id"):
            # The monitor pairs against the filtered view. A hidden or duplicate id is unsafe to replace.
            owners = [e for e in raw if isinstance(e, dict) and e.get("id") == entry["id"]]
            if len(owners) > 1 or (owners and _hist_entry(owners[0]) is None):
                raise OSError("Ambiguous U1 history id")
        raw, one = _hist_apply(raw, entry, by_id)
        changed = changed or one
    if kobra:
        changed |= _hist_kobra(raw, kobra)
    if changed:
        _save_history(raw)


def _kobra_previous(old: dict, entry: dict) -> dict | None:
    """A cumulative snapshot must preserve every previous confirmation, including unlinked slots."""
    if type(old.get("time")) not in (int, float) or not isinstance(old.get("origin"), str):
        return None
    if any(old.get(k) != entry[k] for k in ("kobra_key", "id", "time", "name", "printer", "result", "pct")) \
            or not _peers.same_origin(old["origin"], entry["origin"]):
        return None
    rows, free = old.get("rows"), old.get("kobra_unlinked")
    if not isinstance(rows, list) or not rows or not isinstance(free, list):
        return None
    previous = _peers._kobra_slots(rows + free)
    if previous is None or any(r["spool"] is None for r in rows) or any(r["spool"] is not None for r in free):
        return None
    incoming = {r["slot"]: r for r in entry["rows"] + entry["kobra_unlinked"]}
    if len(incoming) <= len(previous) or any(
            i not in incoming or r["spool"] != incoming[i]["spool"] or r["grams"] != incoming[i]["grams"]
            for i, r in previous.items()):
        return None
    return previous


def _hist_kobra(raw: list, notes: list) -> bool:
    """Index only this batch's ids. A hidden, duplicate or legacy owner is unsafe to extend."""
    owners = {entry["id"]: [] for entry, _ in notes}
    for e in raw:
        if isinstance(e, dict) and isinstance(e.get("id"), str):
            matches = owners.get(e["id"].lower())
            if matches is not None:
                matches.append(e)
    changed, size = False, len(raw)
    for entry, by_id in notes:
        matches = owners[entry["id"]]
        if len(matches) > 1:
            continue
        previous = _kobra_previous(matches[0], entry) if matches else {}
        if previous is None:
            continue
        merged = []
        for row in entry["rows"]:
            if row["slot"] in previous:
                merged.append(previous[row["slot"]])   # keep the raw row and even an unknown cost
                continue
            spool = by_id.get(row["spool"])
            detail = _history_detail(row, spool) if spool else {"label": "", "material": "", "colour": "", "cost": None}
            merged.append({**row, **detail})
        if matches:
            matches[0].update(rows=merged, kobra_unlinked=entry["kobra_unlinked"])
        else:
            raw.append({**entry, "rows": merged})
        changed = True
    if len(raw) != size:
        raw.sort(key=_when)
    return changed


def _hist_apply(raw: list, entry: dict, by_id: dict) -> tuple[list, bool]:
    """(history with this print's entry made from its booked rows, whether anything changed)."""
    mine = lambda e: isinstance(e, dict) and e.get("id") == entry["id"]  # noqa: E731
    old = next((_hist_entry(e) for e in raw if mine(e)), None)
    prev: dict = {}   # spool -> its rows in order: two slots on one spool keep a row each
    for r in (old or {}).get("rows") or []:
        prev.setdefault(r.get("spool"), []).append(r)
    rows = []
    for row in entry["rows"]:
        if row["state"] != "booked" or not row.get("grams"):
            continue
        same = prev.get(row["spool"]) or []
        # A partial Undo may have removed an earlier slot on the same spool. Keep the surviving row's cost.
        match = next((i for i, prior in enumerate(same) if prior["grams"] == row["grams"]), 0)
        sp, p = by_id.get(row["spool"]), (same[match] if same else {})
        if entry.get("receipt") and p.get("grams") != row["grams"]:
            # This cost is for a different weight. A later head may still match it exactly.
            p = {**p, "cost": None}
        elif same:
            same.pop(match)
        if isinstance(row.get("booking_detail"), dict):
            p = row["booking_detail"]
        elif sp:
            p = _history_detail(row, sp)
        rows.append({"spool": row["spool"], "grams": row["grams"], "label": p.get("label") or row.get("label") or "",
                     "material": p.get("material") or row.get("material") or "",
                     "colour": p.get("colour") or _sources._hex6(row.get("colour")), "cost": p.get("cost"),
                     **({"head": row["head"]} if entry.get("receipt") and "head" in row else {}),
                     **{k: row[k] for k in ("ws", "wp") if isinstance(row.get(k), (int, float))}})
    if not rows and old is None:
        return raw, False
    hist = [e for e in raw if not mine(e)]
    if rows:
        hist.append({"id": entry["id"], "time": entry.get("time") or time.time(), "name": entry.get("name") or "",
                     "printer": entry.get("printer") or "", "result": entry.get("result") or "",
                     "pct": entry.get("pct"), "rows": rows,
                     **({"origin": _spoolman_sync.origin_tag(entry["origin"])} if entry.get("origin") else {}),
                     **{k: entry[k] for k in ("u1_key", "receipt") if entry.get(k)},
                     **({"printer_id": entry["printer_id"]} if entry.get("printer_id") else {}),
                     # When and which print it was: a second window's run of the same print is found as its twin.
                     **({"start": entry["start"]} if isinstance(entry.get("start"), (int, float)) else {}),
                     **({"job": entry["job"]} if isinstance(entry.get("job"), dict) and entry["job"] else {})})
        hist.sort(key=_when)
    return hist, True


def spoolman_currency(url: str) -> str:
    """Spoolman's own currency setting, cached; EUR is Spoolman's default. A failed read answers the last good code
    of that address (else EUR) and is tried again after one refresh interval, not the whole cache time."""
    keep = _core.CACHE_SECS * (5 if _cur.get("ok", True) else 1)
    if _cur["url"] == url and time.monotonic() - _cur["time"] < keep:
        return _cur["code"]
    last_good = _cur.get("good") if _cur["url"] == url else None
    code, ok = last_good or "EUR", False
    try:
        val = _sources._spoolman_open(url, "setting/currency").get("value")
        val = json.loads(val) if isinstance(val, str) and val.startswith('"') else val
        ok = True
        if isinstance(val, str) and re.fullmatch(r"[A-Za-z]{3}", val.strip()):
            code = val.strip().upper()
        else:
            code = "EUR"
    except Exception as exc:
        _core.log.info("Could not read the currency from Spoolman: %s", exc)
    _cur.update(url=url, code=code, time=time.monotonic(), ok=ok, good=code if ok else last_good)
    return code


def stats_currency() -> str:
    cfg = _core.stats_settings()
    url = _sources.clean_url(_core.get_settings().get("spoolman_url"))
    if cfg["cur"] == "spoolman":
        return spoolman_currency(url) if url else "EUR"
    return cfg["cur"].upper()


def cached_currency(url: str = "") -> str:
    """The currency Spoolman at this address last answered, read from the cache only. Empty before a good read
    of that address: a page can wait for the real code, never show an EUR Spoolman never said."""
    target = _sources.clean_url(url or _core.get_settings().get("spoolman_url"))
    return (_cur.get("good") or "") if target and _cur["url"] == target else ""


def resolved_currency(url: str = "") -> str:
    """The currency prices are in: the one chosen in Settings, else Spoolman's own (read now when the cache is
    old). Empty when Spoolman's has never been read."""
    cfg = _core.stats_settings()
    if cfg["cur"] != "spoolman":
        return cfg["cur"].upper()
    target = _sources.clean_url(url or _core.get_settings().get("spoolman_url"))
    if not target:
        return ""
    spoolman_currency(target)
    return (_cur.get("good") or "") if _cur["url"] == target else ""


def period_start(period: object, now: float) -> float:
    days = PERIODS.get(str(period), 30)
    if days > 0:
        return now - days * 86400
    if days == 0:
        return time.mktime((time.localtime(now).tm_year, 1, 1, 0, 0, 0, 0, 0, -1))
    return 0.0


def weekly_rates(hist: list[dict], now: float) -> dict:
    """Grams per week each spool used over the last 4 weeks, by spool id. A history younger than
    that is divided by the weeks it covers (at least one), not by 4: 40 g in the first 3 days is
    40 g a week, not 10."""
    first = min((e.get("time") or now for e in hist), default=now)
    weeks = min(4.0, max(1.0, (now - first) / (7 * 86400)))
    rate: dict = {}
    for e in hist:
        if (e.get("time") or 0) >= now - 28 * 86400:
            for r in e["rows"]:
                rate[r["spool"]] = rate.get(r["spool"], 0) + r["grams"] / weeks
    return rate


def spool_detail(spool_id: object, send: set | None = None) -> dict:
    """Prints that used one spool, what they booked, the weekly rate and the weeks left, and its presets, each
    with whether Send to Spoolman has something to send for it (send, from sendable(); None: unknown, so yes)."""
    try:
        sid = int(spool_id)
    except (TypeError, ValueError):
        return {"id": spool_id, "prints": [], "grams": 0.0, "cost": None, "rate": None, "weeks": None, "code": "", "sign": ""}
    url = _sources.clean_url(_core.get_settings().get("spoolman_url"))
    code = stats_currency()
    with _netprinters._usage_lock.thread:   # a read: history.json and usage.json are replaced in one step
        kept = _netprinters.usage_load()["prints"]
        hist = hist_here(hist_load(kept=kept))
    # A print still in Recent bookings, booked here and to this spool, can be undone from the spool's details.
    here = _spoolman_sync.origin_tag(url)
    undoable = {e.get("id") for e in kept if e.get("state") in ("booked", "pending") and e.get("origin") == here
                and any(r.get("spool") == sid and r.get("state") == "booked" and r.get("grams") for r in e.get("rows") or [])}
    prints = []
    for e in reversed(hist):
        # Undo is scoped to a print and a spool. Its preview covers every slot it can credit.
        rows = [r for r in e["rows"] if r["spool"] == sid]
        if rows:
            amounts = [r["cost"] for r in rows if isinstance(r.get("cost"), (int, float))]
            prints.append({"time": e.get("time"), "name": e.get("name") or "",
                           "grams": round(sum(r["grams"] for r in rows), 1),
                           "cost": round(sum(amounts), 4) if amounts else None,
                           "run": e.get("id") or "", "undo": e.get("id") in undoable})
    costs = [p["cost"] for p in prints if isinstance(p["cost"], (int, float))]
    rate = weekly_rates(hist, time.time()).get(sid)
    left = next((sp.get("remaining_weight") for sp in (_plate_check.plate_spools(url) if url else None) or [] if sp.get("id") == sid), None)
    weeks = left / rate if rate and isinstance(left, (int, float)) else None
    spool = _moonraker._spool_by_id(sid, _core._spool_cache.get("spools") or [])
    presets = [{**{k: v for k, v in p.items() if k != "where"}, "send": send is None or p["name"] in send}
               for p in _spoolman_sync.spool_presets(spool)]
    fid = spool["filament"].get("id") if isinstance(spool, dict) and isinstance(spool.get("filament"), dict) else None
    return {"id": sid, "prints": prints, "grams": round(sum(p["grams"] for p in prints), 1), "presets": presets,
            **(_spoolman_sync.colour_info(fid) if presets else {}),
            "cost": round(sum(costs), 2) if costs else None, "rate": round(rate, 1) if rate else None,
            "weeks": round(weeks, 1) if weeks is not None else None, "code": code, "sign": CUR_SIGNS.get(code, code + " ")}


def csv_cell(value: object) -> object:
    """Text that starts like a spreadsheet formula gets an apostrophe in front."""
    return "'" + value if isinstance(value, str) and value[:1] in ("=", "+", "-", "@", "\t", "\r") else value


def export_history(period: object) -> dict:
    """Write the period's print history to DATA_DIR/exports and open that folder."""
    now = time.time()
    start = period_start(period, now)
    with _netprinters._usage_lock.thread:
        hist = [e for e in hist_here(hist_load()) if (e.get("time") or 0) >= start]
    folder = _core.DATA_DIR / "exports"
    stem = time.strftime("history-%Y%m%d-%H%M", time.localtime(now))
    path = folder / f"{stem}.csv"
    try:
        folder.mkdir(parents=True, exist_ok=True)
        # Separate exports, including another window's, may start in the same minute.
        number = 1
        while True:
            try:
                stream = path.open("x", encoding="utf-8-sig", newline="")
                break
            except FileExistsError:
                number += 1
                path = folder / f"{stem}-{number}.csv"
        with stream as fh:
            out = csv.writer(fh)
            out.writerow(["Date", "Print", "Printer", "Result", "Progress %", "Spool ID", "Spool", "Material", "Colour",
                          "Grams", "Cost", "Waste Support g", "Waste Purge g", "Calibration"])
            for e in hist:
                when = time.strftime("%Y-%m-%dT%H:%M:%S", time.localtime(e.get("time") or 0))
                cal = "yes" if is_calibration(e.get("name")) else ""
                for r in e["rows"]:
                    ws, wp = (None, None) if cal else (r.get("ws"), r.get("wp"))
                    out.writerow([csv_cell(c) for c in (
                        when, e.get("name") or "", e.get("printer") or "", e.get("result") or "",
                        "" if e.get("pct") is None else e["pct"], r["spool"], r.get("label") or "",
                        r.get("material") or "", r.get("colour") or "", r["grams"],
                        "" if r.get("cost") is None else r["cost"],
                        round(r["grams"] * ws, 2) if isinstance(ws, (int, float)) else "",
                        round(r["grams"] * wp, 2) if isinstance(wp, (int, float)) else "", cal)])
    except OSError as exc:
        _core.log.exception("Could not write %s", path)
        return {"ok": False, "text": _i18n.tr("Could not write the export: {error}", error=exc)}
    _plate_check.open_url(folder.as_uri(), notify=False)   # a worker thread: the page says where it was saved
    return {"ok": True, "text": _i18n.tr("Saved {path}", path=path), "path": str(path)}


# OrcaSlicer's Calibration menu names its test prints after the test; so do the common hand-made towers.
CALIBRATION_NAME = re.compile(
    r"calib|flow[\s_-]*rate|pressure[\s_-]*advance|\bpa[\s_-]*(line|pattern|tower|test)\b|temp(erature)?[\s_-]*tower"
    r"|retraction[\s_-]*(test|tower)|max[\s_-]*volumetric|\bmvs\b|\bvfa\b|input[\s_-]*shap|junction[\s_-]*deviation"
    r"|cornering[\s_-]*test", re.I)


def is_calibration(name: object) -> bool:
    """A calibration test print (flow, pressure advance, temperature, retraction, max volumetric speed, VFA,
    input shaping), told from its print name. Its prime tower and flushes are part of the test, not waste."""
    return isinstance(name, str) and bool(CALIBRATION_NAME.search(name))


def stats_data(period: object) -> dict:
    url = _sources.clean_url(_core.get_settings().get("spoolman_url"))
    code = stats_currency()
    with _netprinters._usage_lock.thread:
        hist = hist_here(hist_load())
    now = time.time()
    lt = time.localtime(now)
    sel = [e for e in hist if (e.get("time") or 0) >= period_start(period, now)]
    total = sum(r["grams"] for e in sel for r in e["rows"])
    costs = [r["cost"] for e in sel for r in e["rows"] if isinstance(r.get("cost"), (int, float))]
    mats: dict = {}
    top: dict = {}
    for e in sel:
        for r in e["rows"]:
            m = (r.get("material") or "").strip() or _i18n.tr("Other")
            mats[m] = mats.get(m, 0) + r["grams"]
            t = top.setdefault(r["spool"], {"spool": r["spool"], "label": r["label"], "colour": r["colour"], "g": 0})
            t["g"] += r["grams"]
    week0 = time.mktime((lt.tm_year, lt.tm_mon, lt.tm_mday - lt.tm_wday, 0, 0, 0, 0, 0, -1))
    weeks = []
    for i in range(7, -1, -1):
        a = time.mktime((lt.tm_year, lt.tm_mon, lt.tm_mday - lt.tm_wday - 7 * i, 0, 0, 0, 0, 0, -1))
        b = time.mktime((lt.tm_year, lt.tm_mon, lt.tm_mday - lt.tm_wday - 7 * i + 7, 0, 0, 0, 0, 0, -1))
        parts: dict = {}
        for e in hist:
            if a <= (e.get("time") or 0) < b:
                for r in e["rows"]:
                    k = parts.setdefault(r["spool"], {"label": r["label"], "colour": r["colour"], "g": 0})
                    k["g"] += r["grams"]
        weeks.append({"start": a, "now": a == week0,
                      "parts": sorted(parts.values(), key=lambda x: -x["g"])})
    low = _core.parse_low(_core.get_settings().get("low_stock_grams"))
    rate = weekly_rates(hist, now)
    out, nlow = [], 0
    shelf = {"g": 0.0, "value": 0.0, "unpriced": 0, "mats": {}}
    for sp in (_plate_check.plate_spools(url) if url else None) or []:
        left = sp.get("remaining_weight")
        if sp.get("archived") or not isinstance(left, (int, float)):
            continue
        worth = _cost(sp, left)
        m = (str((sp.get("filament") or {}).get("material") or "").strip()) or _i18n.tr("Other")
        sm = shelf["mats"].setdefault(m, {"name": m, "g": 0.0, "value": 0.0})
        shelf["g"] += left
        sm["g"] += left
        if worth is None:
            shelf["unpriced"] += 1
        else:
            shelf["value"] += worth
            sm["value"] += worth
        is_low = left < low
        nlow += is_low
        wk = left / rate[sp.get("id")] if rate.get(sp.get("id")) else None
        if is_low or (wk is not None and wk <= 8):
            f = sp.get("filament") or {}
            full = sp.get("initial_weight") or f.get("weight") or 0
            out.append({"label": _rfid._spool_label(sp), "colour": _hex(sp), "left": left, "low": is_low,
                        "weeks": round(wk, 1) if wk is not None else None,
                        "pct": max(0, min(100, left / full * 100)) if full else None})
    out.sort(key=lambda x: (not x["low"], x["weeks"] if x["weeks"] is not None else 99, x["left"]))
    ws = {"model": 0.0, "support": 0.0, "purge": 0.0, "calibration": 0.0, "cost": 0.0, "mcost": 0.0, "scost": 0.0,
          "pcost": 0.0, "ccost": 0.0, "prints": 0}
    worst = []
    for e in sel:
        if is_calibration(e.get("name")):
            # a whole calibration print is its own slice: never support/purge waste, never "most wasteful"
            ws["prints"] += 1
            ws["calibration"] += sum(r["grams"] for r in e["rows"])
            ws["ccost"] += sum(r["cost"] for r in e["rows"] if isinstance(r.get("cost"), (int, float)))
            continue
        rows = [r for r in e["rows"] if "ws" in r]
        if not rows:
            continue
        ws["prints"] += 1
        g = c = sg = pg = 0.0
        for r in rows:
            s_, p_ = r["grams"] * r["ws"], r["grams"] * r["wp"]
            ws["support"] += s_
            ws["purge"] += p_
            ws["model"] += r["grams"] - s_ - p_
            sg, pg = sg + s_, pg + p_
            g += s_ + p_
            if isinstance(r.get("cost"), (int, float)):
                ws["scost"] += r["cost"] * r["ws"]
                ws["pcost"] += r["cost"] * r["wp"]
                ws["mcost"] += r["cost"] * (1 - r["ws"] - r["wp"])
                c += r["cost"] * (r["ws"] + r["wp"])
        if g > 0:
            worst.append({"name": e.get("name") or "", "g": round(g, 1), "cost": round(c, 2), "kind": "support" if sg >= pg else "purge"})
    ws["cost"] = ws["scost"] + ws["pcost"]
    lost = [e for e in sel if e.get("result") in ("cancelled", "failed")]
    lost_costs = [r["cost"] for e in lost for r in e["rows"] if isinstance(r.get("cost"), (int, float))]
    failed = {"prints": len(lost), "g": round(sum(r["grams"] for e in lost for r in e["rows"]), 1),
              "cost": round(sum(lost_costs), 2) if lost_costs else None}
    shelf_out = {"g": round(shelf["g"], 1), "value": round(shelf["value"], 2), "unpriced": shelf["unpriced"],
                 "mats": sorted(({"name": k, "g": round(v["g"], 1), "value": round(v["value"], 2)} for k, v in shelf["mats"].items()),
                                key=lambda x: -x["g"])} if shelf["mats"] else None
    ws = {k: round(v, 2) if isinstance(v, float) else v for k, v in ws.items()}
    return {"period": str(period), "since": hist[0].get("time") if hist else None, "code": code,
            "sign": CUR_SIGNS.get(code, code + " "), "grams": round(total, 1), "prints": len(sel),
            "cost": round(sum(costs), 2) if costs else None, "low": nlow,
            "mats": sorted(({"name": k, "g": round(v, 1)} for k, v in mats.items()), key=lambda x: -x["g"]),
            "top": sorted(top.values(), key=lambda x: -x["g"])[:5], "weeks": weeks, "soon": out[:5],
            "waste": ws if ws["prints"] else None, "failed": failed, "shelf": shelf_out, "worst": sorted(worst, key=lambda x: -x["g"])[:3],
            "history": [{"time": e.get("time"), "name": e.get("name") or "", "printer": e.get("printer") or "",
                         "result": e.get("result") or "",
                         "pct": e.get("pct"), "rows": e["rows"], "cal": is_calibration(e.get("name"))} for e in reversed(sel)]}


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import editor as _editor  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import netprinters as _netprinters  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
