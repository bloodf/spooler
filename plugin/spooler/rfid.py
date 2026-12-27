# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""New RFID spools: Bambu tags no Spoolman spool carries yet, and sending to the printer."""

import ftplib
import http.client
import io
import math
import re
import socket
import ssl
import time
import urllib.error
import xml.etree.ElementTree as ET
import zipfile
import zlib

# --- New RFID spools -------------------------------------------------------------------------------
# A Bambu RFID spool in an AMS slot or the external holder whose tag no Spoolman spool carries is
# offered on the Printer tab, built from the printer's own report (nothing is sent to the printer).
# Adding it stores the tag in the spool's "tag" field, the first place match_spool looks.
TAG_FIELD = "tag"
RFID_SKIP = "rfid_skip"  # settings: {printer id: [tag, ...]}, the RFID spools the user chose not to add
RFID_SKIP_MAX = 200


def tray_tag(tray: dict) -> str:
    """The tag Spooler stores for a printer tray: tray_uuid (one per spool, which both its chips
    share), else the chip's tag_uid; "" when the tray reports no RFID spool."""
    for key in ("tray_uuid", "tag_uid"):
        found = _netprinters._tag_ids(tray.get(key))
        if found:
            return min(found)
    return ""


def _report_num(value: object, low: float, high: float) -> float | None:
    """A number from a printer report (Bambu sends most as text), inside (low, high]; else None."""
    if isinstance(value, bool):
        return None
    try:
        number = float(value) if isinstance(value, (int, float, str)) else None
    except ValueError:
        return None
    return number if number is not None and math.isfinite(number) and low < number <= high else None


def rfid_offer(tray: object, known: set) -> dict | None:
    """What the page offers to add for one Bambu tray, or None: an empty or non-RFID tray, a tray
    that names its spool itself, or a tag a Spoolman spool already carries."""
    # tray_uuid and tray_info_idx come only from Bambu reports; other printers' trays carry neither.
    if not isinstance(tray, dict) or not ("tray_uuid" in tray or "tray_info_idx" in tray):
        return None
    kind, tag = str(tray.get("tray_type") or "").strip(), tray_tag(tray)
    if not kind or not tag or tray.get("spool_id") not in (None, ""):
        return None
    if _netprinters._tag_ids([tray.get("tag_uid"), tray.get("tray_uuid")]) & known:
        return None
    cols = [c for c in (_sources._hex6(x) for x in tray.get("cols") or [] if isinstance(x, str)) if c] if isinstance(tray.get("cols"), list) else []
    colour = _sources._hex6(tray.get("tray_color"))
    remain = _report_num(tray.get("remain"), -1, 100)
    low, high = _report_num(tray.get("nozzle_temp_min"), 0, 600), _report_num(tray.get("nozzle_temp_max"), 0, 600)
    return {"tag": tag, "type": kind, "name": str(tray.get("tray_sub_brands") or kind).strip()[:64],
            "colours": cols if len(cols) > 1 else [colour] if colour else [],
            "remain": remain, "weight": _report_num(tray.get("tray_weight"), 0, _editor.MAX_GRAMS),
            "diameter": _report_num(tray.get("tray_diameter"), 0, 10),
            "nozzle": [int(low), int(high)] if low and high and low <= high else None}


def _rfid_skipped(settings: dict | None = None) -> dict:
    raw = (settings or _core.get_settings()).get(RFID_SKIP)
    if not isinstance(raw, dict):
        return {}
    return {str(pid): [t for t in tags if isinstance(t, str)] for pid, tags in raw.items() if isinstance(tags, list)}


def rfid_skipped_count() -> int:
    return sum(len(tags) for tags in _rfid_skipped().values())


def rfid_skip(pid: object, tag: object) -> bool:
    """Stop offering this RFID spool in this printer. The newest RFID_SKIP_MAX tags per printer are kept."""
    tags = _netprinters._tag_ids(tag) if isinstance(tag, str) else set()
    if not isinstance(pid, str) or not pid or len(pid) > 64 or len(tags) != 1:
        return False
    def add(settings: dict) -> dict:
        skipped = _rfid_skipped(settings)
        kept = [t for t in skipped.get(pid, []) if t not in tags] + sorted(tags)
        return {RFID_SKIP: {**skipped, pid: kept[-RFID_SKIP_MAX:]}}
    _core.log.info("RFID spool %s in printer %s skipped", min(tags), pid)
    return _core.update_settings(add)


def rfid_unskip() -> bool:
    """Offer every skipped RFID spool again (Settings)."""
    return _core.update_settings({RFID_SKIP: {}})


def _live_trays(state: dict) -> list[tuple]:
    """(unit, slot, tray) for every slot a printer reports: AMS and toolhead slots, then the
    external holder. Holds _live_lock."""
    trays = [(unit, slot, tray) for unit, slots in sorted(state["units"].items()) for slot, tray in sorted(slots.items())]
    return trays + ([("ext", 0, state["ext"])] if state["ext"] else [])


def _all_tags(spools: list) -> set:
    return set().union(*(_netprinters.spool_tags(s) for s in spools if isinstance(s, dict)))


ARCHIVED_SECS = 300
_archived_tags: dict = {"url": "", "time": 0.0, "tags": set()}  # archived spools' tags, per Spoolman address


def _archived(url: str) -> set:
    """The tags of a Spoolman's archived spools, read again after ARCHIVED_SECS or a card action.
    Raises when Spoolman can't be read."""
    if _archived_tags["url"] != url or time.monotonic() - _archived_tags["time"] >= ARCHIVED_SECS:
        spools = _sources._spoolman_open(url, "spool?allow_archived=true") or []
        tags = _all_tags([s for s in spools if isinstance(s, dict) and s.get("archived")])
        _archived_tags.update(url=url, time=time.monotonic(), tags=tags)
    return _archived_tags["tags"]


def rfid_known(url: str, data: list, with_archived: bool) -> dict:
    """For the spool cache, read with each spool list: every tag Spoolman holds, archived spools
    included (an archived spool still in the AMS is no new spool), and the tray tags checked against
    them. Archived spools are read (and kept ARCHIVED_SECS) only when the list left them out and a
    tray carries a tag no active spool has and that wasn't skipped. Called off the UI thread."""
    known = _all_tags(data if with_archived else _core.active_spools(data))
    skipped = _rfid_skipped()
    with _live_updates._live_lock:
        trays = [(pid, tray) for pid, state in _live_updates._live["printers"].items() for _u, _s, tray in _live_trays(state)]
    wanted = set()
    for pid, tray in trays:
        offer = rfid_offer(tray, known)
        if offer and not _netprinters._tag_ids([tray.get("tag_uid"), tray.get("tray_uuid")]) & set(skipped.get(pid, [])):
            wanted.add(offer["tag"])
    if wanted and not with_archived:
        try:
            known |= _archived(url)
        except Exception as exc:
            _core._report("Archived spool tags", str(exc))
            return {"rfid_known": known, "rfid_checked": set()}  # unsure: offer nothing until the next read
        _core._report("Archived spool tags", None)
    return {"rfid_known": known, "rfid_checked": wanted}


def rfid_offers() -> list[dict]:
    """The new RFID spools in the printers Spooler reads, for the Printer tab. Only tags checked
    against the spool list of the Spoolman in Settings (archived spools included), read after the
    last write, so a spool just added, or archived, is never offered. A spool put in the AMS shows
    with the next list read (every REFRESH_SECS while the page is open)."""
    url = _spoolman_sync.current_origin()[0]
    if _sources.source() != "spoolman" or not url or _core._spool_cache["url"] != url \
            or not _core._spool_cache["time"] > 0:   # 0 or -inf: dropped by a write, not read again yet
        return []
    known, checked = _core._spool_cache.get("rfid_known") or set(), _core._spool_cache.get("rfid_checked") or set()
    skipped, out, seen = _rfid_skipped(), [], set()
    with _live_updates._live_lock:
        for pid, state in _live_updates._live["printers"].items():
            for unit, slot, tray in _live_trays(state):
                offer = rfid_offer(tray, known)
                # Skipped by either id: a report may carry only tag_uid at first, then tray_uuid too.
                ids = _netprinters._tag_ids([tray.get("tag_uid"), tray.get("tray_uuid")])
                if offer and offer["tag"] in checked and offer["tag"] not in seen and not ids & set(skipped.get(pid, [])):
                    seen.add(offer["tag"])
                    out.append({**offer, "printer": pid, "unit": unit, "slot": slot})
    return out


def _u1_readings(trays: list[dict], status: dict, host: str) -> None:
    """Keep what this printing report says, before the live state merges in older
    fields. A cold catalogue hides the id, a warm one can mask a material change."""
    config, stats = status["print_task_config"], status.get("print_stats")
    ids = config.get("filament_spool_id")
    if not (host and len(trays) == 4 and isinstance(ids, list) and isinstance(stats, dict)
            and str(stats.get("state")).lower() == "printing" and isinstance(stats.get("filename"), str)
            and stats["filename"].strip()):
        return
    printer = _peers.origin_key(host)
    for i, tray in enumerate(trays):
        sid = _moonraker._list_at(ids, i)
        kind = _moonraker._list_at(config.get("filament_type"), i)
        colour = _moonraker._list_at(config.get("filament_color_rgba"), i)
        if (type(sid) is int and sid > 0 and ids.count(sid) == 1 and str(sid) not in ids
                and config["filament_exist"][i] == 1
                and not tray.get("tag_uid") and kind and kind == tray.get("tray_type")
                and isinstance(colour, str) and _sources._hex6(colour)):
            tray["_u1_head"] = (sid, kind, colour.lstrip("#").upper(), printer)


def _loaded(state: dict) -> list[dict]:
    """Trays in slicer slot order, each with its printer tray number as key. A unit holds four trays, or more when it
    reports them: a Klipper printer's toolheads (up to MOON_TOOLS) are one unit, tray_now the toolhead's number."""
    trays = []
    for unit_id in sorted(state["units"], key=lambda u: (u >= 128, u)):
        slots = state["units"][unit_id]
        count = 1 if unit_id >= 128 else max([4] + [i + 1 for i in slots if isinstance(i, int) and 0 <= i < _printers.MOON_TOOLS])
        trays += [dict(slots.get(i, {}), key=unit_id if unit_id >= 128 else unit_id * 4 + i)
                  for i in range(count)]
    if state["ext"]:
        trays.append(dict(state["ext"], key=254, spare=bool(trays)))
    # Pending evidence belongs to this in-memory start only, never to a restored
    # run (nor to another run of the same file). Strip it from the saved trays.
    readings = {tr["key"]: tr.pop("_u1_head") for tr in trays if isinstance(tr.get("_u1_head"), tuple)}
    if readings:
        state.pop("_first_heads", None)
        if (not state.get("run") and state.get("book_ok") is False
                and not _core._spool_cache["spools"] and _core._spool_cache["time"] == 0):
            state["_cold_heads"] = (trays, _spoolman_sync.current_origin()[1], readings)
    return trays


def _head_matches(spools: list[dict], sid: int, kind: str, colour: str) -> bool:
    """A printer id can hide a conflicting catalogue colour, or a duplicate id."""
    aliases = (sid, str(sid))
    found = [s for s in spools if s.get("id") in aliases]
    if len(found) != 1 or found[0].get("archived") or type(found[0]["id"]) is not int:
        return False
    filament = found[0].get("filament")
    return (isinstance(filament, dict) and filament.get("material") == kind
            and _sources._hex6(filament.get("color_hex")) == _sources._hex6(colour) == _stats._hex(found[0]))


def _confirm_heads(dev_id: str, state: dict, run: dict, prog: dict) -> list[tuple]:
    """Only confirm an id already reported at start. Never learn one from the end report."""
    trays, generation, readings = state["_cold_heads"]
    url, current = _spoolman_sync.current_origin()
    phase, job = prog.get("gcode_state"), job_ident(prog)
    # This runs before usage_track detects a changed file or a same-file restart.
    same = (run.get("trays") is trays and not run.get("late") and not run.get("ended")
            and not state.get("fresh") and state.get("link") == dev_id and dev_id.startswith("auto-")
            and state.get("book_ok") is False and state.get("bind") == "T" and _link_kind(dev_id) == "moonraker"
            and url and current == generation and _spoolman_sync.origin_tag(url) == run.get("origin")
            and job["file"] and job == run.get("job") and run.get("u1_key") == _u1history.job_key(dev_id, job)
            and _netprinters.usage_mode() != "off")
    if not same or phase != "RUNNING" or _live_updates._int(prog.get("mc_percent")) < run["pct"]:
        state.pop("_cold_heads")
        if not (same and phase == "FINISH") and "u1_heads" in run:
            del run["u1_heads"]
            if phase in LIVE_STATES:
                return [("save", dev_id, dict(run))]
        return []
    link = (_live_updates._local.get(dev_id) or {}).get("link") or {}
    host = _peers.origin_key(link.get("ip"))
    slots = state["units"].get(0, {})
    cache = _core._spool_cache.copy()
    age = time.monotonic() - cache["time"]
    ids = (run.get("u1_heads") or {}).get("ids", {})
    confirmed = dict(ids)
    for key, reading in list(readings.items()):
        sid, kind, colour, printer = reading
        tray = slots.get(key, {})
        continuous = host and host == printer and tray.get("_u1_head") == reading
        if continuous and cache["time"] == 0 and not cache["spools"] and str(key) not in ids:
            continue
        if not (continuous and tray.get("linked") == "printer" and tray.get("spool_id") == sid
                and cache["url"] == url and cache["time"] > 0 and age >= 0
                and (str(key) in ids or age < _core.CACHE_SECS)
                and _head_matches(cache["spools"], sid, kind, colour)):
            del readings[key]   # a gap or a contradiction cannot be repaired by a later poll
            confirmed.pop(str(key), None)
        elif _live_updates.tray_key(prog) == key and any(
                item.get("n") == key + 1 and item.get("material") == kind and item.get("colour") == colour[:6]
                for item in run.get("file") or [] if isinstance(item, dict)):
            confirmed[str(key)] = sid
    if confirmed == ids:
        return []
    if confirmed:
        run["u1_heads"] = {"generation": generation, "run": run["id"], "printer": dev_id, "ids": confirmed}
    else:
        run.pop("u1_heads", None)
    return [("save", dev_id, dict(run))]


def _note_heads(dev_id: str, state: dict, run: dict | None, p: dict) -> list[tuple]:
    """Update evidence for a history estimate independently of normal tray tracking."""
    # On reopening, usage_track will load the saved run *after* this first poll.
    # Only ids verified before the interruption may survive a running report.
    if not run and not state.get("loaded") and state.get("book_ok") is False and p.get("gcode_state") == "RUNNING":
        slots = state.get("units", {}).get(0, {})
        first = {k: tr["_u1_head"] for k, tr in slots.items() if "_u1_head" in tr}
        if first:
            state["_first_heads"] = first
        else:
            state.pop("_first_heads", None)
    if run and "u1_heads" in run and "_cold_heads" not in state:
        proof = run["u1_heads"]
        first = state.pop("_first_heads", {})
        host = _peers.origin_key((_live_updates._local.get(dev_id, {}).get("link") or {}).get("ip"))
        ids = proof.get("ids") if isinstance(proof, dict) else None
        if isinstance(ids, dict) and ids:
            kept = {tr["key"]: first[tr["key"]] for tr in run["trays"] if str(tr.get("key")) in ids
                    and first.get(tr["key"]) == (ids[str(tr["key"])], tr.get("tray_type"), tr.get("tray_color"), host)}
            if len(kept) == len(ids):
                state["_cold_heads"] = (run["trays"], proof.get("generation"), kept)
        if "_cold_heads" not in state:
            del run["u1_heads"]
            return [("save", dev_id, dict(run))]
    if run and state.get("_cold_heads"):
        return _confirm_heads(dev_id, state, run, p)
    return []


def _note_tray(dev_id: str, state: dict, *, heads: bool = False) -> list[tuple]:
    """Remember each tray that feeds the running print. Holds _live_lock."""
    run, p = state.get("run"), state.get("prog") or {}
    t = _live_updates.tray_key(p)
    if not run or not 0 <= t <= 254 or str(p.get("gcode_state") or "").upper() != "RUNNING":
        return []
    if _live_updates._int(p.get("layer_num"), 0) < 1 or t in run.setdefault("used", []):
        return []
    run["used"].append(t)
    if heads:
        run["u1_tools"] = True  # The live printer catalogue may be empty when this run is resumed.
    if t not in [tr.get("key") for tr in run["trays"]]:
        run["trays"] = _loaded(state)
    _core.log.info("Print is using printer tray %d", t)
    return [("save", dev_id, dict(run))]


def _fits(item: dict, tray: dict) -> bool:
    if not _plate_check._same_mat(item.get("material"), tray.get("tray_type")):
        return False
    gap = _plate_check.colour_diff(item.get("colour") or "", _sources._hex6(tray.get("tray_color")))
    return gap is None or gap <= _core.COLOUR_TOLERANCE


def _history_tray(run: dict, item: dict, tray: dict) -> dict:
    """Expose a verified id only to a finished history estimate, never to booking."""
    proof = run.get("u1_heads")
    if (not isinstance(proof, dict) or not run.get("record") or run.get("result") != "finished"
            or tray_identity(tray) or tray.get("key") != item["n"] - 1):
        return tray
    pid, job = run.get("printer_id"), run.get("job") or {}
    url, generation = _spoolman_sync.current_origin()
    ids = proof.get("ids")
    cache = _core._spool_cache.copy()
    sid = ids.get(str(tray["key"])) if isinstance(ids, dict) else None
    if (type(sid) is int and sid > 0 and proof.get("run") == run.get("id")
            and generation == proof.get("generation") and _spoolman_sync.origin_tag(url) == run.get("origin")
            and pid and run.get("u1_key") and run["u1_key"] == _u1history.job_key(pid, job)
            and proof.get("printer") == pid
            and tray.get("tray_type") == item.get("material")
            and _sources._hex6(tray.get("tray_color")) == item.get("colour")
            and cache["url"] == url and cache["time"] > 0
            and _head_matches(cache["spools"], sid, item["material"], item["colour"])):
        return dict(tray, spool_id=sid)
    return tray


def _run_fit(run: dict, item: dict, count: int) -> tuple[dict | None, int]:
    """(the tray a filament slot printed from, how many trays fit it). The trays seen feeding the print come first.
    Two or more fitting trays (the same material and colour) are a tie: never guessed, not even by slot position
    (owner, 2026-12-11), so the slot waits for the user to pick its spool."""
    trays = run.get("trays") or []
    keyed = {tr["key"]: tr for tr in trays if "key" in tr}
    used = [keyed[k] for k in run.get("used") or [] if k in keyed]
    if count == 1 and len(used) == 1:
        return _history_tray(run, item, used[0]), 1
    slots = [tr for tr in trays if not tr.get("spare")]
    pos = slots[item["n"] - 1] if 0 < item["n"] <= len(slots) else None
    fit = [tr for tr in used or trays if _fits(item, tr)]
    # Neither colour nor slot position can split one file weight across the U1 heads that fed the print.
    if (count == 1 and run.get("record")
            and (run.get("u1_tools") or (_printers._moon_found.get(run.get("printer_id")) or {}).get("u1"))
            and len({tr["key"] for tr in used if not tr.get("spare")}) > 1):
        return None, len(fit)
    if len(fit) == 1:
        return _history_tray(run, item, fit[0]), 1
    if not fit and pos is not None and (not used or pos in used):
        return pos, 0
    return None, len(fit)


def run_tray(run: dict, item: dict, count: int) -> dict | None:
    """The tray a filament slot printed from, or None when it can't be told (a tie included)."""
    return _run_fit(run, item, count)[0]


JOB_KEYS = ("task_id", "subtask_id", "gcode_start_time")
USAGE_DONE = 40
# Two OrcaSlicer windows can report one print at slightly different times. A quick reprint
# can also start inside this window, so history compares the observed intervals as well.
TWIN_SECS = 120.0
LIVE_STATES = ("PREPARE", "RUNNING", "PAUSE")


def job_ident(job: dict) -> dict:
    out = {k: str(job.get(k) or "") for k in JOB_KEYS}
    out.update(name=str(job.get("subtask_name") or ""), file=str(job.get("gcode_file") or ""))
    return out


def same_job(a: dict | None, b: dict | None) -> bool:
    """Same print, judged by name and file plus whichever ids both sides know."""
    if not a or not b or (a.get("name"), a.get("file")) != (b.get("name"), b.get("file")):
        return False
    known = [k for k in JOB_KEYS if a.get(k) not in ("", "0", None) and b.get(k) not in ("", "0", None)]
    return all(a[k] == b[k] for k in known)


def _other_job(a: dict, b: dict) -> bool:
    """A different print for sure: a name, file or id both know, with different values. A value one side doesn't
    know yet (a report filling the file name in after the start) says nothing."""
    return any(a.get(k) not in ("", "0", None) and b.get(k) not in ("", "0", None) and a[k] != b[k]
               for k in ("name", "file", "task_id", "subtask_id"))   # not gcode_start_time: may be set late


def _peek_usage() -> dict | None:
    """usage.json for the poll thread, which holds _live_lock: None at once while a booking holds the lock (it does
    across Spoolman requests), so the page's live snapshot, which waits for _live_lock on the UI thread, never waits
    for a booking."""
    if not _netprinters._usage_lock.thread.acquire(blocking=False):
        return None
    try:
        return _netprinters.usage_load()   # a read: never waits for another window
    finally:
        _netprinters._usage_lock.thread.release()


def _saved_run(dev_id: str, data: dict, record: bool, ident: dict | None = None) -> dict | None:
    """Resume the saved run, or join another window's active run when starting the same job."""
    run = data["active"].get(dev_id)
    if not isinstance(run, dict):
        return None
    if ident is not None and (run.get("id") in data["done"] or run.get("ended")):
        return None   # a new start cannot join a worker finishing the previous print
    if record and run.get("origin"):
        origin = _spoolman_sync.current_origin()[0]
        if origin and not _peers.same_origin(run["origin"], origin):
            return None   # the other server's tray assignments and completion marker are its own
    return run if ident is None or same_job(run.get("job"), ident) else None


def _twin_entry(data: dict, run: dict, dev_id: str) -> bool:
    """Whether a print already kept in usage.json is this run's twin: the same print on the same printer, its run made
    by another window within TWIN_SECS of this one."""
    start = run.get("start")
    if not isinstance(start, (int, float)) or not dev_id:
        return False
    # A twin ended after this run started (the same print, seen ending by the other window); a print that ended
    # before it started is an earlier one, the same file printed again (cancelled and restarted within TWIN_SECS).
    return any(e.get("printer_id") == dev_id and isinstance(e.get("start"), (int, float))
               and abs(e["start"] - start) < TWIN_SECS and same_job(e.get("job"), run.get("job"))
               and not (isinstance(e.get("time"), (int, float)) and e["time"] < start)
               for e in data["prints"] if isinstance(e, dict) and e.get("id") != run["id"])


def _has_run(entry: dict, run_id: str) -> bool:
    """A receipt that arrived first keeps its own history id."""
    job = entry.get("job")
    return entry.get("id") == run_id or (isinstance(job, dict) and job.get("u1_run_id") == run_id)


def _twin_in(entries: list, run: dict, dev_id: str, legacy_id: str | None = None) -> bool:
    """Compare history observations in either arrival order. The booking guard above stays
    conservative even across a change of server."""
    if not dev_id:
        return False

    def ended_by(finish, start):
        return _u1history._number(finish) and _u1history._number(start) and finish <= start

    start, end = run.get("start"), run.get("time", run.get("ended"))
    for e in entries:
        if not isinstance(e, dict) or e.get("id") == run["id"] or e.get("printer_id") != dev_id:
            continue
        job = e.get("job")
        if not isinstance(job, dict) or not same_job(job, run.get("job")):
            continue
        if run.get("u1_key") and e.get("u1_key") and run["u1_key"] != e["u1_key"]:
            continue
        if run.get("origin") and e.get("origin") and not _peers.same_origin(run["origin"], e["origin"]):
            continue
        if legacy_id and _has_run(e, legacy_id):
            return True   # old missed run with a printer job id, even after done rolled over
        other, finish = e.get("start"), e.get("time")
        if _u1history._number(start) and _u1history._number(other):
            if abs(other - start) >= TWIN_SECS:
                continue
        else:
            # A missed print has no observed start. A receipt can have an earlier finish.
            finish = job.get("observed_end", finish)
            if e.get("result") != run.get("result") or not _u1history._number(end) \
                    or not _u1history._number(finish) or abs(end - finish) >= TWIN_SECS:
                continue
        # Touching intervals are separate prints. Equal finishes include two point observations.
        if end != finish and (ended_by(finish, start) or ended_by(end, other)):
            continue
        return True
    return False


def _observation_id(dev_id: str, origin: str, job: dict, observed: float | None) -> str:
    """A history id is local to the server and printer. A missed job with a printer id
    stays identifiable without its observation time. A path alone can be printed again."""
    key = "\0".join((_peers.origin_key(origin), str(observed), job["name"], job["file"],
                     *(job.get(k, "") for k in JOB_KEYS)))
    return dev_id + "-" + _u1history._digest(key)


def _noted_elsewhere(data: dict, run: dict, dev_id: str) -> bool:
    """Whether a print found ended after a dropped link or a restart (no start time: Spooler never saw it run) is one
    another window tracked: the printer's last print, its newest entry, or a run still active there."""
    if isinstance(run.get("start"), (int, float)) or not dev_id or not run.get("job"):
        return False
    job = run["job"]
    newest = next((e for e in data["prints"] if isinstance(e, dict) and e.get("printer_id") == dev_id), None)
    active = data["active"].get(dev_id)
    return same_job(data["last"].get(dev_id), job) or same_job((newest or {}).get("job"), job) or \
        (isinstance(active, dict) and active.get("id") not in data["done"] and same_job(active.get("job"), job))


def _ended(run: dict, printer: str, result: str, pct: int, pid: str = "") -> dict:
    return {**run, "printer": printer, "printer_id": pid, "result": result, "pct": 100 if result == "finished" else pct,
            "ended": run.get("ended") or time.time()}


RESTART_PCT, RESTART_DROP = 2, 10   # a run seen at 12 % or more, then at 2 % or less: another attempt


def usage_track(dev_id: str, state: dict, has_state: bool) -> list[tuple]:
    """Track a printer through a print; returns events to handle outside the lock. Holds _live_lock.

    The run is saved to disk while it lasts, so a dropped link or a restart picks it up again.
    """
    # Printers found from a preset's host address ("auto-..." ids) are booked only when nothing else
    # does it: the Snapmaker U1's toolheads are booked by u1control, a Moonraker with its Spoolman
    # integration set up books its own use (even while disconnected: it sends its reports later), and Anycubic printers report no print state. _moon_run
    # sets book_ok for a Klipper printer that is none of these; anything else would count twice, so
    # its prints are only noted in Spooler's history ("record"), never sent to Spoolman.
    record = str(dev_id).startswith("auto-") and not state.get("book_ok")
    job = state.get("job") or {}
    gcode = job.get("gcode_state")
    if not gcode or _sources.source() != "spoolman" or not state.get("link") or _netprinters.usage_mode() == "off":
        return []
    events: list[tuple] = []
    if not state.get("loaded"):
        store = _peek_usage()
        if store is None:
            return []   # a booking holds usage.json: read on a later report
        state["loaded"] = True
        state["fresh"] = True
        state["run"] = _saved_run(dev_id, store, record)
        state["last"] = store["last"].get(dev_id)
        saved = state["run"]
        if saved and saved.get("record") and saved.get("ended"):
            # An interrupted history write or cleanup. Replay the original outcome even
            # when this report already names a new print or booking ownership changed.
            events.append(("end", dev_id, saved))
            state["last"], state["ended_id"], state["run"] = saved["job"], saved["id"], None
        elif record and saved and gcode in LIVE_STATES and saved.get("id") in store["done"]:
            state["run"] = None   # an older completed active record without an end time
        elif saved and not saved.get("file"):
            events.append(("fetch", dev_id, saved))
    fresh = has_state and state.pop("fresh", False)
    pct = max(0, min(100, _live_updates._int(job.get("mc_percent"), 0)))
    ident = job_ident(job)
    run = state.get("run")
    # Another named print running where a named one was tracked: the tracked one ended between two reports (a
    # dropped link, a sleep, a printer queue). It is closed apart, not merged into the new one's booking.
    named = bool(ident["name"] or ident["file"])   # a finished PrusaLink print, a restarted Moonraker: no job named
    # Only a name, file or id both sides know, with different values: a first report after a restart may name the
    # print before its file, and that is still the saved run, not another print to book again.
    # A reprint of the same file while OrcaSlicer was closed shows only in its start time (Bambu LAN ids are "0").
    restarted = fresh and named and run is not None and \
        "" != run["job"].get("gcode_start_time", "") != ident["gcode_start_time"] != ""
    switched = run is not None and (gcode in LIVE_STATES or (fresh and named)) and (_other_job(run["job"], ident) or restarted)
    if switched:
        # The tracked print ended while the link was down and another one has run since.
        events.append(("end", dev_id, {**_ended(run, state["name"], "unknown", run["pct"], dev_id), "record": record}))
        state["run"] = run = None
        fresh = True   # the new print is picked up below, however far along it is
    if run is None:
        if fresh and named and gcode in ("FINISH", "FAILED") and state.get("last") and not same_job(state["last"], ident):
            events.append(("missed", dev_id, {"job": ident, "printer": state["name"], "ended": time.time(),
                                              "origin": _spoolman_sync.origin_tag(_spoolman_sync.current_origin()[0]) if record else "",
                                              "result": "finished" if gcode == "FINISH" else "cancelled",
                                              "pct": pct, "link": state["link"], "record": record}))
        if gcode in ("IDLE", "FINISH", "FAILED"):
            state["idle_seen"] = True
        elif gcode in ("PREPARE", "RUNNING") and (state.get("idle_seen") or pct <= 2 or fresh):
            store = _peek_usage()
            if store is None:
                state["fresh"] = fresh   # a booking holds usage.json: started on a later report
                return events
            new = state.get("idle_seen") or pct <= 2
            state["idle_seen"] = False
            twin = _saved_run(dev_id, store, record, ident)
            # A history worker can still be finishing the previous run of this same file.
            if twin is not None and not (record and twin.get("id") == state.get("ended_id")):
                # Another OrcaSlicer window already tracks this print: the same run, so it is booked once.
                state["run"] = dict(twin, pct=max(_live_updates._int(twin.get("pct"), 0), pct))
                plan = _netprinters.take_plan(dev_id) if new and not twin.get("plan") else None
                if plan:   # this window sliced the print: the run keeps its plan, whichever window books it
                    state["run"]["plan"] = plan
                    events.append(("save", dev_id, dict(state["run"])))
            else:
                plan = _netprinters.take_plan(dev_id) if new else None
                now = time.time()
                state["run"] = {"id": f"{dev_id}-{int(now)}", "start": now, "plan": plan, "file": None, "job": ident,
                                "name": str(job.get("subtask_name") or job.get("gcode_file") or "Print")[:80],
                                "trays": _loaded(state), "pct": pct, "late": not new,
                                "ask": _link_kind(dev_id) in _printers.ASK_ONLY,
                                # The Spoolman its tray spools belong to: booked only there (usage_finish).
                                "origin": _spoolman_sync.origin_tag(_spoolman_sync.current_origin()[0])}
                if record:
                    state["run"]["id"] = _observation_id(dev_id, state["run"]["origin"], ident, now)
                    state["run"]["u1_key"] = _u1history.job_key(dev_id, ident)
                    if has_state and gcode == "RUNNING" and state["run"]["u1_key"]:
                        state["run"]["u1_active_at"] = now
                events.append(("start", dev_id, dict(state["run"])))
        if not same_job(state.get("last"), ident) and (ident["name"] or ident["file"]):
            state["last"] = ident
            # A missed print's "last" is written by _missed after its check: written now, the check would read this
            # window's own note as another window's and drop the print.
            if not any(e[0] == "missed" for e in events):
                events.append(("last", dev_id, ident))
        return events
    if gcode in LIVE_STATES and pct <= RESTART_PCT and run["pct"] - pct >= RESTART_DROP:
        # Back near the start of the same file: cancelled and started again between two polls (Moonraker and
        # OctoPrint name no job id). The first attempt ends cancelled at its last percentage; the new one starts.
        state["run"], state["idle_seen"], state["ended_id"] = None, True, run["id"]
        events.append(("end", dev_id, {**_ended(run, state["name"], "cancelled", run["pct"], dev_id), "record": record}))
        return events + usage_track(dev_id, state, has_state)
    used_mm = job.get("mc_filament_mm")   # Klipper's millimetres extruded: kept for a cancelled print's share
    if isinstance(used_mm, (int, float)) and not isinstance(used_mm, bool):
        run["used_mm"] = max(run.get("used_mm") or 0.0, float(used_mm))
    if gcode in LIVE_STATES:
        # A report that leaves a field out (a file name not given yet, or no more) keeps what the run knew.
        merged = {**run["job"], **{k: v for k, v in ident.items() if v not in ("", "0")}}
        step = pct // 5 != run["pct"] // 5 or run["job"] != merged
        run["pct"] = max(run["pct"], pct)
        run["job"] = merged
        if record and not run.get("u1_key") and merged.get("file"):
            run["u1_key"] = _u1history.job_key(dev_id, merged)
            step = step or bool(run["u1_key"])
        # Only a real printing report can attest activity. Persist it with the progress checkpoints.
        if (step or fresh) and record and has_state and gcode == "RUNNING" and run.get("u1_key") \
                and run["u1_key"] == _u1history.job_key(dev_id, ident) \
                and _peers.same_origin(run.get("origin"), _spoolman_sync.current_origin()[0]):
            run["u1_active_at"] = time.time()
            step = True   # a new session can see the same percentage much later
        if step:
            events.append(("save", dev_id, dict(run)))
        return events
    if gcode not in ("FINISH", "FAILED", "IDLE"):
        return events
    state["run"], state["idle_seen"], state["ended_id"] = None, True, run["id"]
    state["last"] = ident if ident["name"] or ident["file"] else state.get("last")
    result = "finished" if gcode == "FINISH" else "cancelled"
    # Only a first FINISH on reopening can carry the saved observation into history.
    if fresh and record and gcode == "FINISH" and run.get("u1_active_at") and run.get("u1_key") \
            and run["u1_key"] == _u1history.job_key(dev_id, ident) \
            and _peers.same_origin(run.get("origin"), _spoolman_sync.current_origin()[0]):
        run["job"] = {**run["job"], "u1_active_at": run["u1_active_at"]}
    events.append(("end", dev_id, {**_ended(run, state["name"], result, max(run["pct"], pct), dev_id), "record": record}))
    return events


FTP_PORT = 990
JOB_DIRS = ("/", "/cache", "/model", "/sdcard", "/sdcard/cache", "/sdcard/model")
JOB_MAX = 1024 * 1024 * 1024
JOB_TRIES = 6
JOB_RETRY = 30.0


class _Ftps(ftplib.FTP_TLS):
    """Implicit FTPS; data connections reuse the control TLS session, which Bambu printers require."""

    def connect(self, host="", port=0, timeout=-999, source_address=None):
        self.host, self.port, self.timeout = host, port, timeout
        raw = socket.create_connection((host, port), timeout=timeout)
        self.af = raw.family
        try:
            self.sock = self.context.wrap_socket(raw, server_hostname=host)
        except BaseException:
            raw.close()
            raise
        self.file = self.sock.makefile("r", encoding=self.encoding)
        self.welcome = self.getresp()
        return self.welcome

    def ntransfercmd(self, cmd, rest=None):
        conn, size = ftplib.FTP.ntransfercmd(self, cmd, rest)
        if self._prot_p:
            try:
                conn = self.context.wrap_socket(conn, server_hostname=self.host, session=self.sock.session)
                if getattr(self, "pin", None) and not conn.session_reused:
                    _live_updates.check_pin(self.pin, FTP_PORT, conn)   # a new handshake on the data channel: checked too
            except BaseException:
                conn.close()
                raise
        return conn, size

    def pull(self, cmd: str, out, limit: int) -> None:
        # No TLS unwrap after the transfer: some printers never answer it.
        self.voidcmd("TYPE I")
        got = 0
        with self.transfercmd(cmd) as conn:
            while chunk := conn.recv(65536):
                got += len(chunk)
                if got > limit:
                    raise ValueError("The job file is too large")
                out.write(chunk)
        self.voidresp()


def _ftp_open(link: dict, pid: str) -> _Ftps:
    context = ssl.create_default_context()
    context.check_hostname = False
    context.verify_mode = ssl.CERT_NONE   # self-signed: trusted on first use instead (check_pin)
    ftp = _Ftps(context=context, timeout=15)
    try:
        ftp.connect(link["ip"], FTP_PORT, 15)
        ftp.pin = pid
        _live_updates.check_pin(pid, FTP_PORT, ftp.sock)   # before the access code goes out
        ftp.login("bblp", link["code"])
        ftp.prot_p()
    except BaseException:
        ftp.close()   # a wrong access code or a TLS failure: don't leave the socket to garbage collection
        raise
    return ftp


def job_names(job: dict) -> list[str]:
    file, name = job.get("file") or "", job.get("name") or ""
    names = [file.rsplit("/", 1)[-1]] if file.lower().endswith(".3mf") else []
    names += [f"{name}.gcode.3mf", f"{name}.3mf"] if name else []
    return [n.lower() for n in names if n.strip(".")]


def _find_job(ftp: _Ftps, job: dict) -> str | None:
    wanted = job_names(job)
    if not wanted:
        return None
    for folder in JOB_DIRS:
        out = io.BytesIO()  # a folder listing, capped at 4 MB below
        try:
            ftp.pull(f"NLST {folder}", out, 4 * 1024 * 1024)
        except (ftplib.Error, OSError, ValueError):
            continue
        out.seek(0)
        found = {line.rsplit("/", 1)[-1].lower(): line.rsplit("/", 1)[-1]
                 for line in out.read().decode("utf-8", "replace").splitlines() if line.strip()}
        for name in wanted:
            if name in found:
                return folder.rstrip("/") + "/" + found[name]
        jobs = sorted(n for n in found.values() if n.lower().endswith(".3mf"))
        if jobs:
            _core.log.info("Job files in %s: %s", folder, ", ".join(jobs[:20]))
    return None


def parse_slice(data: bytes, file: str = "") -> list[dict] | None:
    """Grams per filament slot for the printed plate, from Metadata/slice_info.config."""
    plates = []
    for plate in ET.fromstring(data).iter("plate"):
        meta = {m.get("key"): m.get("value") for m in plate.findall("metadata")}
        rows = []
        for item in plate.findall("filament"):
            try:
                grams = float(item.get("used_g") or 0)
            except ValueError:
                grams = 0.0
            n = _live_updates._int(item.get("id"), 0)
            if n > 0 and math.isfinite(grams) and grams > 0:  # "inf" or "nan" from a printer's file books nothing
                rows.append({"n": n, "grams": round(grams, 2), "preset": str(item.get("tray_info_idx") or ""),
                             "colour": _sources._hex6(item.get("color")), "material": str(item.get("type") or "")})
        if rows:
            plates.append((_live_updates._int(meta.get("index"), 0), rows))
    hint = re.search(r"plate_(\d+)", file)
    if hint:
        match = [rows for index, rows in plates if index == int(hint.group(1))]
        if match:
            return match[0]
    return plates[0][1] if len(plates) == 1 else None


WASTE_SUPPORT = ("support",)
WASTE_PURGE = ("prime tower", "wipe tower", "flush", "purge")


def parse_waste(lines) -> dict[int, tuple[float, float]]:
    """Support and purge share of each filament (1-based), from the plate G-code.

    A flush is only the bare "; FLUSH_START" / "; FLUSH_END" comment line. The same words also appear
    inside the printer's custom G-code templates that OrcaSlicer copies into the settings block
    (CONFIG_BLOCK, at the top or the end of the file); read as markers, they left the flush open and
    counted a whole single-colour print as purge. The settings block is skipped entirely."""
    tool, kind, flush, rel, last, config = 0, "model", False, False, 0.0, False
    sums: dict[int, list[float]] = {}
    for raw in lines:
        line = raw.decode("utf-8", "replace") if isinstance(raw, bytes) else raw
        if line.startswith(";"):
            low = line.lower()
            marker = low[1:].strip()
            if marker == "config_block_start":
                config = True
            elif marker == "config_block_end":
                config = False
            elif config:
                pass
            elif low.startswith((";type:", "; feature:")):
                name = low.split(":", 1)[1].strip()
                kind = ("support" if any(w in name for w in WASTE_SUPPORT)
                        else "purge" if any(w in name for w in WASTE_PURGE) else "model")
            elif marker == "flush_start":
                flush = True
            elif marker == "flush_end":
                flush = False
            continue
        if config:
            continue
        cmd = line.split(";", 1)[0].strip()
        if not cmd:
            continue
        head = cmd.split(None, 1)[0].upper()
        if head == "M83":
            rel = True
        elif head == "M82":
            rel = False
        elif re.fullmatch(r"T\d+", head) and int(head[1:]) < 255:
            tool = int(head[1:])
        elif head in ("G1", "G0", "G2", "G3", "G92"):
            m = re.search(r"\bE(-?\d*\.?\d+)", cmd, re.I)
            if not m:
                continue
            e = float(m.group(1))
            if head == "G92":
                last = e
                continue
            d = e if rel else e - last
            last = last if rel else e
            if d > 0:
                k = "purge" if flush else kind
                acc = sums.setdefault(tool + 1, [0.0, 0.0, 0.0])
                acc[(k == "support") + 2 * (k == "purge")] += d
    out = {}
    for n, (model, sup, pur) in sums.items():
        total = model + sup + pur
        if total > 0:
            out[n] = (round(sup / total, 4), round(pur / total, 4))
    return out


def _plate_gcode(box: zipfile.ZipFile, file: str) -> str | None:
    names = [n for n in box.namelist() if re.fullmatch(r"Metadata/plate_\d+\.gcode", n)]
    hint = re.search(r"plate_(\d+)", file)
    if hint and f"Metadata/plate_{hint.group(1)}.gcode" in names:
        return f"Metadata/plate_{hint.group(1)}.gcode"
    return names[0] if len(names) == 1 else None


def add_waste(items: list[dict], box: zipfile.ZipFile, file: str) -> None:
    name = _plate_gcode(box, file)
    if not name:
        return
    try:
        with box.open(name) as fh:
            waste = parse_waste(fh)
    except (OSError, ValueError, EOFError, zipfile.BadZipFile, zlib.error) as exc:
        _core.log.info("Could not read waste from the job G-code: %s", exc)
        return
    for item in items:
        if item["n"] in waste:
            item["ws"], item["wp"] = waste[item["n"]]
    _core.log.info("Waste from %s: %s", name, {n: waste[n] for n in sorted(waste)})


def fetch_job(link: dict, job: dict, pid: str) -> list[dict] | None:
    """Download the printing job's file over FTPS and read its filament use."""
    ftp = _ftp_open(link, pid)
    try:
        path = _find_job(ftp, job)
        if not path:
            _core.log.info("The job file wasn't found on the printer (looked for %s in %s)",
                     ", ".join(job_names(job)) or "nothing", ", ".join(JOB_DIRS))
            return None
        _core.log.info("Found the job file at %s", path)
        # A named file in Spooler's own folder, not tempfile.TemporaryFile(): that opens by descriptor, which
        # OrcaSlicer's audit hook asks about with no path to show.
        scratch = _core.tmp_name(_core.DATA_DIR / "job")   # this window's and thread's own
        scratch.parent.mkdir(parents=True, exist_ok=True)
        try:
            with open(scratch, "w+b") as out:
                ftp.pull(f"RETR {path}", out, JOB_MAX)
                out.seek(0)
                with zipfile.ZipFile(out) as box:
                    info = box.getinfo("Metadata/slice_info.config")
                    if info.file_size > 4 * 1024 * 1024:
                        return None
                    items = parse_slice(box.read(info), job.get("file") or "")
                    if items:
                        add_waste(items, box, job.get("file") or "")
        finally:
            scratch.unlink(missing_ok=True)
    finally:
        try:
            ftp.quit()
        except (ftplib.Error, OSError):
            ftp.close()
    return items


def _link_kind(dev_id: str) -> str:
    """'bambu', 'moonraker', 'prusalink', 'octoprint' or 'flashforge' for a live printer id."""
    link = (_live_updates._local.get(dev_id) or {}).get("link") or {}
    return link.get("kind") or ("moonraker" if str(dev_id).startswith("auto-") else "bambu")


def _try_fetch(dev_id: str, job: dict) -> list[dict] | None:
    link = (_live_updates._local.get(dev_id) or {}).get("link")
    if not link:
        return None
    if link.get("kind") == "flashforge":
        return None   # /detail names the file but offers no way to read it: the last slice gives the grams
    try:
        if link.get("kind") in _printers.NET_KINDS:
            return _netprinters.net_fetch_job(link, job, dev_id)
        if link.get("kind") == "moonraker":
            return _netprinters.moon_fetch_job(link, job)
        return fetch_job(link, job, dev_id)
    except _live_updates.CertChanged as exc:   # the card offers Printer replaced - trust new certificate
        # Kept apart from the status link, whose next report would show it "live" again over the refusal.
        _live_updates._cert_refused.add(dev_id)
        _core.log.warning("Could not read the job file from a printer: %s", exc)
        return None
    # A job file damaged in transfer raises zlib.error or EOFError, not BadZipFile; a cut-off download
    # IncompleteRead; a key changed mid-print NetAuthError.
    except (ftplib.Error, OSError, ValueError, KeyError, EOFError, zipfile.BadZipFile, zlib.error, ET.ParseError,
            http.client.HTTPException, _netprinters.NetAuthError) as exc:
        _core.log.warning("Could not read the job file from a printer: %s", exc)
        return None


def _store(change) -> None:
    try:
        with _netprinters._usage_lock:
            data = _netprinters.usage_load(strict=True)
            change(data)
            _netprinters.usage_save(data)
    except _core.LockBusy as exc:   # another window is booking: never out of the live loop
        _core.log.warning("Could not update %s: %s", _netprinters.USAGE_FILE.name, exc)
    except OSError:
        _core.log.exception("Could not write %s", _netprinters.USAGE_FILE)


def _job_fetch(dev_id: str, run_id: str) -> None:
    """Fetch the job file while the print runs, retrying through link drops."""
    for _ in range(JOB_TRIES):
        with _live_updates._live_lock:
            run = (_live_updates._live["printers"].get(dev_id) or {}).get("run")
            job = dict(run["job"]) if run and run["id"] == run_id else None
        if job is None:
            return
        items = _try_fetch(dev_id, job)
        if not items and dev_id in _live_updates._cert_refused:
            return   # not tried again against a refused certificate: the card asks the user
        if items:
            with _live_updates._live_lock:
                run = (_live_updates._live["printers"].get(dev_id) or {}).get("run")
                if run and run["id"] == run_id:
                    run["file"] = items
                    saved = dict(run)
                else:
                    saved = None
            if saved:
                def keep(d):   # only while the run is still the active one: an end in between dropped it for good
                    if (d["active"].get(dev_id) or {}).get("id") == run_id and run_id not in d["done"]:
                        d["active"][dev_id] = saved
                _store(keep)
            _core.log.info("Read the job file: %d slots", len(items))
            return
        time.sleep(JOB_RETRY)


def _missed(dev_id: str, info: dict) -> None:
    ident = info["job"]
    legacy_id = f"{dev_id}-" + re.sub(r"[^A-Za-z0-9]", "", "-".join(ident.values()))[:60]
    run = {"job": ident, "record": info.get("record"), "id": legacy_id}
    if run["record"]:
        run["ended"] = info.get("ended") or time.time()
        run["origin"] = info.get("origin") or _spoolman_sync.origin_tag(_spoolman_sync.current_origin()[0])
        if any(ident.get(k) not in (None, "", "0") for k in JOB_KEYS):
            run["legacy_id"] = legacy_id
        else:
            run["weak_id"] = True
        observed = run["ended"] if run.get("weak_id") else None
        run["id"] = _observation_id(dev_id + "-missed", run["origin"], ident, observed)
    with _netprinters._usage_lock.thread:   # a read: usage.json is replaced in one step
        data = _netprinters.usage_load()
        if run["id"] in data["done"]:
            return
        if run.get("legacy_id") and legacy_id in data["done"]:
            # Old markers carried no server. Keep their protection unless history
            # positively identifies the marker as belonging to a different server.
            old = next((e for e in _stats.hist_load(kept=data["prints"]) if _has_run(e, legacy_id)), {})
            owner, current = _peers.origin_key(old.get("origin")), _peers.origin_key(run["origin"])
            if not owner or not current or owner == current:
                return
    items = _try_fetch(dev_id, ident)
    if not items:
        _core.log.info("A print ended while Spooler was away and its job file couldn't be read")
        return   # not noted as last: a later start may read the file again (this session's state already has it)
    with _live_updates._live_lock:
        state = _live_updates._live["printers"].get(dev_id)
        trays = _loaded(state) if state else []
    run.update(plan=None, file=items, trays=trays, late=True, name=(ident["name"] or ident["file"] or "Print")[:80])
    run = _ended(run, info["printer"], info["result"], info["pct"], dev_id)
    if run.get("record"):
        _end(dev_id, run)   # retry a failed history or done write with the same id, time and file
        return
    if usage_finish(run, dev_id) is False:
        _core.log.warning("A print that ended while Spooler was away could not be saved; book it in Spoolman by hand")
        return
    _store(lambda d: d["last"].__setitem__(dev_id, ident))   # after usage_finish's check, as _end does


END_TRIES = 60      # about half an hour of END_RETRY: another window's long booking, a file locked for a while
END_RETRY = 30.0


def _end(dev_id: str, run: dict) -> None:
    # Finish first: if Orca closes in between, the saved run is picked up and finished again.
    # Not saved (another window held usage.json, or it couldn't be read or written): tried again here, with the run
    # as it ended, so a next print taking the printer's active slot can't lose it.
    if run.get("record"):
        run = {**run, "ended": run.get("ended") or time.time(),
               "u1_key": run.get("u1_key") or _u1history.job_key(dev_id, run.get("job") or {})}
    if not run.get("file") and dev_id and run.get("job"):
        # Read once: each try again would download the job file from the printer again (fetch=False below).
        run = {**run, "file": _try_fetch(dev_id, run["job"])}
    for attempt in range(END_TRIES):
        if usage_finish(run, dev_id, fetch=False) is not False:
            break
        if attempt + 1 < END_TRIES:
            time.sleep(END_RETRY)
    else:
        if run.get("record"):
            _core.log.warning("Could not save a print in history. Its usage is handled by another tool.")
        else:
            _core.log.warning("A print ended but could not be saved; book it in Spoolman by hand")
        return

    def drop(d):
        if (d["active"].get(dev_id) or {}).get("id") == run["id"]:
            d["active"].pop(dev_id)
        if run["result"] != "unknown":
            d["last"][dev_id] = run["job"]
    _store(drop)


def usage_orphan(dev_id: str, name: str, record: bool) -> None:
    """Finish the saved run of a printer removed mid-print as "unknown": it is never booked by itself, it waits
    in Recent bookings as Not booked for the user to book or dismiss. Says so when its filament use is unknown."""
    with _netprinters._usage_lock.thread:
        run = _netprinters.usage_load()["active"].get(dev_id)
    if not run:
        return
    if not (run.get("record") and run.get("ended")):
        if not record and not (run.get("file") or run.get("plan")):
            _plate_check.push_notice("warning", _i18n.tr(ORPHAN_TEXT, name=name))
        run = {**_ended(run, name, "unknown", run["pct"], dev_id), "record": record}
    # No dev_id: the printer is gone, so its job file is not fetched.
    if usage_finish(run) is False:
        return

    def drop(d):
        if (d["active"].get(dev_id) or {}).get("id") == run["id"]:
            d["active"].pop(dev_id)
    _store(drop)


ORPHAN_TEXT = "{name} was removed during a print; its filament use could not be booked."


def usage_event(kind: str, dev_id: str, data: dict) -> None:
    if kind in ("start", "save"):
        _store(lambda d: d["active"].__setitem__(dev_id, data))
    if kind in ("start", "fetch"):
        _filament_profiles.spawn(_job_fetch, dev_id, data["id"])
    elif kind == "last":
        _store(lambda d: d["last"].__setitem__(dev_id, data))
    elif kind == "end":
        _filament_profiles.spawn(_end, dev_id, data)
    elif kind == "missed":
        _filament_profiles.spawn(_missed, dev_id, data)


def spool_word(sid: object, spool: dict | None = None) -> str:
    """A spool as the user knows it, for "Spool {spool} ...": its maker and filament name, else maker and material,
    looked up in the cached list when not given; "(no name)" when it has none of them."""
    if spool is None and sid is not None:
        spool = _moonraker._spool_by_id(sid, _core._spool_cache["spools"] or [])
    filament = (spool or {}).get("filament") or {}
    vendor = (filament.get("vendor") or {}).get("name") or "" if isinstance(filament.get("vendor"), dict) else ""
    what = filament.get("name") or filament.get("material") or ""
    # Never its Spoolman id (the owner's rule for every page and message): a spool with no name is said to have none.
    return " ".join(part for part in (vendor, what) if part) or _i18n.tr("(no name)")


def _spool_label(spool: dict) -> str:
    """A spool named on its own (a notice, a booking row): spool_word, or "Spool without a name"."""
    word = spool_word(spool.get("id"), spool)
    return word if word != _i18n.tr("(no name)") else _i18n.tr("Spool without a name")


def tray_identity(tray: dict | None) -> dict:
    """What match_spool reads of a tray: its tag and the spool id it reports. Empty when it has neither."""
    return {k: tray[k] for k in ("tag_uid", "tray_uuid", "spool_id") if tray and tray.get(k) not in (None, "")}


def usage_finish(run: dict, dev_id: str = "", fetch: bool = True) -> bool | None:
    """Work out each slot's spool and grams, then ask or book. Each run is booked once. False when nothing was
    saved (another OrcaSlicer window held usage.json, or it couldn't be read or written): the caller keeps the run
    to finish again."""
    with _netprinters._usage_lock.thread:   # a read: usage.json is replaced in one step
        if run["id"] in _netprinters.usage_load()["done"]:
            return
    items = run.get("file") or (_try_fetch(dev_id, run["job"]) if fetch and dev_id and run.get("job") else None)
    src = "file" if items else "slice"
    # A print booked elsewhere is noted from its own job file only: the last slice may be another print.
    items = items or (None if run.get("record") else run.get("plan"))
    if not items:
        if run.get("record"):
            _u1history.note_u1_prints()   # the controller's confirmed weights need no job file
            return
        _core.log.info("A print ended but its filament use is unknown")
        if run["result"] == "unknown":
            return
        src = "none"   # listed anyway, one slot with no grams: the user enters them and picks the spool (owner, SPL-009)
    url = _spoolman_sync.current_origin()[0]
    origin = _spoolman_sync.origin_tag(url)
    # Started under another Spoolman (Settings changed mid-print): its tray spools are that server's, so none is
    # matched here and the entry keeps that server's origin, booked only there (usage_book refuses it elsewhere).
    moved = isinstance(run.get("origin"), str) and bool(run["origin"]) and run["origin"] != origin
    if moved:
        origin = run["origin"]
    listed = _plate_check.plate_spools(url) if url and url != _sources.BAMBU_KEY and not moved else None
    spools = listed or []
    by_id = {sp.get("id"): sp for sp in spools}
    share = run["pct"] / 100 if run["result"] == "cancelled" else 1.0
    total_mm = items[0].get("total_mm") if items and isinstance(items[0], dict) else None
    if run["result"] == "cancelled" and run.get("used_mm") and total_mm:
        # What Klipper extruded against the file's total, not the position in the file (owner, SPL-061).
        share = min(1.0, run["used_mm"] / total_mm)
    rows = []
    # Printers whose slots take a spool by hand on the Printer tab ("<printer> A<n>"): Bambu on Live Link, Flashforge.
    bambu = any(p["id"] == run.get("printer_id") and not p.get("auto") and (p.get("type") or "bambu") in ("bambu", "flashforge")
                for p in _printers.printers_cfg())
    tied = False
    if not items:
        rows.append({"slot": 1, "grams": None, "preset": "", "material": "", "colour": "", "spool": None, "how": "",
                     "label": "", "state": "open", "error": ""})
    for item in items or []:
        tray, fits = _run_fit(run, item, len(items))
        spool = _netprinters.match_spool(tray, spools)
        # "rfid" only for a tag match: a spool id the printer reports (a Klipper lane, a toolhead assigned on its
        # card) is "id", which the page shows without the RFID chip.
        by_tray_id = spool is not None and bool(tray) and tray.get("spool_id") not in (None, "") and \
            _moonraker._spool_by_id(tray["spool_id"], [spool]) is spool
        how = ("id" if by_tray_id else "rfid") if spool else ""
        if spool is None and bambu and tray and (tray.get("tray_type") or tray.get("tray_color")):   # no RFID match: the hand-linked spool
            spool = _live_updates.bambu_linked(spools, str(run.get("printer") or ""), _live_updates._int(tray.get("key")))
            how = "link" if spool else ""
        # A duplicate at finish could name the first match using the last row in by_id.
        if spool and _moonraker._duplicate_spool_id(spool["id"], spools):
            spool, how = None, ""
        # History-only estimates retain file precision. Stock adjustments use Spoolman's tenths.
        grams = round(item["grams"] * share, 2 if run.get("record") else 1)
        if grams <= 0:
            continue
        tied = tied or (tray is None and fits > 1)   # only a slot that used filament holds the print
        rows.append({"slot": item["n"], "grams": grams, "preset": item["preset"], "material": item["material"],
                     "colour": item["colour"], "spool": spool["id"] if spool else None,
                     "how": how, "label": _spool_label(by_id[spool["id"]]) if spool else "",
                     "state": "open", "error": "", **{k: item[k] for k in ("ws", "wp") if k in item},
                     # Spoolman didn't answer: the tray's tag and spool id are kept to match when booking.
                     **({"tray": tray_identity(tray)} if spool is None and listed is None and tray_identity(tray) else {})})
    late = bool(run.get("late")) or run["result"] == "unknown" or moved
    entry = {"id": run["id"], "printer": run["printer"], "printer_id": run.get("printer_id") or "", "name": run["name"], "result": run["result"],
             "pct": run["pct"], "time": time.time(), "rows": rows, "late": late, "src": src, "state": "pending",
             "origin": origin,  # the Spoolman these spool ids belong to; only booked there
             "job": run.get("job") or {}, **({"start": run["start"]} if isinstance(run.get("start"), (int, float)) else {})}
    if run.get("record"):
        entry["time"] = run.get("ended") or entry["time"]
        entry["u1_key"] = run.get("u1_key") or _u1history.job_key(dev_id, entry["job"])
        if entry["u1_key"]:   # a receipt can replace the displayed time before another window reports this finish
            entry["job"] = {**entry["job"], "observed_end": entry["time"]}
        waiting = listed is None and bool(url) and url != _sources.BAMBU_KEY and not moved and run["result"] != "unknown"
        if waiting:
            _u1history.note_u1_prints()
        # The history takes only a unique active spool: a repeated id names and prices no confirmed row (by_id above
        # keeps the last copy, which is for the tray match and the live rows, both guarded).
        return _record(run, entry, _peers._history_spools(spools)[0], waiting)
    try:
        with _netprinters._usage_lock:
            data = _netprinters.usage_load(strict=True)
            if run["id"] in data["done"]:
                return
            data["done"] = [run["id"]] + data["done"][:USAGE_DONE - 1]
            if _noted_elsewhere(data, run, entry["printer_id"]) or _twin_entry(data, run, entry["printer_id"]):
                _netprinters.usage_save(data)
                _core.log.info("A print ended that another OrcaSlicer window already noted; not booked again")
                return
            if rows:
                data["prints"] = _netprinters.keep_prints([entry] + [e for e in data["prints"] if e.get("id") != entry["id"]])
            _netprinters.usage_save(data)
    except _core.LockBusy as exc:
        _core.log.warning("A print ended but %s; it is kept to finish later", exc)
        return False
    except OSError:
        # Not saved: the caller keeps the run (active in usage.json) to finish again, never drops it here.
        _core.log.exception("Could not write %s; the print is kept to finish later", _netprinters.USAGE_FILE)
        return False
    if not rows:
        return
    _core.log.info("A print ended (%s, %d%%, grams from the %s): %d slots to book", run["result"], run["pct"],
             "job file" if src == "file" else "last slice", len(rows))
    ask_only = bool(run.get("ask")) or (bool(dev_id) and _link_kind(dev_id) in _printers.ASK_ONLY)
    if tied:   # a slot two trays fit equally: the whole print waits for the user's pick, nothing booked before
        _core.log.info("Two trays match a slot of %s; it waits for a spool to be picked", entry["id"])
    elif _netprinters.usage_mode() == "auto" and run["result"] == "finished" and not late and not ask_only and src == "file":
        # Grams from the last slice only (no job file read) are an estimate: they wait to be confirmed (owner, SPL-004).
        try:
            notice = _editor.usage_book(entry["id"], None)
        except (_core.LockBusy, OSError) as exc:   # saved above: it waits in Recent bookings for the user to book
            _core.log.warning("Did not book %s automatically: %s", entry["id"], exc)
            return
        if notice:
            _core.log.warning("Booking %s: %s", entry["id"], notice)


def _record(run: dict, entry: dict, by_id: dict, waiting: bool = False) -> bool | None:
    """Note a print that u1control, Kobra Control or Moonraker books in Spoolman in Spooler's history
    only, so the Stats tab shows it. Nothing is sent to Spoolman."""
    rows = [dict(r, state="booked") for r in entry["rows"] if r["spool"] is not None]
    try:
        with _netprinters._usage_lock:
            data = _netprinters.usage_load(strict=True)
            if run["id"] in data["done"]:
                return
            history = _stats.hist_load(strict=True)
            paired = _u1history.pair_live({**entry, "rows": rows}, history)
            twin = _twin_in(history, entry, entry.get("printer_id") or "", run.get("legacy_id"))
            if twin or any(e.get("id") == run["id"] for e in history):
                _core.log.info("A print ended that another OrcaSlicer window already noted; not noted again")
                if twin and run.get("weak_id") and not paired.get("receipt"):
                    return   # another missed notification must not push a real run out of done
            elif waiting and not paired.get("receipt"):
                # A list outage is not proof that no spool was linked. The worker retries this same run.
                return False
            elif paired["rows"] and run["result"] != "unknown":
                # Keep the file and observed finish with the active run. A retry after a restart
                # still belongs to this receipt, even if the worker resumes much later.
                dev_id = entry["printer_id"]
                active = data["active"].get(dev_id)
                missed = run.get("weak_id") or run.get("legacy_id")
                if (isinstance(active, dict) and active.get("id") == run["id"]) or (active is None and missed):
                    data["active"][dev_id] = {**(active or {}), **run, "ended": entry["time"]}
                _netprinters.usage_save(data)
                _stats.hist_note(paired, by_id)
            data["done"] = [run["id"]] + data["done"][:USAGE_DONE - 1]
            _netprinters.usage_save(data)
    except _core.LockBusy as exc:
        _core.log.warning("A print ended but %s; it is kept to note later", exc)
        return False
    except OSError:
        _core.log.exception("Could not note a print in Spooler's history")
        return False
    _core.log.info("A print ended (%s, %d%%), booked by another tool: %d slots noted in the history",
                   run["result"], run["pct"], len(rows))


def spoolman_use(spool_id: int, grams: float) -> None:
    _spoolman_sync.spoolman_call("PUT", f"spool/{int(spool_id)}/use", {"use_weight": round(grams, 1)})
    _core._spool_cache["time"] = float("-inf")


def spoolman_unuse(spool_id: int, grams: float) -> None:
    """Add grams back in one step on Spoolman's side (used_weight + -grams, clamped at 0), so use
    booked meanwhile by anything else isn't lost. Only for SPOOLMAN_ATOMIC_USE and newer."""
    _spoolman_sync.spoolman_call("PUT", f"spool/{int(spool_id)}/use", {"use_weight": -round(grams, 1)})
    _core._spool_cache["time"] = float("-inf")


def maybe_applied(exc: Exception) -> bool:
    """Whether a failed Spoolman write may still have been applied: a timeout or dropped
    connection after sending, or a server error. A refusal (4xx), a refused connection, an
    unknown host or a check before sending means it certainly wasn't."""
    if isinstance(exc, _spoolman_sync.NotSent):
        return False
    if isinstance(exc, urllib.error.HTTPError):
        return exc.code >= 500
    if isinstance(exc, urllib.error.URLError):
        return not (getattr(exc, "not_sent", False) or isinstance(exc.reason, (ConnectionRefusedError, socket.gaierror)))
    return True


def _spoolman_error(exc: Exception) -> str:
    if isinstance(exc, urllib.error.HTTPError):
        return _i18n.tr("Spoolman refused it (HTTP {code})", code=exc.code)
    if isinstance(exc, OSError):  # URLError, a bare timeout, a dropped connection
        return _sources.unreachable(exc)
    if isinstance(exc, RuntimeError):
        return str(exc)  # Spooler's own refusals (NotSent and the like), already a translated sentence
    _core.log.warning("Spoolman's answer: %r", exc)
    return _i18n.tr("Spoolman didn't answer as expected.")


def u1_bound(location: object) -> bool:
    """Whether a Spoolman location is a u1control toolhead binding ("<printer name> T<n>")."""
    found = re.search(r"\st(\d+)\s*$", str(location or ""), re.I)
    if not found:
        return False
    # Every U1 name Spooler knows (its presets' and the ones U1 Control publishes) binds; a name another plugin
    # publishes for its printer (Kobra Control's) never does, even when it ends in "U1".
    u1 = tuple(n for _, n in _peers._peer["locations"].get(_peers.U1CONTROL) or [])
    names = tuple(n for p in _filament_profiles._ui_snap.get("printers") or [] for n in _peers.location_names(p["target"])) + u1
    return _moonraker._bound_here(location, names, int(found.group(1)), _peers.location_others("")) > 0


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import core as _core  # noqa: E402
from . import editor as _editor  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import netprinters as _netprinters  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import printers as _printers  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
from . import stats as _stats  # noqa: E402
from . import u1history as _u1history  # noqa: E402
