# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Files shared with u1control and Kobra Control: links, presence and stock."""

import hashlib
import json
import os
import re
import threading
import time
import urllib.parse
from collections import Counter
from pathlib import Path

from . import mesh as _mesh  # noqa: I001 - the foundation's plugin mesh (python/mesh.py, copied by embed_ui.py)

# --- Files shared with u1control --------------------------------------------------------
# u1control (github.com/bloodf/u1control) runs the Snapmaker U1 from OrcaSlicer and reads these
# from <OrcaSlicer data folder>/spooler/, so both plugins pick the same preset for a spool and
# only one of them changes the plate's slots:
#   profiles.json:   {"version": 1, "updated": <unix s>,
#                     "filaments": {"<filament id>": {"<printer label>": "_local/spooler/<preset>"}},
#                     "spools": {"<spool id>": {"<printer label>": "_local/spooler/<preset>"}}}
#                    "spools" is there only with presets per spool: each spool's own preset, which readers
#                    use before the filament's. "ids": {"_local/spooler/<preset>": "<filament_id>"}, the
#                    filament_id of each standalone preset, which OrcaSlicer's plugin API doesn't show:
#                    printer agents report it so OrcaSlicer's sync from AMS loads that preset.
#   keep_slots.json: {"active": true, "printer": "<label>", "ts": <unix s>} while Keep Slots Synced
#                    runs, refreshed every pass; {"active": false, "ts": ...} once it stops.
BRIDGE_PROFILES = "profiles.json"
BRIDGE_KEEP = "keep_slots.json"
_bridge: dict = {"profiles": None}


def bridge_dir() -> Path:
    """<OrcaSlicer data folder>/spooler, where u1control looks for these files."""
    root = _filament_profiles._orca_data_dir()
    return root / _filament_profiles.PROFILE_BUNDLE if root else _core.DATA_DIR


def profile_map(by_key: dict, printers: list[dict]) -> dict:
    """{"<filament id>": {"<printer label>": "_local/spooler/<preset>"}} for every generated preset;
    with presets per spool, the preset of the filament's lowest-numbered spool on that printer."""
    labels = {p["target"]: p["label"] for p in printers}
    out: dict = {}
    # Per filament as before (filament id as text, then printer), so profiles.json doesn't change.
    for key, name in sorted(by_key.items(), key=lambda item: (str(item[0][0]), item[0][1], str(item[0][2] if len(item[0]) > 2 else "").zfill(12))):
        if key[1] in labels:
            out.setdefault(str(key[0]), {}).setdefault(labels[key[1]], _filament_profiles.PROFILE_PREFIX + name)
    return out


def spool_map(by_key: dict, printers: list[dict]) -> dict:
    """{"<spool id>": {"<printer label>": "_local/spooler/<preset>"}} for presets made per spool; {} otherwise."""
    labels = {p["target"]: p["label"] for p in printers}
    out: dict = {}
    for key, name in sorted(by_key.items(), key=lambda item: str(item[0][2] if len(item[0]) > 2 else "").zfill(12)):
        if len(key) > 2 and key[1] in labels:
            out.setdefault(str(key[2]), {}).setdefault(labels[key[1]], _filament_profiles.PROFILE_PREFIX + name)
    return out


def publish_profiles(by_key: dict, printers: list[dict], files: dict | None = None) -> None:
    """Write profiles.json when the presets changed (or it is missing). Never raises."""
    doc = {"filaments": profile_map(by_key, printers)}
    spools = spool_map(by_key, printers)
    if spools:
        doc["spools"] = spools
    ids = {_filament_profiles.PROFILE_PREFIX + name: (files or {}).get(f"{name}.json", {}).get("filament_id")
           for name in sorted(by_key.values())}
    ids = {name: fid for name, fid in ids.items() if fid}
    if ids:
        doc["ids"] = ids
    path = bridge_dir() / BRIDGE_PROFILES
    if doc == _bridge["profiles"] and path.exists():
        return
    try:
        _filament_profiles._write_json(path, {"version": 1, "updated": int(time.time()), **doc})
        _bridge["profiles"] = doc
    except OSError as exc:
        _core.log.warning("Could not write %s: %s", path, exc)


def mark_keep_slots(active: bool, printer: str = "") -> None:
    """Tell u1control whether Keep Slots Synced owns the plate's slots. Never raises."""
    marker = {"active": True, "printer": printer, "ts": int(time.time())} if active else \
        {"active": False, "ts": int(time.time())}
    try:
        _filament_profiles._write_json(bridge_dir() / BRIDGE_KEEP, marker)
    except OSError as exc:
        _core.log.warning("Could not write %s: %s", BRIDGE_KEEP, exc)


def label_for_target(target: str) -> str:
    """Spooler's label for a printer ("Snapmaker U1"), from the last snapshot; "" when unknown."""
    return next((p["label"] for p in _filament_profiles._ui_snap.get("printers") or [] if p["target"] == target), "")


# --- Presence and stock for u1control, Kobra Control and the other companions --------------------------
# OrcaSlicer runs every plugin in one Python interpreter, so they meet in the foundation's plugin mesh (mesh.py): an
# in-memory registry of what each loaded plugin offers. Spooler joins as "spooler" with two capabilities:
#   "spool_source": {"v": 1, "source", "origin" (no user name or password), "gen", "count", "ts" (when read),
#                    "low_stock_grams", "rows": [stock rows, as stock.json's], "error"}, refreshed on every read;
#   "stock": {"v": 1}: it also writes stock.json for an older U1 Control or Kobra Control that asks through its file.
# A companion on the mesh is read from its entry: its "printers" ({"host", "name", "family", "connected", "link_name",
# and for "kobra-lan" "device", "boxes", "boxes_reported" and optional "holder"}) and "slot_links" ({"v": 1, "links": <unix ms>}).
# An older one is read from <data folder>/<plugin>/presence.json, as before:
#   {"schema": "orca-plugin-presence", "version": 1, "plugin": "spooler", "plugin_version": ...,
#    "session": <random per load>, "pid": <process>, "started", "ts": <unix s>, "state": "active"|"stopped", ...}
# which counts only when it is "active", fresh and of this process. Spooler still writes its own presence.json for
# those readers, but only from the leader window: two OrcaSlicer windows no longer take turns overwriting it, and
# one closing doesn't mark the other's stopped. While an older peer's tab shows the stock (its presence "wants" it),
# the leader writes <data folder>/spooler/stock.json from its Spoolman reads. Nothing is written to Spoolman or a
# printer for any of this.
PEER_SCHEMA = "orca-plugin-presence"
PEER_VERSION = 1
STOCK_SCHEMA = "spooler-stock"
STOCK_VERSION = 1
PEER_BEAT = 5.0
STOCK_EVERY = 30.0      # seconds between stock re-reads while a peer shows the stock
STOCK_ROWS = 2000
PEER_FILE = "presence.json"
STOCK_FILE = "stock.json"
U1CONTROL = "u1control"
KOBRACONTROL = "kobracontrol"
MESH_ID = "spooler"
KOBRA_FAMILY = "kobra-lan"   # a printer whose one MQTT client its plugin holds (Spooler never connects to it)
# Each plugin's presence carries "links": the time (unix ms) it last linked or unlinked a spool. Seeing a peer's
# move, the open page re-reads Spoolman at once; Spooler's own moves when its Printer tab assigns. Kobra Control's
# presence also names its printer ({"host", "name"}): its slot links use that name, which the user may have changed.
# Both may publish "locations": [{"host": <address as typed, "10.0.0.5" or "http://10.0.0.5:7125">, "name": <the
# printer name its slot links use>}], one per printer the plugin knows. Hosts are compared by host name only (no
# scheme or port). A card reads the name published for its own host first, and never binds a location named after
# another published printer (location_names, location_others).
PEER_LOCATIONS = 32     # printers read from one peer's "locations"
_peer: dict = {"session": "", "started": 0.0, "users": 0, "stop": None, "thread": None, "locations": {}, "transfers": {}, "listed": {},
               "seq": 0, "stock_at": 0.0, "served": None, "links": 0, "seen": {}, "kobra": None, "prints": None, "kobra_empty": set(),
               "mesh": None, "leader": False, "caps": {}}
_peer_lock = threading.Lock()


def public_url(url: str) -> str:
    """A Spoolman address without user name or password, for files other plugins read."""
    try:
        parts = urllib.parse.urlsplit(_sources.clean_url(url))
    except ValueError:
        return ""
    if not parts.hostname:
        text = _sources.clean_url(url)
        return "" if "@" in text else text   # never a user name and password typed without a host
    host = f"[{parts.hostname}]" if ":" in parts.hostname else parts.hostname
    try:
        port = f":{parts.port}" if parts.port else ""
    except ValueError:
        return ""
    return urllib.parse.urlunsplit((parts.scheme, host + port, parts.path, "", ""))


def peer_alive(doc: object, plugin: str, now: float | None = None) -> bool:
    """Whether a presence file is of `plugin`, running now in this OrcaSlicer process (the mesh's rule for files)."""
    now = time.time() if now is None else now
    return isinstance(doc, dict) and _mesh.legacy_state(doc, plugin, now, os.getpid()) == "running"


def _root() -> str:
    root = _filament_profiles._orca_data_dir()
    return str(root) if root else ""


def _handle() -> "_mesh.Mesh | None":
    """Spooler's handle on the mesh while its presence runs (start_presence to stop_presence), else None."""
    m = _peer["mesh"]
    if m is not None:
        m.root = _root()
    return m


def _view() -> "_mesh.Mesh":
    """A handle to read the mesh with: Spooler's own, or a reader's that never joins nor writes."""
    return _handle() or _mesh.Mesh(MESH_ID, _core.PLUGIN_NAME, _core.PLUGIN_VERSION, _root())


def _entry_doc(peer: "_mesh.Peer") -> dict:
    """A companion on the mesh, in the shape an older one's presence file has: "printers" (the ones whose MQTT
    client it holds), "locations" (the name each printer's slot links use) and "links" (its last link change)."""
    printers = [p for p in peer.printers if isinstance(p, dict)]
    held = []
    for p in printers:
        if p.get("family") == KOBRA_FAMILY:
            item = {k: p[k] for k in ("host", "device", "connected", "boxes", "boxes_reported", "holder") if p.get(k) is not None}
            held.append(item)
    links = peer.cap("slot_links", 1) or {}
    return {"printers": held, "locations": [{"host": p.get("host"), "name": p.get("link_name") or p.get("name")}
                                            for p in printers], "links": links.get("links")}


def _read_peer(plugin: str) -> dict | None:
    """What `plugin` publishes while it runs in this OrcaSlicer: its mesh entry (as _entry_doc) merged with its
    presence file when that is active, fresh and of this process (_merged), else, for an older version, that file
    alone. None otherwise. Never raises."""
    try:
        peer = _view().peer(plugin)
    except Exception:  # noqa: BLE001 - a companion's odd data must never stop Spooler
        _core.log.exception("Could not read %s on the plugin mesh", plugin)
        return None
    if peer is None or not peer.running:
        return None
    if peer.source != "memory":
        peer.legacy.pop("_transfers", None)  # Only the merge can establish a handover.
        return peer.legacy
    doc = None
    try:
        doc = _entry_doc(peer)
        file = _view()._legacy_peer(plugin)
        return _merged(doc, peer, file.legacy) if file is not None and file.running else doc
    except Exception:  # noqa: BLE001
        _core.log.exception("Could not read %s's presence", plugin)
        return doc   # unusable legacy data never releases a printer already held in memory


def _link_name(name: object) -> str:
    return " ".join(name.split())[:56] if isinstance(name, str) else ""


def _merged(doc: dict, peer: "_mesh.Peer", file: dict) -> dict:
    """A mesh companion's entry with what it still writes only to its presence file (U1 Control 0.33.0+ and Kobra
    Control 0.24.0+ join the mesh with just their printers and keep "wants", "links", "printer", the printers' slots
    and every saved printer's link name in the file). The mesh's value wins only where the mesh carries it."""
    out = {key: file[key] for key in ("wants", "printer") if key in file}
    out["links"] = doc["links"] if peer.cap("slot_links", 1) else file.get("links")
    held, listed = doc["printers"], file.get("printers")
    listed = listed if isinstance(listed, list) else []
    if file.get("session") != peer.session:
        # A previous session can still reserve MQTT, but cannot supply names or trays to its successor.
        reservations = [{"host": p.get("host"), "connected": False} for p in listed if isinstance(p, dict)]
        return {**doc, "printers": _merge_holds(held, reservations)}
    out["printers"] = _merge_holds(held, listed)
    locations = file.get("locations") if isinstance(file.get("locations"), list) else []
    hosts = {_hostname(item.get("host")) for item in locations if isinstance(item, dict)}
    # A peer writes the file before updating the mesh. A missing host whose name moved must not
    # reclaim it from the old display name, or start writing under its model during the handover.
    saved = peer_locations(file, peer.id)
    claims = {_moonraker._location_key(n) for _, n in saved}
    legacy = kobra_printer(file) if peer.id == KOBRACONTROL else None
    address = _hostname(legacy["host"]) if legacy else ""
    legacy_key = None
    if legacy and address and not any(same_host(address, h) for h, _ in saved):
        legacy_key = _moonraker._location_key(legacy["name"])
    out["locations"] = locations.copy()
    for item in doc["locations"]:
        host = _hostname(item.get("host"))
        if any(same_host(host, h) for h in hosts):
            continue
        key = _moonraker._location_key(_link_name(item.get("name")))
        if host and (key in claims or (key == legacy_key and not same_host(host, address))):
            out.setdefault("_transfers", []).append(host)
        else:
            out["locations"].append(item)
    return out


def companion_ids() -> list[str]:
    """The companions Spooler reads: its catalog list (u1control first, then kobracontrol), then any other plugin
    on the mesh that publishes printers. Nothing hard-coded beyond the foundation's catalog."""
    ids = list(_mesh.CATALOG.get(MESH_ID, {}).get("relevant", []))
    try:
        ids += [p.id for p in _view().peers() if p.printers and p.id not in ids]
    except Exception:  # noqa: BLE001
        _core.log.exception("Could not list the plugin mesh")
    return ids


def presence_doc(state: str = "active") -> dict:
    """The fields of Spooler's legacy presence.json besides the mesh's envelope (schema, version, plugin, session,
    pid, started, ts, state), which older U1 Control and Kobra Control versions read."""
    settings = _core.get_settings()
    src = _sources.parse_source(settings.get("spool_source"))
    return {"provides": {"stock": STOCK_VERSION}, "links": _peer["links"],
            "spoolman": {"source": src, "origin": public_url(settings.get("spoolman_url")) if src == "spoolman" else ""}}


def publish_presence(state: str = "active") -> bool:
    """Write presence.json for older readers when this window is the leader (mesh.sync_legacy); "stopped" only marks
    it so when it still names this window. True when written. Never raises."""
    m = _handle()
    if m is None or not m.root:
        return False
    try:
        if state == "stopped":
            return m.stop_legacy()
        _peer["leader"] = m.sync_legacy(presence_doc())
    except OSError as exc:
        _core.log.warning("Could not write %s: %s", PEER_FILE, exc)
        _peer["leader"] = False
    return _peer["leader"]


def peer_wants(plugin: str) -> dict | None:
    """A peer's stock request (its presence "wants", also for one on the mesh) while it runs and its tab shows the
    stock; else None."""
    doc = _read_peer(plugin)
    if doc is None:
        return None
    wants = doc.get("wants") if isinstance(doc.get("wants"), dict) else {}
    until = wants.get("stock_until")
    if not isinstance(until, (int, float)) or isinstance(until, bool) or until < time.time():
        return None
    request = wants.get("stock_request")
    return {"request": request if isinstance(request, int) and not isinstance(request, bool) else 0}


def stock_wants() -> dict | None:
    """The stock request of every peer that shows the stock now ("requests"), and the one stock.json
    echoes ("request": the first peer's, u1control before kobracontrol); None when none asks."""
    asks = {p: w["request"] for p in companion_ids() if (w := peer_wants(p)) is not None}
    return {"request": next(iter(asks.values())), "requests": asks} if asks else None


def peer_context() -> dict:
    """For the page: whether U1 Control runs in this OrcaSlicer now (its tab holds the printer and spool links).
    Read-only; never sends anything to a printer. Never raises."""
    try:
        return {"peers": {"u1control": _read_peer(U1CONTROL) is not None}}
    except Exception:  # noqa: BLE001 - a hint for the page, never worth failing the spool list
        return {"peers": {"u1control": False}}


def spools_message_extras(result: dict) -> dict:
    """Fields every "spools" message carries besides the list: the peer hint and, on a failed read, a stable
    error code ("read_failed") the page can word in its own language; the English "error" text stays."""
    extras = {**peer_context(), "refresh_s": _capabilities.refresh_secs()}
    if not result.get("ok", True) and "error_code" not in result:
        extras["error_code"] = "read_failed"
    return extras


def stock_row(spool: dict, limit: float, first: dict) -> dict:
    filament = spool.get("filament") if isinstance(spool.get("filament"), dict) else {}
    vendor = filament.get("vendor") if isinstance(filament.get("vendor"), dict) else {}
    remaining = spool.get("remaining_weight")
    multi = filament.get("multi_color_hexes")
    return {"id": spool.get("id"), "filament_id": filament.get("id"), "name": filament.get("name") or "",
            "vendor": vendor.get("name") or "", "material": filament.get("material") or "",
            "colour": filament.get("color_hex") or "", "colours": multi.split(",") if isinstance(multi, str) else [],
            "remaining": remaining, "initial": _filament_profiles._num(spool.get("initial_weight")) or _filament_profiles._num(filament.get("weight")), "location": spool.get("location") or "",
            "low": limit > 0 and isinstance(remaining, (int, float)) and remaining < limit,
            "use_first": first.get(filament.get("id")) == spool.get("id"), "u1_bound": _rfid.u1_bound(spool.get("location"))}


def source_cap(origin: tuple, rows: list | None, limit: float, error: str = "") -> dict:
    """The spool_source capability for a read of `origin` (rows None: not read yet)."""
    src = _sources.source() if origin[0] else ""
    return {"v": 1, "source": src, "origin": public_url(origin[0]) if src == "spoolman" else "", "gen": origin[1],
            "count": len(rows or []), "ts": time.time() if rows is not None else 0, "low_stock_grams": limit,
            "rows": rows or [], "error": error[:200]}


def publish_source(origin: tuple, rows: list | None, limit: float, error: str = "") -> None:
    """Publish the spool_source capability on the mesh (memory only, every read). rows None keeps the last rows
    when they are of this origin and generation. Never raises."""
    m = _handle()
    if m is None:
        return
    last = _peer["caps"].get("spool_source") or {}
    kept = rows is None   # no read now: the last one's time stays, so peers see how old the rows are
    if kept and (last.get("gen"), last.get("origin")) == (origin[1], public_url(origin[0])):
        rows, error = last.get("rows"), error or last.get("error") or ""
    cap = source_cap(origin, rows, limit, error)
    if kept and last.get("ts") and (last.get("gen"), last.get("origin")) == (cap["gen"], cap["origin"]):
        cap = {**cap, "ts": last["ts"]}
    if cap == last:
        return
    caps = {**_peer["caps"], "spool_source": cap, "stock": {"v": STOCK_VERSION}}
    try:
        m.update(caps=caps, wizard={"done": not _core.wizard_pending(), "version": 1})
        _peer["caps"] = caps
    except (RuntimeError, TypeError, ValueError):
        _core.log.exception("Could not publish Spooler's stock on the plugin mesh")


def publish_stock(url: str, spools: list | None, error: str = "", request: int | None = None) -> bool:
    """After a Spoolman read: publish it on the mesh, and write stock.json for an older u1control or kobracontrol
    while one runs and asks for it, from the leader window only. True when stock.json was written. Never raises."""
    origin = _spoolman_sync.current_origin()
    if origin[0] != _sources.clean_url(url):
        return False
    # Resolve IDs before ranking or truncating. A conflicting copy can be past the public row limit.
    by_id, _ = _history_spools(spools)
    live = [row for sid, row in by_id.items() if sid > 0]
    limit = _core.parse_low(_core.get_settings().get("low_stock_grams"))
    first = _core.use_first_id(live)
    rows = [stock_row(s, limit, first) for s in live[:STOCK_ROWS]]
    publish_source(origin, rows, limit, error)
    wants = stock_wants()
    m = _handle()
    if wants is None or m is None or not m.root or not (_peer["leader"] or publish_presence()):
        return False
    with _peer_lock:
        _peer["seq"] += 1
        seq = _peer["seq"]
    doc = {"schema": STOCK_SCHEMA, "version": STOCK_VERSION, "session": m.session, "seq": seq, "ts": time.time(),
           "origin": {"url": public_url(url), "gen": origin[1], "source": _sources.source()},
           "request": wants["request"] if request is None else request,
           "low_stock_grams": limit, "spools": rows}
    if error:
        doc["error"] = error[:200]
    try:
        _filament_profiles._write_json(bridge_dir() / STOCK_FILE, doc)
    except OSError as exc:
        _core.log.warning("Could not write %s: %s", STOCK_FILE, exc)
        return False
    _peer["stock_at"] = time.monotonic()
    return True


def refresh_stock(wants: dict) -> None:
    """Read Spoolman (read only: no fields are created) and publish the list for the peers."""
    _peer["served"] = wants["requests"]
    with _spoolman_sync.pinned_origin() as origin:
        if origin[0] in ("", _sources.BAMBU_KEY):
            # Not Spoolman: say so, so the peers can explain why there is no stock to show.
            m = _handle()
            if m is not None and m.root and (_peer["leader"] or publish_presence()):
                try:
                    _filament_profiles._write_json(bridge_dir() / STOCK_FILE, {
                        "schema": STOCK_SCHEMA, "version": STOCK_VERSION, "session": m.session, "seq": 0,
                        "ts": time.time(), "origin": {"url": "", "gen": origin[1], "source": _sources.source() if origin[0] else ""},
                        "request": wants["request"], "spools": []})
                except OSError as exc:
                    _core.log.warning("Could not write %s: %s", STOCK_FILE, exc)
            _peer["stock_at"] = time.monotonic()
            return
        result = _core.get_spools(origin[0])   # publishes through its hook when the read succeeds
        if not result.get("ok"):
            publish_stock(origin[0], [], result.get("error") or _i18n.tr("Spoolman could not be read"), wants["request"])
    # Read: the next one is due in STOCK_EVERY, whether stock.json was written or not (a window that isn't the
    # presence leader writes none, nor does a refused write), so Spoolman isn't read again on every 5 s beat.
    _peer["stock_at"] = time.monotonic()


def links_changed() -> None:
    """Spooler wrote a slot link: say so in its presence now, so U1 Control and Kobra Control re-read Spoolman."""
    _peer["links"] = int(time.time() * 1000)
    publish_presence()


def kobra_printer(doc: object) -> dict | None:
    """{"host", "name"} of the printer a running Kobra Control shows, from its presence; else None."""
    printer = doc.get("printer") if isinstance(doc, dict) else None
    if not isinstance(printer, dict):
        return None
    host, name = printer.get("host"), " ".join(str(printer.get("name") or "").split())[:56]
    return {"host": host.strip(), "name": name} if isinstance(host, str) and host.strip() and name else None


# Kobra 3/S1 printers take one MQTT client. While Kobra Control holds a printer (its presence lists it under
# "printers": [{"host", "device", "connected", "boxes"}], "boxes" being the printer's multiColorBox report), Spooler
# never logs in to it: it shows the slots Kobra Control reports (anycubic._kx_from_kobra). One connection per printer.
KOBRA_BOXES = 16


def _hostname(address: object) -> str:
    """A printer address as compared between plugins: its host name, with ":port" when the address gives one
    (scheme, case and path left out). "" when it isn't an address."""
    text = address.strip() if isinstance(address, str) else ""
    try:
        parts = urllib.parse.urlsplit(text if "://" in text else "http://" + text)
        host, port = parts.hostname or "", parts.port
    except ValueError:
        return ""
    if ":" in host:  # IPv6's last group is not a port
        host = f"[{host}]"
    return (f"{host}:{port}" if port else host) if text and host else ""


def same_host(a: str, b: str) -> bool:
    """Whether two _hostname values are one printer: the same host name, and the same port when both name one
    (SPL-136: two Moonraker instances on one Pi, 7125 and 7126, are two printers). A side that names no port
    matches any: each plugin may reach one device on its own port (Kobra Control's MQTT, Spooler's 18910)."""
    if not a or not b:
        return False
    host_a, _, port_a = a.rpartition(":") if a.rsplit(":", 1)[-1].isdigit() else (a, "", "")
    host_b, _, port_b = b.rpartition(":") if b.rsplit(":", 1)[-1].isdigit() else (b, "", "")
    return host_a == host_b and (not port_a or not port_b or port_a == port_b)


def _matching_holds(printers: list, host: str) -> list[dict]:
    """Prefer an exact host and port. Without a port there can be several candidates."""
    found = [p for p in printers if isinstance(p, dict) and same_host(_hostname(p.get("host")), host)]
    return [p for p in found if _hostname(p["host"]) == host] or found


def _merge_holds(held: list, listed: list) -> list[dict]:
    """Both sources reserve printers. Fill missing slot data only for an unambiguous match."""
    merged = []
    for p in held:
        matches = _matching_holds(listed, _hostname(p.get("host")))
        if len(matches) == 1 and _matching_holds(held, _hostname(matches[0]["host"])) == [p]:
            other = matches[0]
            # Kobra Control publishes the device ID only in the file. Conflicting IDs mean a handover.
            if p.get("device") and other.get("device") and p["device"] != other["device"]:
                p = {"host": p["host"], "connected": False}
            else:
                # Never revive old slots or a holder alongside a complete mesh report.
                if "boxes_reported" not in p and not isinstance(p.get("boxes"), list):
                    p = {**other, **p}
                if not p.get("device") and other.get("device"):
                    p = {**p, "device": other["device"]}
        merged.append(p)
    merged.extend(p for p in listed if isinstance(p, dict) and not _matching_holds(held, _hostname(p.get("host"))))
    return merged


def kobra_holds(address: str) -> dict | None:
    """{"connected", "device", "boxes", optional "boxes_reported" and "holder"} while a companion holds its MQTT
    client (Kobra Control: an older one's presence "printers", or a "kobra-lan" printer on the mesh), connected or
    still connecting; None when none does. A connected provider includes its slot names when known and a
    third-party provider also supplies "plugin". Never raises."""
    host = _hostname(address)
    if not host:
        return None
    for plugin in companion_ids():
        doc = _read_peer(plugin)
        if not isinstance(doc, dict) or not isinstance(doc.get("printers"), list):
            continue
        found = _held(doc, host, plugin)
        if found is not None:
            if found["connected"] and plugin != KOBRACONTROL:
                found["plugin"] = plugin
            return found
    return None


def _held(doc: dict, host: str, plugin: str) -> dict | None:
    matches = _matching_holds(doc["printers"], host)
    if not matches:
        return None
    if len(matches) != 1:
        return {"connected": False, "device": "", "boxes": []}   # reserved, but never guess whose slots to show
    held = matches[0]
    live = held.get("connected") is True
    boxes = held.get("boxes")
    report = {"connected": live, "device": str(held.get("device") or "")[:64],
              "boxes": boxes[:KOBRA_BOXES] if live and isinstance(boxes, list) else []}
    if live:
        # The mesh link_name is already in _entry_doc. Same-session file names take priority.
        address = _hostname(held["host"])
        names = tuple(n for h, n in peer_locations(doc, plugin) if same_host(h, host) and same_host(h, address))
        legacy = kobra_printer(doc) if plugin == KOBRACONTROL and not names else None
        if legacy and same_host(_hostname(legacy["host"]), host) and same_host(_hostname(legacy["host"]), address):
            names = (legacy["name"],)
        if any(same_host(address, h) for h in doc.get("_transfers", ())):
            report["names"] = None  # Keep the MQTT reservation and trays, but no link or model fallback.
        elif names:
            report["names"] = names
    if "boxes_reported" in held:
        reported = live and held["boxes_reported"] is True and isinstance(boxes, list)
        report["boxes_reported"] = reported
        if not reported:
            report["boxes"] = []
        # A hand-entered material is not a detected spool. No other holder data crosses to the page.
        holder = held.get("holder")
        if reported and not boxes and isinstance(holder, dict) and isinstance(holder.get("type"), str):
            material = " ".join(holder["type"].split())[:64]
            if material and "://" not in material:
                report["holder"] = {"type": material}
                color = holder.get("color")
                if isinstance(color, list) and len(color) == 3 and all(type(v) is int and 0 <= v <= 255 for v in color):
                    report["holder"]["color"] = color[:]
    return report


def kobra_source(held: dict) -> tuple:
    """Identity from the same publication as the trays, independent of changing slot contents."""
    return held.get("plugin", KOBRACONTROL), held.get("device", ""), held.get("names", ())


def watch_peer_links() -> None:
    """Re-read Spoolman when a companion says it changed a link (its "links" moved since the last beat), and keep
    the printer names each publishes for its slot links. Only the companions read now keep names: one that left or
    lists no printer drops out, so a printer that takes over its address never links under the gone printer's name."""
    moved = False
    docs = {pid: _read_peer(pid) for pid in companion_ids()}
    for plugin, doc in docs.items():
        links = doc.get("links") if isinstance(doc, dict) else None
        if isinstance(links, (int, float)) and not isinstance(links, bool):
            moved = moved or (plugin in _peer["seen"] and _peer["seen"][plugin] != links)
            _peer["seen"][plugin] = links
    locations, kobra, transfers = _slot_publications(docs)
    # Only a card never listed by its companion may borrow a model another host publishes.
    active = {_hostname(p["ip"]) for p in _moonraker._auto_printers}
    listed = {}
    for pid in (U1CONTROL, KOBRACONTROL):
        hosts = {h for h, _ in locations.get(pid, ())} | set(transfers.get(pid, ()))
        if pid == KOBRACONTROL and kobra:
            hosts.add(_hostname(kobra["host"]))
        listed[pid] = {h for h in active if h in _peer["listed"].get(pid, ()) or any(same_host(h, x) for x in hosts)}
    _peer.update(locations=locations, kobra=kobra, transfers=transfers, listed=listed)
    if moved:
        _core._spool_cache["time"] = float("-inf")
        _live_updates._ws_notify()


# Kobra Control books its own prints in Spoolman and lists each one it booked in <data folder>/kobracontrol/prints.json
# (the last 200): {"schema": "kobracontrol-prints", "version": 1, "prints": [{"id", "finished_at": <unix s>, "file",
# "printer", "model", "spoolman": <origin>, "slots": [{"slot", "grams", "spool": <id or null>}]}]}. With
# "confirmed_slots": true a later snapshot can add confirmations to that print. Spooler never books them.
KOBRA_PRINTS = "prints.json"
KOBRA_PRINTS_SCHEMA = "kobracontrol-prints"
KOBRA_PRINTS_MAX = 200   # the contract's "last 200": a longer list is not read past them
_KOBRA_UUID = re.compile(r"kobra-[0-9a-fA-F]{32}")


def _kobra_id(value: str) -> str:
    """UUID aliases must also collide with an older, case-preserving history id."""
    return value.lower() if _KOBRA_UUID.fullmatch(value) else value


def _kobra_slots(slots: object) -> dict | None:
    """Validate a whole snapshot, including unlinked positions, before accepting any additions."""
    if not isinstance(slots, list) or len(slots) > 32:
        return None
    positions = {}
    for row in slots:
        if not isinstance(row, dict) or "spool" not in row:
            return None
        slot, spool, grams = row.get("slot"), row["spool"], row.get("grams")
        if type(slot) is not int or not 0 <= slot < 32 or slot in positions:
            return None
        if spool is not None and (type(spool) is not int or spool <= 0):
            return None
        if type(grams) not in (int, float) or not 0 < grams < 1e12 or round(grams, 2) != grams:
            return None
        positions[slot] = row
    return positions


def kobra_entry(rec: object) -> dict | None:
    """A history entry for one record of Kobra Control's prints.json, or None when it isn't one."""
    num = lambda v: isinstance(v, (int, float)) and not isinstance(v, bool) and 0 < v < 1e12  # noqa: E731
    if not isinstance(rec, dict) or not isinstance(rec.get("id"), str) or not rec["id"] or not num(rec.get("finished_at")):
        return None
    text = lambda v, n=80: " ".join(str(v).split())[:n] if isinstance(v, str) else ""  # noqa: E731
    entry = {"id": "kobra-" + rec["id"][:64], "time": rec["finished_at"], "name": text(rec.get("file")).rsplit("/", 1)[-1],
             "printer": text(rec.get("printer")) or text(rec.get("model")) or "Anycubic", "result": "finished", "pct": 100,
             "origin": text(rec.get("spoolman"), 2000)}
    if "confirmed_slots" in rec:
        if rec["confirmed_slots"] is not True or not _KOBRA_UUID.fullmatch(entry["id"]) or entry["time"] >= 32e9:
            return None
        fixed = [rec.get(k) for k in ("file", "printer", "model", "spoolman")]
        origin = origin_key(rec["spoolman"]) if isinstance(rec.get("spoolman"), str) else ""
        if not all(isinstance(v, str) for v in fixed) or not origin:
            return None
        positions = _kobra_slots(rec.get("slots"))
        if positions is None:
            return None
        # The display fields lose the path, long names and sometimes the model. Compare the originals
        # across restarts without copying the full file path or a private address to history.
        key = hashlib.sha256(json.dumps(fixed).encode("ascii")).hexdigest()
        rows = [{"slot": i, "spool": s["spool"], "grams": s["grams"]} for i, s in sorted(positions.items())]
        return {**entry, "id": entry["id"].lower(), "origin": origin, "kobra_key": key,
                "rows": [r for r in rows if r["spool"] is not None],
                "kobra_unlinked": [r for r in rows if r["spool"] is None]}
    slots = rec.get("slots") if isinstance(rec.get("slots"), list) else []
    rows = [{"spool": s["spool"], "grams": round(s["grams"], 2), "state": "booked", "label": "", "material": "", "colour": ""}
            for s in slots if isinstance(s, dict) and isinstance(s.get("spool"), int) and not isinstance(s["spool"], bool)
            and num(s.get("grams"))]
    return {**entry, "rows": rows}


def origin_key(url: object) -> str:
    text = str(url or "").strip()
    text = text if "://" in text else "http://" + text
    try:
        parts = urllib.parse.urlsplit(text)
        host, port, scheme = parts.hostname, parts.port, parts.scheme.lower()
    except ValueError:
        return ""
    if not host or scheme not in ("http", "https"):
        return ""
    port = "" if port in (None, {"http": 80, "https": 443}[scheme]) else f":{port}"
    return f"{scheme}://{f'[{host}]' if ':' in host else host}{port}{parts.path.rstrip('/')}"


def same_origin(a: object, b: object) -> bool:
    """Whether two Spoolman addresses are one, spelled as Kobra Control's normalize_origin does: scheme and host in
    lower case, "http://" when there is no scheme, the default port and a trailing "/" dropped, no credentials."""
    ka = origin_key(a)
    return bool(ka) and ka == origin_key(b)


def _history_spools(spools: list | None) -> tuple[dict, set]:
    """Only a unique active spool can supply stock, or a name and price for confirmed grams."""
    active = _core.active_spools(spools or [])
    counts = Counter(sid for row in active if isinstance(sid := row.get("id"), (int, float, str)))
    by_id = {row["id"]: row for row in active if type(row.get("id")) is int}
    # Match both integer keys used in history and text IDs used by the printer lookup.
    ambiguous = {sid for sid in by_id if counts[sid] + counts[str(sid)] > 1}
    for sid in ambiguous:
        del by_id[sid]
    return by_id, ambiguous


def note_kobra_prints() -> None:
    """Note Kobra Control's new finished prints in Spooler's history (history only, never booked). Reads the file
    again only when it changed; a print whose Spoolman is Spooler's waits until Spooler has read its spools."""
    root = _filament_profiles._orca_data_dir()
    if not root:
        return
    path = root / KOBRACONTROL / KOBRA_PRINTS
    try:
        stat = path.stat()
        stamp = (stat.st_mtime_ns, stat.st_size, stat.st_ino)  # replacements can share a timestamp
        if stamp == _peer["prints"]:
            return
        doc = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_stats._history_fields)
    except (OSError, ValueError, RecursionError):
        return
    if not isinstance(doc, dict) or doc.get("schema") != KOBRA_PRINTS_SCHEMA \
            or type(doc.get("version")) is not int or doc["version"] != 1 \
            or not isinstance(doc.get("prints"), list):
        _peer["prints"] = stamp
        return
    records = doc["prints"][-KOBRA_PRINTS_MAX:]
    # Count before filtering: a malformed or legacy twin still makes the owner ambiguous.
    ids = Counter(_kobra_id("kobra-" + r["id"][:64]) for r in records
                  if isinstance(r, dict) and isinstance(r.get("id"), str))
    entries = [e for e in map(kobra_entry, records) if e and ids[_kobra_id(e["id"])] == 1]
    own = _spoolman_sync.current_origin()[0]
    cache = _core._spool_cache.copy()
    spools = cache["spools"] if own and cache["url"] == own else None
    by_id, ambiguous = _history_spools(spools)
    # Never wait on the booking lock here (a booking holds it across Spoolman requests and this is the heartbeat):
    # another window or thread holding it means the next beat tries again.
    if not _netprinters._usage_lock.acquire(blocking=False):
        return
    done, skip = True, _peer.setdefault("kobra_empty", set())
    try:
        seen = set()
        if any("kobra_key" not in e for e in entries):
            # An unreadable history is not permission for a legacy print to replace a confirmed one.
            seen.update(_kobra_id(e["id"]) for e in _stats.hist_raw(strict=True)
                        if isinstance(e, dict) and isinstance(e.get("id"), str))
        notes, confirmed = [], []
        for entry in entries:
            legacy = "kobra_key" not in entry
            key = _kobra_id(entry["id"])
            if key in skip or (legacy and key in seen):
                continue
            if not entry["rows"]:
                if legacy:
                    skip.add(key)   # only legacy prints are final on first sight
                continue
            here = bool(own) and (legacy or own != _sources.BAMBU_KEY) and same_origin(own, entry["origin"])
            if here and (spools is None or (not legacy and any(r["spool"] in ambiguous for r in entry["rows"]))):
                done = False   # labels and costs come from Spooler's spool list: try again once it is read
                continue
            if legacy:
                # Legacy Stats filters compare Spooler's own spelling of the address.
                notes.append(({**entry, "origin": own if here else entry["origin"]}, by_id if here else {}))
            else:
                confirmed.append((entry, by_id if here else {}))
        if notes or confirmed:
            _stats.hist_note_many(notes, kobra=confirmed)   # one locked write for the whole backlog
    except OSError:
        _core.log.exception("Could not note Kobra Control's prints in Spooler's history")
        done = False
    finally:
        _netprinters._usage_lock.release()
    if done:
        _peer["prints"] = stamp


def peer_tick() -> None:
    """One heartbeat: say Spooler runs, follow the peers' link changes, and refresh the stock when a peer shows
    it. Never raises."""
    try:
        m = _handle()
        if m is not None:
            m.touch()
            for request in m.drain_inbox():
                mesh_request(request)
            origin = _spoolman_sync.current_origin()
            publish_source(origin, None, _core.parse_low(_core.get_settings().get("low_stock_grams")))
        publish_presence()
        watch_peer_links()
        note_kobra_prints()
        _u1history.note_u1_prints()
        wants = stock_wants()
        if wants is None:
            return
        due = time.monotonic() - _peer["stock_at"] >= STOCK_EVERY
        if due or wants["requests"] != _peer["served"]:
            refresh_stock(wants)
    except Exception:
        _core.log.exception("Presence for u1control and kobracontrol failed")


def mesh_request(request: dict) -> None:
    """A companion's request through the mesh mailbox, on Spooler's own heartbeat thread. "refresh": read Spoolman
    again now. Spooler is a tab, which OrcaSlicer 2.5.3 can't bring forward, so "open_window" and "wizard" are only
    logged."""
    if request.get("action") == "refresh":
        _core._spool_cache["time"] = float("-inf")
        _live_updates._ws_notify()
    else:
        _core.log.info("Plugin mesh: %s asked for %s, which Spooler's tab can't do", request.get("from"),
                       request.get("action"))


def start_presence() -> None:
    """Called from each Spooler capability's on_load (OrcaSlicer calls it whether or not the tab is
    enabled); the heartbeat runs until the last of them unloads."""
    with _peer_lock:
        _peer["users"] += 1
        if _peer["thread"] is not None:
            return
        m = _mesh.Mesh(MESH_ID, _core.PLUGIN_NAME, _core.PLUGIN_VERSION, _root(), foundation=_ui_build.UI_FOUNDATION,
                       log=_core.log.warning)
        m.ready()   # on_load comes after register_capabilities declared the permissions
        _peer.update(session=m.session, started=m.started, stop=threading.Event(), seq=0, stock_at=0.0, served=None,
                     mesh=m, leader=False, caps={})
        try:
            m.join(caps={"stock": {"v": STOCK_VERSION}}, page={"kind": "tab", "label": _core.PLUGIN_NAME},
                   wizard={"done": not _core.wizard_pending(), "version": 1})
        except (TypeError, ValueError):
            _core.log.exception("Could not join the plugin mesh")
        _guide.attach(m)
        stop = _peer["stop"]

        def beat():
            while not stop.wait(PEER_BEAT):
                peer_tick()
        publish_presence()   # visible from load on, not only after the first beat
        _peer["thread"] = threading.Thread(target=beat, name="spooler-presence", daemon=True)
        _peer["thread"].start()


def stop_presence() -> None:
    with _peer_lock:
        _peer["users"] = max(0, _peer["users"] - 1)
        if _peer["users"] or _peer["thread"] is None:
            return
        thread, stop = _peer["thread"], _peer["stop"]
        _peer.update(thread=None, stop=None)
    stop.set()
    if thread is not threading.current_thread():
        thread.join(2.0)
    m = _peer["mesh"]
    if m is not None:
        m.root = _root()
        m.leave()   # out of the registry, and presence.json marked stopped only when it still names this window
        _guide.attach(None)
    _peer.update(session="", mesh=None, leader=False, caps={})


def peer_locations(doc: object, plugin: str) -> list[tuple[str, str]]:
    """[(host name, printer name)] from a running peer's "locations" (as _read_peer gives it); [] for anything else."""
    items = doc.get("locations") if isinstance(doc, dict) else None
    out = []
    for item in items[:PEER_LOCATIONS] if isinstance(items, list) else []:
        host = item.get("host") if isinstance(item, dict) else None
        name = item.get("name") if isinstance(item, dict) else None
        if isinstance(host, str) and len(host) <= 256:
            host, name = _hostname(host), _link_name(name)
            if host and name:
                out.append((host, name))
    return out


def _published() -> list[tuple[str, str]]:
    return [pair for pairs in _peer["locations"].values() for pair in pairs]


def _slot_publications(docs: dict) -> tuple[dict, dict | None, dict]:
    locations = {pid: peer_locations(doc, pid) for pid, doc in docs.items()}
    transfers = {pid: doc["_transfers"] for pid, doc in docs.items() if doc and doc.get("_transfers")}
    return locations, kobra_printer(docs.get(KOBRACONTROL)), transfers


def slot_publications() -> tuple[dict, dict | None, dict]:
    """Read current names without advancing the heartbeat or consuming link-change signals."""
    return _slot_publications({pid: _read_peer(pid) for pid in companion_ids()})


def slot_locations(target: str, host: str, own: str = "", *, plugin: str | None = None,
                   fallback: str = "", source: tuple | None = None, publications: tuple | None = None) -> tuple[tuple, tuple, str]:
    """Read aliases, other printers' names and the write name from one set of publications.
    A card knows who supplies its slots. An address alone only identifies a single publisher."""
    here, key = _hostname(host), _moonraker._location_key
    if source is not None:
        plugin, _, reported = source
        if reported is None:
            return (), (), ""
        # Keep competing hosts from the tray publisher. Only current aliases can be shared.
        locations, kobra, transfers = slot_publications()
        pairs = locations.get(plugin, ())
        published = {key(n) for h, n in pairs if same_host(h, here)}
        locations[plugin] = [(h, n) for h, n in pairs if not same_host(h, here)]
        locations[plugin].extend((here, n) for n in reported)
        if plugin == KOBRACONTROL and kobra and same_host(_hostname(kobra["host"]), here):
            kobra = None  # The tray report already includes its legacy name.
    else:
        locations, kobra, transfers = publications or (_peer["locations"], _peer["kobra"], _peer["transfers"])
    if own:
        plugin = ""
    elif plugin is None:
        sources = [pid for pid, pairs in locations.items() if any(same_host(h, here) for h, _ in pairs)]
        if sources:
            plugin = sources[0] if len(sources) == 1 else ""
        elif kobra:
            plugin = KOBRACONTROL

    mine, others, foreign = [], [], set()
    for pid, pairs in locations.items():
        for h, name in pairs:
            if pid == plugin and same_host(h, here):
                mine.append(name)
            else:
                others.append(name)
                if plugin is not None and pid != plugin:
                    foreign.add(key(name))

    legacy = None
    if kobra and plugin == KOBRACONTROL:
        address = _hostname(kobra["host"])
        if same_host(address, here) or (not here and target and target_for_host(kobra["host"]) == target):
            if not mine:
                legacy = kobra["name"]
        elif here and address:
            others.append(kobra["name"])
    elif kobra and here:
        others.append(kobra["name"])
        foreign.add(key(kobra["name"]))
    if own:
        others += [p["name"] for p in _moonraker._auto_printers if not same_host(_hostname(p["ip"]), here)]
    # Preserve intentional names shared within one companion. A CANVAS card owns its C slots.
    local = {key(n) for n in mine} - foreign
    if source is not None:
        local &= published
    others = tuple(n for n in dict.fromkeys(others) if key(n) not in local and key(n) != key(own))
    if any(same_host(h, here) for h in transfers.get(plugin, ())):
        return (), others, ""
    taken = {key(n) for n in others}
    printer = next((p for p in _filament_profiles._ui_snap.get("printers") or [] if p["target"] == target), {})
    shared = own and any(not same_host(_hostname(p["ip"]), here) and target_for_host(p["ip"]) == target for p in _moonraker._auto_printers)
    # For named ACE slots only explicit aliases identify the printer. A model can belong to a departed peer.
    named_ace = bool(mine) and (source is not None or plugin == KOBRACONTROL)
    model = () if shared or named_ace else (printer.get("label"), printer.get("model"))
    if not mine and source is None and here not in _peer["listed"].get(plugin, ()):
        # An older peer may only list another host of this model. Never borrow a different source's name.
        taken -= {key(n) for n in model if n} - foreign
    names = tuple(n for n in dict.fromkeys((*mine, own, *model, legacy)) if n and key(n) not in taken)
    if not names and not named_ace and fallback and key(fallback) not in taken:
        names = (fallback,)
    write = next((n for n in (*mine, own) if n in names), names[-1] if names else "")
    return names, others, write


def location_names(target: str, host: str = "", own: str = "", *, plugin: str | None = None) -> tuple:
    return slot_locations(target, host, own, plugin=plugin)[0]


def location_others(host: str, own: str = "", *, plugin: str | None = None) -> tuple:
    return slot_locations("", host, own, plugin=plugin)[1]


def location_known(host: str, own: str = "") -> bool:
    """Clear only exact U1 links when any companion publishes printer names."""
    return bool(_published() or location_others(host, own))


def location_write(target: str, host: str = "", own: str = "", *, plugin: str | None = None) -> str:
    return slot_locations(target, host, own, plugin=plugin)[2]


def profile_sync(spools: list[dict], snapshot: dict | None, force: bool = False) -> dict:
    """Write and hot-reload the Spoolman filament presets. Never raises. force (Sync Presets)
    rewrites and reloads them even when nothing changed or a refused set is backing off."""
    if not snapshot:
        return dict(_filament_profiles._profiles)
    with _filament_profiles._profile_lock:
        root = _filament_profiles._orca_data_dir()
        try:   # Never raises: a filament Spooler can't make presets of must not stop the spool list
            unmatched: dict = {}
            files, by_key = _filament_profiles.profile_files(spools, snapshot, unmatched=unmatched)
            digest = _filament_profiles.profile_digest(files)
        except Exception as exc:
            _filament_profiles._profiles.update(error=str(exc))
            _core._report("Profile sync", str(exc), exc_info=True)
            return dict(_filament_profiles._profiles)
        failed, when = _filament_profiles._profiles["failed"]
        if not force and digest == failed and time.monotonic() - when < _filament_profiles.PROFILE_RETRY:
            return dict(_filament_profiles._profiles)
        try:
            if root is None:
                raise RuntimeError(_i18n.tr("OrcaSlicer's data folder was not found"))
            _filament_profiles._install_profiles(root, snapshot, files, digest, force)
            pinned = getattr(_spoolman_sync._op, "origin", None)
            if pinned is not None and not _spoolman_sync.origin_live(pinned):
                # Built from a source the settings left: its names must not map ids of the new one,
                # nor reach profiles.json. The next refresh builds them from the new source.
                raise _spoolman_sync.OriginChanged()
            _filament_profiles._profiles.update(names=by_key, count=len(files), error="", failed=("", 0.0),
                             gen=pinned[1] if pinned else None, unmatched=list(unmatched.values()))
            publish_profiles(by_key, snapshot.get("printers") or [], files)
            _core._report("Profile sync", None)
        except Exception as exc:
            _filament_profiles._profiles.update(error=str(exc), failed=(digest, time.monotonic()))
            _core._report("Profile sync", str(exc), exc_info=True)
        return dict(_filament_profiles._profiles)


# What the presets read of a spool: a weight, a location or a date moving does not change them.
PRESET_SPOOL_FIELDS = ("id", "archived", "price", "initial_weight", "extra", "filament")
_synced: dict = {"sig": None}   # what the presets were last built from, so an unchanged list doesn't build them again


def load_spools_synced(snapshot: dict | None, force: bool = False) -> dict:
    """The spool list, after syncing the filament profiles from it. For worker threads. A list and
    snapshot the presets were already built from skip the build (about a second with 2000 spools)."""
    with _spoolman_sync.pinned_origin() as origin:
        result = _sources.load_spools()
        # Spoolman's spools only: a refresh that outlived a switch to Bambu Cloud must not rebuild the presets from them.
        if result.get("ok") and snapshot and origin[0] not in ("", _sources.BAMBU_KEY):
            live = _core.active_spools(result["spools"])
            # Everything profile_files reads (the spools' PRESET_SPOOL_FIELDS). gen and project count reads, not content: the same presets read twice differ in them.
            seen = {key: value for key, value in snapshot.items() if key not in ("gen", "project")}
            used = [{key: spool.get(key) for key in PRESET_SPOOL_FIELDS} for spool in live]
            opts = _filament_profiles.presets_settings()
            inputs = [used, seen, opts, _filament_profiles.load_matches(_filament_profiles.matches_path())]
            if opts.get("per_spool"):   # a spool moved to another printer changes its presets
                loaded = _filament_profiles.loaded_targets(list(snapshot.get("printers") or []))
                inputs.append({key: sorted(value) for key, value in loaded.items()})
            sig = (origin[1], hashlib.sha256(json.dumps(inputs, sort_keys=True, default=str).encode("utf-8")).hexdigest())
            if not force and _synced["sig"] == sig and not _filament_profiles._profiles["error"]:
                state = dict(_filament_profiles._profiles)
            else:
                state = profile_sync(live, snapshot, force)
                _synced["sig"] = None if state["error"] else sig
            result["profiles"] = {"count": state["count"], "error": state["error"], "unmatched": state.get("unmatched", [])}
    return result


def cached_spools() -> dict | None:
    """A "spools" message from the last good list of the source in Settings (memory, else the file a
    restart left), or None. The page shows it at once and the read that follows replaces it."""
    origin = _spoolman_sync.current_origin()
    spools = _sources.listed_get(origin[0])
    if spools is None:
        return None
    return {"type": "spools", "ok": True, "cached": True, "spools": spools, "read_at": _sources._listed["at"],
            "origin": origin[1], "source": _sources.source()}


def fresh_spools(snapshot: dict | None, force: bool = False) -> dict:
    """load_spools_synced for a page: read again when the source changed while it ran, so a list
    from the old source never reaches a page that now shows the new one."""
    for _ in range(3):
        with _spoolman_sync.pinned_origin() as origin:
            result = load_spools_synced(snapshot, force)
        if _spoolman_sync.origin_live(origin):
            if result.get("ok"):
                _sources.listed_put(origin[0], result["spools"])
            # The page sends it back with card actions and bookings: ids picked from this list
            # are only written while this source is still the one in Settings.
            return {**result, "origin": origin[1]}
    return {"ok": False, "error": _i18n.tr("The spool source kept changing while loading; refresh to try again.")}


def start_preset_sync(post) -> None:
    """Sync Presets: read Spoolman now and rebuild every Spooler filament preset, even when nothing
    changed. Call it on the UI thread; post() gets {"type": "sent", "ok": ..., "text": ...}."""
    if _sources.source() != "spoolman":
        post({"type": "sent", "ok": False, "text": _i18n.tr("Syncing presets needs Spoolman as the source.")})
        return
    _filament_profiles._parent_cache["configs"] = {}  # read every parent's settings again: an updated one is copied anew
    snapshot = _moonraker.refresh_snapshot()
    if snapshot is None:
        post({"type": "sent", "ok": False, "text": _i18n.tr("Could not read OrcaSlicer's presets.")})
        return

    def worker():
        result = fresh_spools(snapshot, force=True)
        state = result.get("profiles") or {}
        if not result.get("ok"):
            ok, text = False, result.get("error") or _i18n.tr("Could not read Spoolman.")
        elif state.get("error"):
            ok, text = False, _i18n.tr("The filament presets were not rebuilt: {error}", error=state["error"])
        else:
            ok, text = True, synced_text(state.get("count", 0), state.get("unmatched") or [])
        post({"type": "sent", "ok": ok, "text": text})

    _filament_profiles.spawn(worker)


UNMATCHED_SHOWN = 5   # filaments Sync Presets names when some got no preset; the log has them all


def synced_text(count: int, unmatched: list[str]) -> str:
    """Sync Presets' result: the presets made, then the filaments left out of a printer for having no OrcaSlicer
    preset of their material there (#237: HT-PLA got none and nothing said so)."""
    text = _i18n.tr("Synced {count} filament presets from Spoolman.", count=count)
    if not unmatched:
        return text
    _core.log.info("No usable parent preset on one or more printers for: %s", ", ".join(unmatched))
    names = _plate_check._join(unmatched) if len(unmatched) <= UNMATCHED_SHOWN else \
        _i18n.tr(", ").join(unmatched[:UNMATCHED_SHOWN]) + \
        _i18n.tr(" (+{count} more, see the log)", count=len(unmatched) - UNMATCHED_SHOWN)
    return _i18n._sentences([text, _i18n.tr(
        "No preset was made on one or more printers for these filaments, as OrcaSlicer has no preset of their "
        "material there: {names}. Pick a base preset for their material in Settings > Presets > Advanced tuning.",
        names=names)])


def target_for_host(host: str) -> str:
    """The system printer preset a printer address belongs to, from the last snapshot."""
    printers = _filament_profiles._ui_snap.get("printers") or []
    for printer in printers:
        if host in printer["hosts"]:
            return printer["target"]
    # An address as typed ("10.0.0.5", as Kobra Control publishes it) for a preset's http://10.0.0.5.
    name = _hostname(host)
    return next((p["target"] for p in printers if name and any(same_host(_hostname(h), name) for h in p["hosts"])), "")


def profile_for_spool(spool: dict | None, target: str) -> str:
    """The preset name OrcaSlicer knows a spool by on one printer, or ''. With presets per spool,
    only the spool's own: one its Use with leaves out has none there. A spool linked to your own
    preset (orca_filament_preset) has that one on each printer it fits (link_fits)."""
    linked = _filament_profiles.spool_link(spool, target, _filament_profiles._ui_snap)
    if linked:
        return linked
    fid = ((spool or {}).get("filament") or {}).get("id")
    names = _filament_profiles._profiles["names"]
    name = names.get((fid, target, (spool or {}).get("id"))) or names.get((fid, target))
    return _filament_profiles.PROFILE_PREFIX + name if name else ""


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import capabilities as _capabilities  # noqa: E402
from . import core as _core  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import guide as _guide  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import netprinters as _netprinters  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
from . import stats as _stats  # noqa: E402
from . import u1history as _u1history  # noqa: E402
from . import ui_build as _ui_build  # noqa: E402
