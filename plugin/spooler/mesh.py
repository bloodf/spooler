"""The plugin mesh: which companion plugins run in this OrcaSlicer, what they offer,
and a mailbox to ask them for something. Shared by every Orca plugin of the family.

Standard library only, no `orca` import, like filmatch.py. It ships in @orca-plugins/ui-foundation as python/mesh.py;
each plugin's build copies it into its own package. Edit it here, release a tag, then bump the plugins.

Two layers, one Peer object (docs: PLUGIN-MESH-DESIGN, section 2):
A  The registry: OrcaSlicer runs every plugin in one Python interpreter, so a module in sys.modules
   ("orca_plugin_mesh", REGISTRY) is shared by all of them. It holds plain data only (dicts, lists, text, numbers):
   never a function, class or object of a plugin. OrcaSlicer's audit hook judges every file and network event by the
   plugin whose callback is running, so a function of plugin B run on plugin A's thread is judged as A. Plugins
   publish snapshots of their own state and ask each other through the mailbox; each acts on its own thread.
B  Legacy files: <data folder>/<id>/presence.json, the format older plugin versions read and write. Only one
   OrcaSlicer window (the leader: the process whose pid the file holds, or the first when it is absent, stopped or
   stale) writes it, so two windows no longer alternate it.
Not used: OrcaSlicer's .install_state.json beside each installed plugin would say which plugins are installed or turned
off, but OrcaSlicer 2.5 refuses plugins every file of that name (PluginAuditManager default_denied_filenames) and tells
the user it blocked the plugin. So mesh never opens one: a companion that is not loaded reads as "absent" (not running
in this OrcaSlicer), never as "not installed", and its row keeps the Orca Cloud listing for Get.

File access (OrcaSlicer's audit hook): nothing here writes before ready() (call it after request_permissions), and
every file is opened by path inside the data folder: no os.fdopen, no tempfile, no subprocess. Layer A touches no
file. No path component is named conf, config, secret or cert.
"""

import json
import os
import re
import secrets
import sys
import threading
import time
import types

API = 1                         # the registry's major version: a v2 would live in its own module
REGISTRY = "orca_plugin_mesh"
ENTRY_VERSION = 1               # an entry's "mesh" field
ACTIONS = ("open_window", "refresh", "wizard")   # what one plugin may ask another; nothing else is delivered
INBOX_MAX = 50                  # requests kept per plugin; the oldest go first
ARG_TEXT_MAX = 200
STALE = 60.0                    # s without a beat before a loaded plugin reads as not answering

# Layer B: the legacy presence contract (u1control docs/spooler-contract.md), unchanged for older readers.
LEGACY_SCHEMA = "orca-plugin-presence"
LEGACY_VERSION = 1
PRESENCE_FILE = "presence.json"
FRESH = 20.0                    # a legacy presence older than this is gone
FUTURE_SLACK = 5.0
LOCK_WAIT = 2.0                 # s a legacy write waits for the other window's lock before skipping this beat

ID_RE = re.compile(r"[a-z][a-z0-9_]{1,31}")
UNSAFE_PART = re.compile(r"(?i)conf|secret|cert")

# The family. "plugin_name" is the plugin's name in OrcaSlicer's Plugins dialog; "url" the Orca Cloud listing.
CATALOG = {
    "spooler": {"name": "Spooler", "plugin_name": "Spooler", "url": "https://cloud.orcaslicer.com/p/50c35dcbd6f3",
                "relevant": ["u1control", "kobracontrol", "print_calculator"]},
    "u1control": {"name": "U1 Control", "plugin_name": "U1 Control", "url": "https://cloud.orcaslicer.com/p/55b8c347d443",
                  "relevant": ["spooler", "kobracontrol"], "suggest_when": ["U1"]},
    "kobracontrol": {"name": "Kobra Control", "plugin_name": "Kobra Control",
                     "url": "https://cloud.orcaslicer.com/p/59c786285255",
                     "relevant": ["spooler", "u1control"], "suggest_when": ["Kobra", "Anycubic"]},
    "embedder": {"name": "Embedder", "plugin_name": "Embedder", "url": "https://cloud.orcaslicer.com/p/58222d4f9e52",
                 "relevant": []},
    "organizer": {"name": "Organizer", "plugin_name": "Organizer", "url": "https://cloud.orcaslicer.com/p/5bf381fd42d4",
                  "relevant": []},
    "print_calculator": {"name": "Print Calculator", "plugin_name": "Print Calculator",
                         "url": "https://cloud.orcaslicer.com/p/521c07cf6de2", "relevant": ["spooler"]},
}

# Peer.state and companion row states. English; a plugin words them through its own tr() by key.
STATE_TEXT = {
    "running": "%s is running in this OrcaSlicer.",
    "stale": "%s stopped answering.",
    "other_process": "%s is running in another OrcaSlicer window, not this one.",
    "stopped": "%s was unloaded or turned off.",
    "incompatible": "This version of %s can't share its data.",
    "newer": "%s is newer than this plugin understands: update this plugin.",
    "update": "Update %s to use it here.",
    "absent": "%s isn't running in this OrcaSlicer.",
}


# --- Plain data ------------------------------------------------------------------------------------


def plain(value, depth=0):
    """A deep copy that is plain JSON data (dict with text keys, list, text, finite number, bool, None); raises
    TypeError or ValueError for anything else, a function or plugin object above all."""
    if depth > 32:
        raise ValueError("nested too deep")
    if value is None or isinstance(value, (str, bool)):
        return value
    if isinstance(value, (int, float)):
        if _num(value) is None:
            raise ValueError("not a finite number")
        return value
    if isinstance(value, dict):
        if not all(isinstance(k, str) for k in value):
            raise TypeError("a key that is not text")
        return {k: plain(v, depth + 1) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [plain(v, depth + 1) for v in value]
    raise TypeError("not plain data: %s" % type(value).__name__)


def _registry():
    """The shared registry module, created by whichever plugin comes first. Its attributes are set with
    dict.setdefault, which is atomic, so two plugins loading at once agree on one lock and one set of tables."""
    reg = sys.modules.setdefault(REGISTRY, types.ModuleType(REGISTRY))
    d = reg.__dict__
    d.setdefault("API", API)
    d.setdefault("lock", threading.RLock())
    d.setdefault("entries", {})
    d.setdefault("inbox", {})
    return reg


def data_root(storage_path):
    """OrcaSlicer's data folder above a plugin's storage path: the parent of the nearest orca_plugins folder, only when
    it holds the system/ preset folder OrcaSlicer makes at startup before any plugin loads. A source checkout that merely
    sits in a folder named orca_plugins has none, so it is never taken for one ("" then, and when there is no
    orca_plugins folder above it)."""
    if not storage_path:
        return ""
    cur = os.path.abspath(storage_path)
    while os.path.dirname(cur) != cur:
        # A checkout can have an unrelated system/ beside orca_plugins. Worktrees use a .git file.
        if os.path.exists(os.path.join(cur, ".git")):
            return ""
        if os.path.basename(cur) == "orca_plugins":
            parent = os.path.dirname(cur)
            return parent if os.path.isdir(os.path.join(parent, "system")) else ""
        cur = os.path.dirname(cur)
    return ""


def _num(value):
    return value if isinstance(value, (int, float)) and not isinstance(value, bool) and value == value \
        and abs(value) != float("inf") else None


# --- Peer ------------------------------------------------------------------------------------------


def _of(value, kind):
    return value if isinstance(value, kind) else kind()


class Peer:
    """What one plugin knows of another. source "memory" (layer A, exact) or "file" (layer B, an older version)."""

    def __init__(self, pid, state, source, entry=None, legacy=None):
        entry = entry or {}
        self.id, self.state, self.source = pid, state, source
        self.name = entry.get("name") or CATALOG.get(pid, {}).get("name") or pid
        self.version = entry.get("version") or (legacy or {}).get("plugin_version") or ""
        # Written by another plugin's copy of this module, maybe of another version: a field of the wrong shape is empty.
        self.caps = _of(entry.get("caps"), dict)
        self.printers = _of(entry.get("printers"), list)
        self.page = _of(entry.get("page"), dict)
        self.wizard = _of(entry.get("wizard"), dict)
        self.session = entry.get("session") or (legacy or {}).get("session") or ""
        self.legacy = legacy

    @property
    def running(self):
        return self.state == "running"

    @property
    def text(self):
        return STATE_TEXT.get(self.state, "%s") % self.name

    def cap(self, name, v=1):
        """Capability `name` at version v: caps[name] when its "v" is v, else caps["name@v"] (a provider that moved
        to a new version publishes the old one there for a release), else None."""
        for value in (self.caps.get(name), self.caps.get("%s@%d" % (name, v))):
            if isinstance(value, dict) and value.get("v") == v:
                return value
        return None

    def cap_state(self, name, v=1):
        """"ok", "update" (the peer is older: no such capability, or an older version) or "newer"."""
        if self.cap(name, v) is not None:
            return "ok"
        have = self.caps.get(name)
        newer = isinstance(have, dict) and isinstance(have.get("v"), int) and have["v"] > v
        return "newer" if newer else "update"


# --- Mesh ------------------------------------------------------------------------------------------


class Mesh:
    """One plugin's handle on the mesh. mesh = Mesh("u1control", "U1 Control", VERSION, data_root(storage)) in
    on_load; mesh.ready() after request_permissions; mesh.join(...); mesh.leave() in on_unload."""

    def __init__(self, pid, name, version, root="", foundation="", log=None, clock=time.time, pid_of_process=None):
        if not isinstance(pid, str) or not ID_RE.fullmatch(pid):
            raise ValueError("a mesh id is lower case letters, digits and _: %r" % (pid,))
        self.id, self.name, self.version, self.root = pid, name, str(version), root or ""
        self.foundation, self.log, self.clock = foundation, log or (lambda text: None), clock
        self.process = os.getpid() if pid_of_process is None else pid_of_process
        self.session = secrets.token_hex(8)
        self.started = clock()
        self._writes = False
        self._joined = False
        self._left = False   # leave() ran: a beat already under way writes nothing more (until the next join)
        self._fields = {}
        self._superseded = False
        self._beat = None
        self._stop = threading.Event()

    # Layer A: the registry

    def ready(self):
        """Files may be written from now on (call after request_permissions)."""
        self._writes = True

    def join(self, caps=None, printers=None, page=None, wizard=None, state="ready"):
        """Publish this plugin's entry. Every argument is plain data; a function or object raises TypeError."""
        with _registry().lock:
            self._publish(dict(caps=caps or {}, printers=printers or [], page=page or {"kind": "tab"},
                               wizard=wizard or {}, state=state), claim=True)
            self._superseded = False
            self._joined, self._left = True, False   # after the entry: a bad argument leaves it unjoined

    def update(self, **fields):
        """Replace fields of the entry (caps, printers, page, wizard, state) and publish the whole entry again."""
        if not self._joined:
            raise RuntimeError("join() first")
        self._publish(fields)

    def _publish(self, fields, claim=False):
        unknown = set(fields) - {"caps", "printers", "page", "wizard", "state"}
        if unknown:
            raise ValueError("not entry fields: %s" % ", ".join(sorted(unknown)))
        reg = _registry()
        with reg.lock:   # the merge too: two threads updating different fields keep both
            if not claim:
                # leave() ran since the check above, or a reloaded instance of this plugin joined (or joined and
                # left): the entry is not this instance's to write.
                if not self._joined or reg.entries.get(self.id, {}).get("session") != self.session:
                    return
            merged = plain({**self._fields, **fields})
            entry = {"mesh": ENTRY_VERSION, "id": self.id, "name": self.name, "version": self.version,
                     "foundation": self.foundation, "session": self.session, "started": self.started, "ts": self.clock(),
                     "pid": self.process, **merged}
            self._fields = merged
            reg.entries = {**reg.entries, self.id: entry}   # whole-table replace: a reader's table never changes

    def touch(self):
        """Refresh the entry's ts (the owner's beat): readers show "not answering" after STALE s without one."""
        reg = _registry()
        with reg.lock:
            entry = reg.entries.get(self.id)
            if entry is not None and entry.get("session") == self.session:
                reg.entries = {**reg.entries, self.id: {**entry, "ts": self.clock()}}

    def leave(self):
        """Remove the entry and its mailbox, stop the beat, and mark the legacy presence stopped (if this window
        wrote it)."""
        self._left = True
        self._stop.set()
        reg = _registry()
        with reg.lock:
            if reg.entries.get(self.id, {}).get("session") == self.session:
                reg.entries = {k: v for k, v in reg.entries.items() if k != self.id}
                reg.inbox = {k: v for k, v in reg.inbox.items() if k != self.id}
            elif self._joined:
                self._superseded = True   # only an explicit join can reclaim a replaced session
            self._joined = False   # under the lock: an update() already past its check sees it
        try:
            self.stop_legacy()
        except OSError as e:
            self.log("mesh: legacy presence not marked stopped (%s)" % e)

    def entry(self, pid):
        """A copy of another plugin's registry entry, or None."""
        reg = _registry()
        with reg.lock:
            entry = reg.entries.get(pid)
        return plain(entry) if entry is not None else None

    def peer(self, pid, legacy=True):
        """The Peer `pid` from the registry, else (legacy) from its presence file, else None."""
        entry = self.entry(pid)
        if entry is not None:
            if entry.get("mesh") != ENTRY_VERSION:
                state = "newer" if isinstance(entry.get("mesh"), int) and entry["mesh"] > ENTRY_VERSION else "incompatible"
                return Peer(pid, state, "memory", entry)
            ts = _num(entry.get("ts")) or 0
            return Peer(pid, "stale" if self.clock() - ts > STALE else "running", "memory", entry)
        return self._legacy_peer(pid) if legacy else None

    def peers(self):
        """Every other plugin in the registry, as Peers."""
        reg = _registry()
        with reg.lock:
            ids = sorted(k for k in reg.entries if k != self.id)
        return [p for p in (self.peer(i, legacy=False) for i in ids) if p is not None]

    # Mailbox

    def send(self, to, action, args=None):
        """Ask plugin `to` for `action` (one of ACTIONS) with small text/number args. True when queued: the
        receiver acts on its own thread, at its next beat. Never a path, a credential or a function."""
        if action not in ACTIONS:
            raise ValueError("not a mesh action: %r" % (action,))
        clean = {}
        for key, value in (args or {}).items():
            if not isinstance(key, str) or not re.fullmatch(r"[a-z_]{1,32}", key) or UNSAFE_PART.search(key) \
                    or re.search(r"path|file|dir|pass|token|key|auth", key):
                raise ValueError("not a mesh argument: %r" % (key,))
            if isinstance(value, str):
                value = value[:ARG_TEXT_MAX]
            elif value is not None and _num(value) is None and not isinstance(value, bool):
                raise TypeError("a mesh argument is text, a number, true/false or null: %r" % (key,))
            clean[key] = value
        reg = _registry()
        with reg.lock:
            if to not in reg.entries:
                return False
            queue = (reg.inbox.get(to) or [])[-(INBOX_MAX - 1):]
            reg.inbox = {**reg.inbox, to: queue + [{"from": self.id, "action": action, "args": clean,
                                                     "ts": self.clock()}]}
        return True

    def drain_inbox(self):
        """The requests sent to this plugin since the last call, oldest first (on its own thread)."""
        reg = _registry()
        with reg.lock:
            if reg.entries.get(self.id, {}).get("session") != self.session:
                return []   # left, or replaced by a newer instance: its requests are for that one
            queue = reg.inbox.get(self.id) or []
            if queue:
                reg.inbox = {**reg.inbox, self.id: []}
        return [m for m in plain(queue) if m.get("action") in ACTIONS]

    def start(self, handle=None, every=5.0, legacy=None):
        """A beat thread of this plugin: touch(), sync_legacy(legacy()) when given, and handle(request) for each
        mailbox request. handle and legacy are this plugin's own functions, run on its own thread."""
        self._stop.set()   # an older beat still inside beat() (a stop and restart) ends after it
        stop = self._stop = threading.Event()   # each beat has its own stop

        def beat():
            while not stop.wait(every):
                self.beat(handle, legacy)
        self._left = False
        self._beat = threading.Thread(target=beat, name="%s-mesh" % self.id, daemon=True)
        self._beat.start()
        return self._beat

    def beat(self, handle=None, legacy=None):
        """One beat (start() runs it every few seconds). Errors are logged, never raised."""
        try:
            self.touch()
            if legacy is not None:
                try:
                    self.sync_legacy(legacy())
                except Exception as e:
                    self.log("mesh: legacy presence failed (%r)" % (e,))
            requests = self.drain_inbox()
        except Exception as e:
            self.log("mesh: beat failed (%r)" % (e,))
            return
        for request in requests:   # each on its own: drained requests are gone from the registry
            if handle is None or self._left:
                return
            try:
                handle(request)
            except Exception as e:
                self.log("mesh: request %r failed (%r)" % (request.get("action"), e))

    # Layer B: the legacy presence file

    def _presence_path(self, pid):
        if not self.root or UNSAFE_PART.search(pid):
            return ""
        return os.path.join(self.root, pid, PRESENCE_FILE)

    def _legacy_peer(self, pid):
        path = self._presence_path(pid)
        doc = _read_json(path) if path else None
        if doc is None:
            return None
        return Peer(pid, legacy_state(doc, pid, self.clock(), self.process), "file", legacy=doc)

    def sync_legacy(self, fields=None):
        """Write <root>/<id>/presence.json for older readers when this window is the leader: the file names this
        process, or is absent, stopped, stale or unreadable. Returns True when written. Before ready(), never."""
        path = self._presence_path(self.id)
        if not self._writes or not path:
            return False
        now = self.clock()
        doc = {**plain(fields or {}), "schema": LEGACY_SCHEMA, "version": LEGACY_VERSION, "plugin": self.id,
               "plugin_version": self.version, "session": self.session, "pid": self.process,
               "started": int(self.started), "ts": now, "state": "active", "mesh": ENTRY_VERSION}
        try:
            with _file_lock(path, LOCK_WAIT):
                reg = _registry()
                # File first: join cannot replace us between the ownership check and the atomic write.
                with reg.lock:
                    owner = reg.entries.get(self.id, {}).get("session")
                    if self._left or self._superseded or owner != (self.session if self._joined else None):
                        return False
                    if self._leader(_read_json(path), now):
                        _write_json(path, doc)
                        return True
            self.log("mesh: another process leads legacy presence")
        except _LockTimeout:
            self.log("mesh: legacy presence lock timeout")
        return False

    def _leader(self, doc, now):
        if not isinstance(doc, dict) or doc.get("pid") == self.process or doc.get("state") != "active":
            return True
        ts = _num(doc.get("ts"))
        return ts is None or now - ts > FRESH or ts > now + FUTURE_SLACK

    def stop_legacy(self):
        """Mark this window's presence stopped, only when the file still names this process and session."""
        path = self._presence_path(self.id)
        if not self._writes or not path:
            return False
        try:
            with _file_lock(path, LOCK_WAIT):
                doc = _read_json(path)
                if not isinstance(doc, dict) or doc.get("pid") != self.process or doc.get("session") != self.session:
                    return False
                _write_json(path, {**doc, "state": "stopped", "ts": self.clock()})
        except _LockTimeout:
            return False
        return True

    def installed(self, force=False):
        """{} always: OrcaSlicer 2.5 denies plugins its .install_state.json files, so which plugins are installed but not
        loaded can't be known (kept for plugins written for 5.20 and 5.21)."""
        return {}

    def companions(self, ids=None, needs=None):
        """One row per companion (default: this plugin's catalog "relevant" list): {"id", "name", "state", "text",
        "version", "url" (Orca Cloud listing), "open" ("window" | "url" | "tab" | None), "page_url", "wizard_done"}.
        needs: {id: {capability: version}} that make a running companion read "update" when it lacks them. A companion
        that is not loaded is "absent": installed and turned off, or not installed, can't be told apart (see above)."""
        ids = CATALOG.get(self.id, {}).get("relevant", []) if ids is None else ids
        needs = needs or {}
        rows = []
        for pid in ids:
            info = CATALOG.get(pid, {"name": pid})
            peer = self.peer(pid)
            version = ""
            if peer is not None and peer.source == "memory":
                state, version = peer.state, peer.version
                for cap, v in (needs.get(pid) or {}).items():
                    if state == "running" and peer.cap_state(cap, v) != "ok":
                        state = "newer" if peer.cap_state(cap, v) == "newer" else "update"
            elif peer is not None and peer.state in ("running", "other_process"):   # an old or stopped file: gone
                state, version = peer.state, peer.version
                if (needs.get(pid) or {}) and state == "running":
                    state = "update"   # an older version, from its file only: it has none of the capabilities
            else:
                state = "absent"
            page = peer.page if peer is not None else {}
            opener = "window" if state == "running" and page.get("window") else \
                "url" if state == "running" and page.get("url") else "tab" if state == "running" else None
            rows.append({"id": pid, "name": info.get("name", pid), "state": state,
                         "text": STATE_TEXT[state] % info.get("name", pid), "version": version,
                         "url": info.get("url", ""), "open": opener, "page_url": page.get("url", "") if opener == "url" else "",
                         "wizard_done": bool((peer.wizard if peer is not None else {}).get("done"))})
        return rows


def legacy_state(doc, plugin, now, pid):
    """The state of a legacy presence file for this process: running, other_process (fresh and active, another
    process), stopped, stale, incompatible."""
    if doc.get("schema") != LEGACY_SCHEMA or doc.get("plugin") != plugin or doc.get("version") != LEGACY_VERSION:
        return "incompatible"
    ts, session = _num(doc.get("ts")), doc.get("session")
    if ts is None or not isinstance(session, str) or not session:
        return "incompatible"
    if doc.get("state") == "stopped":
        return "stopped"
    if doc.get("state") != "active":
        return "incompatible"
    if ts > now + FUTURE_SLACK or now - ts > FRESH:
        return "stale"
    # Only a fresh, active file of another pid is another window: an old or stopped one is a run that is gone.
    return "running" if doc.get("pid") == pid else "other_process"


# --- Files (by path) -------------------------------------------------------------------------------


def _read_json(path):
    try:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
    except (OSError, ValueError, RecursionError):
        return None
    return data if isinstance(data, dict) else None


def _replace(src, dst, tries=20):
    """os.replace, retried briefly: on Windows it is refused while another window reads or replaces the same file."""
    for n in range(tries):
        try:
            return os.replace(src, dst)
        except PermissionError:
            if n == tries - 1 or os.name != "nt":
                raise
            time.sleep(0.025)


def _write_json(path, value):
    """Whole-file replace through a temporary named for the process and thread."""
    folder = os.path.dirname(path)
    os.makedirs(folder, exist_ok=True)
    tmp = os.path.join(folder, ".%s.%d.%d.tmp" % (os.path.basename(path), os.getpid(), threading.get_ident()))
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(value, f, separators=(",", ":"))
        _replace(tmp, path)
    except OSError:
        try:
            os.remove(tmp)
        except OSError:
            pass
        raise


try:
    import fcntl
except ImportError:   # Windows
    fcntl = None
    import msvcrt


class _LockTimeout(TimeoutError):
    pass


class _file_lock:
    """The lock file ".<name>.lock" next to path, held against other threads and processes (opened by path; the
    system lets go of it when its process ends). Raises TimeoutError after `wait` s."""

    def __init__(self, path, wait):
        self.path = os.path.join(os.path.dirname(path), ".%s.lock" % os.path.basename(path))
        self.wait, self.f = wait, None

    def __enter__(self):
        os.makedirs(os.path.dirname(self.path), exist_ok=True)
        deadline = time.monotonic() + self.wait
        self.f = open(self.path, "a+b")
        while True:
            try:
                _lock(self.f, True)
                return self
            except OSError:
                if time.monotonic() >= deadline:
                    self.f.close()
                    raise _LockTimeout("%s is busy in another window" % os.path.basename(self.path))
                time.sleep(0.02)

    def __exit__(self, *exc):
        try:
            _lock(self.f, False)
        finally:
            self.f.close()


def _lock(f, take):
    if fcntl:
        fcntl.flock(f.fileno(), (fcntl.LOCK_EX | fcntl.LOCK_NB) if take else fcntl.LOCK_UN)
    else:
        f.seek(0)
        msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK if take else msvcrt.LK_UNLCK, 1)
