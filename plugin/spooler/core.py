# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Settings, paths, the log and the plugin-wide constants."""

import base64
import datetime
import http.client
import io
import json
import logging
import math
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from logging.handlers import RotatingFileHandler
from pathlib import Path

import orca

try:
    import orca.pages  # noqa: F401
    _PAGES = True
except (ImportError, AttributeError):
    _PAGES = False

_SLICING = hasattr(getattr(orca, "slicing", None), "SlicingPipelineCapabilityBase")

PLUGIN_NAME = "Spooler"
PLUGIN_VERSION = "0.47.2"
# The build target the log reports: one wheel for every operating system.
BUILD_TARGET = "any"

DEFAULT_SPOOLMAN_URL = "http://raspberrypi:7912"
LOW_DEFAULT = 100  # grams

FEEDBACK_URL = "https://github.com/bloodf/spooler/issues"
SPOOLMAN_HELP = "https://github.com/Donkie/Spoolman"  # Settings > Requirements: how to install it
RELEASE_API = "https://api.github.com/repos/bloodf/spooler/releases/latest"
RELEASES_URL = "https://github.com/bloodf/spooler/releases/"   # the only release links opened from Settings

# webbrowser can only open a URL; it can't use the browser's default search engine.
SEARCH_URL = "https://www.google.com/search?q={query}"

SETTINGS_FILENAME = "spooler_settings.json"
LOG_FILENAME = "spooler.log"
LOG_MAX = 256 * 1024

TIMEOUT = 5  # seconds
MAX_QUERY = 200
REFRESH_SECS = 60
REFRESH_DEFAULT = 30          # spoolman_refresh_s: the page re-reads the spools this often while it shows
REFRESH_RANGE = (10, 300)     # ... or 0 (off); the Spoolman WebSocket still refreshes it at once when it connects
DEFAULT_MARGIN = 10  # percent
TAIL_BYTES = 192 * 1024
CACHE_SECS = 120
REPEAT_SECS = 120
COLOUR_TOLERANCE = 40
NOTICE_MAX = 400
NOTICE_DELAY = 0.4  # seconds, so the slicing thread has returned before any UI call
MAIN_SIZE = (380, 600)
SETTINGS_SIZE = (560, 820)

PLUGIN_DIR = Path(__file__).resolve().parent


def _config_root() -> Path:
    if sys.platform == "win32":
        return Path(os.environ.get("APPDATA") or Path.home() / "AppData" / "Roaming")
    if sys.platform == "darwin":
        return Path.home() / "Library" / "Application Support"
    return Path(os.environ.get("XDG_CONFIG_HOME") or Path.home() / ".config")


def _orca_root(path: Path) -> Path | None:
    """OrcaSlicer's data folder above `path`: the parent of the nearest orca_plugins folder, only when it holds the
    system/ preset folder OrcaSlicer makes at startup before any plugin loads. A source checkout that merely sits in a
    folder named orca_plugins has none, so it is never taken for one."""
    for parent in path.parents:
        if parent.name == "orca_plugins":
            return parent.parent if os.path.isdir(parent.parent / "system") else None
    return None


def _data_dir(plugin_dir: Path = PLUGIN_DIR) -> Path:
    """Settings, log and tab-icon folder, inside OrcaSlicer's data folder.

    Not the plugin folder: updates would reset it, and OrcaSlicer expects that folder to
    hold only the plugin file. OrcaSlicer installs plugins under <data folder>/orca_plugins
    (and only that data folder is open to them), so the folder above orca_plugins is the data
    folder (when it holds OrcaSlicer's system/ folder: a source checkout doesn't), also when OrcaSlicer runs with
    --datadir; the same rule as Kobra Control and U1 Control use. The default
    location is only a fallback for a plugin loaded from elsewhere.
    """
    root = _orca_root(plugin_dir)
    if root:
        return root / "spooler"
    for parent in plugin_dir.parents:
        if parent.name == "OrcaSlicer":
            return parent / "spooler"
    return _config_root() / "OrcaSlicer" / "spooler"


DATA_DIR = _data_dir()
SETTINGS_FILE = DATA_DIR / SETTINGS_FILENAME
LOG_FILE = DATA_DIR / LOG_FILENAME
# Where earlier builds kept settings when OrcaSlicer's data folder wasn't found.
OLD_SETTINGS = PLUGIN_DIR / SETTINGS_FILENAME

log = logging.getLogger("spooler")
log.setLevel(logging.INFO)
log.propagate = False
log.addHandler(logging.NullHandler())

# The log is what users attach to bug reports, so nothing secret may reach it. Messages from the
# pages are never logged whole (see message_summary); this filter is the second line: it masks the
# user:password part of URLs, secret-looking query values and secret-looking JSON/form fields in
# every record, whatever the message or exception text holds.
# Any prefix before the name too: access_code, x-api-key, device_secret.
_SECRET_NAMES = r"(?:[a-z0-9]+[_-])*(?:pass(?:word|wd)?|access[_-]?token|refresh[_-]?token|token|secret|api[_-]?key|key|code|tfa[_-]?(?:key|code)|auth(?:orization)?|cookie|session)"
_REDACTIONS = (
    (re.compile(r"(?i)\b([a-z][a-z0-9+.-]*://)[^/\s]+@"), r"\1***@"),   # up to the last @: a password may hold one
    (re.compile(r"(?i)([?&;]" + _SECRET_NAMES + r"=)[^&;\s#'\"]+"), r"\1***"),
    (re.compile(r"(?i)(['\"]" + _SECRET_NAMES + r"['\"]\s*:\s*)(['\"])(?:\\.|(?!\2).)*\2"), r"\1\2***\2"),
    (re.compile(r"(?i)(\b(?:Bearer|Basic)\s+)[A-Za-z0-9._~+/=-]+"), r"\1***"),
    # user:password@host typed without a scheme
    (re.compile(r"(?i)(?<![/\w.@:-])[\w.%+-]+:[^\s/@]+@(?=[\w.-]+(?::\d+)?\b)"), "***@"),
)


def redact(text: object) -> str:
    out = str(text)
    for pattern, repl in _REDACTIONS:
        out = pattern.sub(repl, out)
    return out


class _Redact(logging.Filter):
    def filter(self, record: logging.LogRecord) -> bool:
        try:
            message = record.getMessage()
        except Exception:
            message = str(record.msg)
        if record.exc_info and not record.exc_text:
            record.exc_text = logging.Formatter().formatException(record.exc_info)
        record.msg, record.args = redact(message), ()
        if record.exc_text:
            record.exc_text = redact(record.exc_text)
        return True


log.addFilter(_Redact())

_SAFE_FIELDS = ("view", "type", "action", "act", "mode", "period", "source")


def message_summary(data: object) -> str:
    """What a page message was, for the log, without its values: the routing fields (short
    identifiers only) and the names of the other keys. Never the password, code or URL it holds."""
    if isinstance(data, str):
        try:
            data = json.loads(data)
        except ValueError:
            return f"unparsed text of {len(data)} characters"
    if not isinstance(data, dict):
        return type(data).__name__
    shown = [f"{key}={data[key]}" for key in _SAFE_FIELDS
             if isinstance(data.get(key), str) and re.fullmatch(r"[A-Za-z0-9_-]{1,32}", data[key])]
    rest = sorted(str(key)[:32] for key in data if key not in _SAFE_FIELDS)
    return ", ".join(shown + ([f"keys: {', '.join(rest)}"] if rest else [])) or "empty message"


class _SharedLogHandler(RotatingFileHandler):
    """spooler.log, which every OrcaSlicer window writes. Windows can't rename it while another window has it
    open; a rollover that fails keeps writing to the current file instead of dropping every record after it."""

    def doRollover(self):
        try:
            super().doRollover()
        except OSError:
            if self.stream is None:
                self.stream = self._open()


def setup_log(path: Path | None = None) -> None:
    if any(isinstance(h, RotatingFileHandler) for h in log.handlers):
        return
    path = path or LOG_FILE
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        handler = _SharedLogHandler(path, maxBytes=LOG_MAX, backupCount=1, encoding="utf-8")
    except OSError:
        return
    handler.setFormatter(logging.Formatter("%(asctime)s %(levelname)s %(message)s"))
    log.addHandler(handler)


def start_log() -> None:
    """Open spooler.log once Spooler's permissions are declared (register_capabilities): before that OrcaSlicer
    refuses or asks about any write, the log folder's mkdir and the log's open included."""
    if any(isinstance(h, RotatingFileHandler) for h in log.handlers):
        return
    setup_log()
    log.info("%s %s (%s build) loaded; orca.pages %s", PLUGIN_NAME, PLUGIN_VERSION, BUILD_TARGET,
             "available" if _PAGES else "not available")


def log_page_error(data: dict) -> None:
    """The page's own report that it could not start (scripts/page_loader.js): its errors, for the log users attach."""
    errors = data.get("errors")
    text = "; ".join(str(e)[:500] for e in errors[:10]) if isinstance(errors, list) else str(errors)[:500]
    log.error("The page could not start (%s): %s", str(data.get("agent", ""))[:200], text)


_reported = {}
_spool_cache = {"url": "", "time": 0.0, "spools": []}
_own_write = {"at": float("-inf")}   # when Spooler last wrote to Spoolman: its WebSocket echo of that is not news
ECHO_SECS = 3


def _report(key: str, error: str | None, exc_info: bool = False) -> None:
    """Log a failure once, then its recovery, so the periodic refresh can't flood the log."""
    if error is None:
        if _reported.pop(key, None) is not None:
            log.info("%s recovered", key)
    elif _reported.get(key) != error:
        _reported[key] = error
        log.warning("%s failed: %s", key, error, exc_info=exc_info)


_denied_reads: set = set()   # settings files the sandbox refused this session
_last_settings: dict = {}   # {path: the settings file as read last in this process}
# True while the permission targets are worked out inside register_capabilities: before request_permissions
# OrcaSlicer refuses or asks about any write, so a damaged settings file is read (its last good copy, in memory)
# but left as it is; the next read after the grant repairs it.
_read_only = {"on": False}


def get_settings() -> dict:
    defaults = {
        "spoolman_url": "",
        "spool_source": "spoolman",
        "low_stock_grams": LOW_DEFAULT,
        "plate_check": True,
        "plate_margin_percent": DEFAULT_MARGIN,
        "weight_display": "both",
        "show_cart": False,
        "spool_columns": 1,
        "spool_view": "table",
        "progress": {},
        "stats": {},
        "auto_send": True,
        "confirm_send": False,
        "save_calibration": "ask",
        "auto_keep_slots": False,
        "spoolman_refresh_s": REFRESH_DEFAULT,
    }
    for path in (SETTINGS_FILE, OLD_SETTINGS):
        if path in _denied_reads:
            continue
        try:
            if path == SETTINGS_FILE:   # a damaged file: its last good copy, not the defaults
                saved = _filament_profiles.read_json_kept(path, mode=0o600, repair=not _read_only["on"])
            else:
                saved = json.loads(path.read_text(encoding="utf-8-sig"))  # -sig: a Windows editor may add a BOM
        except PermissionError as exc:
            # OrcaSlicer's sandbox refused it (no errno): not asked again on every refresh (each refusal is a log
            # line and, off the UI thread, may queue a permission prompt). Read again after a restart. The system's
            # own refusal (a Windows sharing violation while another window replaces the file, antivirus) passes:
            # tried again on the next call. Either way the settings read last stand in, never the defaults.
            if exc.errno is None and getattr(exc, "winerror", None) is None:
                _denied_reads.add(path)
            if path == SETTINGS_FILE and _last_settings.get(path) is not None:
                return dict(_last_settings[path])
            continue
        except ValueError:
            continue
        except OSError:
            continue
        if isinstance(saved, dict):
            if "save_calibration" not in saved and not parse_flag(saved.get("send_saved_copies"), True):
                saved = {**saved, "save_calibration": "never"}  # the older on/off setting
            if path == SETTINGS_FILE:
                _last_settings.clear()
                _last_settings[path] = {**defaults, **saved}
            return {**defaults, **saved}
    return defaults


def settings_readable() -> None:
    """For a writer, before it builds on get_settings(): raises OSError when the settings file is there but can't be
    read (get_settings() would answer the defaults, and saving those would lose every other setting, and the last good
    copy with them). No file yet, or a damaged one with no good copy (kept aside), is fine."""
    if SETTINGS_FILE in _denied_reads:
        raise PermissionError(f"{SETTINGS_FILE.name} could not be read this session")
    try:
        _filament_profiles.read_json_kept(SETTINGS_FILE, mode=0o600, repair=False)
    except (FileNotFoundError, ValueError):
        pass


def parse_low(value: object) -> float:
    try:
        grams = float(value)
    except (TypeError, ValueError, OverflowError):  # OverflowError: an int too large for a float
        return LOW_DEFAULT
    if not math.isfinite(grams) or grams < 0:  # "nan", "inf", "1e999" would crash int()
        return LOW_DEFAULT
    return int(grams) if grams == int(grams) else grams


def parse_margin(value: object) -> int:
    try:
        return min(50, max(0, round(float(value))))
    except (TypeError, ValueError, OverflowError):
        return DEFAULT_MARGIN


def parse_flag(value: object, default: bool = True) -> bool:
    if value is None:
        return default
    if isinstance(value, str):
        return value.strip().lower() in ("1", "true", "on", "yes")
    return bool(value)


def parse_weights(value: object) -> str:
    return value if value in ("grams", "percent", "both") else "both"


def weight_mode() -> str:
    return parse_weights(get_settings().get("weight_display"))


def cart_on() -> bool:
    return parse_flag(get_settings().get("show_cart"), default=False)


def parse_columns(value: object) -> int:
    return 2 if value in (2, "2") else 1


def spool_columns() -> int:
    return parse_columns(get_settings().get("spool_columns"))


def parse_view(value: object) -> str:
    return "cards" if value == "cards" else "table"


def spool_view() -> str:
    """Settings > Spool list: the Spools list as a table or as cards, until a viewer picks one on the list itself."""
    return parse_view(get_settings().get("spool_view"))


def save_spool_view(value: object) -> None:
    if value is not None:
        update_settings({"spool_view": parse_view(value)})


def parse_progress(value: object) -> dict:
    v = value if isinstance(value, dict) else {}
    return {"on": parse_flag(v.get("on")), "finish": parse_flag(v.get("finish")),
            "slot": parse_flag(v.get("slot")), "idle": "hide" if v.get("idle") == "hide" else "line"}


def progress_settings() -> dict:
    return parse_progress(get_settings().get("progress"))


# What the Spools and Printer tabs show, each switched in Settings > Display: {key: default}.
DISPLAY_DEFAULTS = {
    # Spools tab
    "group_same": True,     # spools of one filament fold into one row
    "in_use": True,         # which printer slot a spool is loaded in
    "vendor": True,         # the manufacturer tag
    "material": True,
    "colour_code": False,   # #RRGGBB; off by default since the Vue page (review S04): noise on every row
    "diameter": False,
    "rfid": True,
    "bar": True,            # the remaining-weight bar
    "location": True,       # the Spoolman location
    "spool_id": False,
    "comment": True,        # the spool's Spoolman comment, on a muted line under the details
    "lot_nr": False,
    "extra_fields": False,  # your own Spoolman extra fields, as name: value
    "exact_weight": True,   # 2,380 g instead of 2.38 kg
    "archived": False,      # also list archived spools (fetched only while this is on)
    "dried": True,          # "Dried 12 d ago" chip, amber once past the material's reminder days
    "use_first": True,      # "Use First" chip on the opened spool to finish before others of its filament
    "low_notice": True,     # an OrcaSlicer notification when a spool drops below the low-stock grams
    # Printer tab: each slot's card
    "head_vendor": True,
    "head_material": True,
    "head_colour_code": False,   # as colour_code: a code is noise on a slot that already shows the colour
    "head_weight": True,    # grams left of the spool's weight
    "head_bar": True,
    "head_spool": True,     # spool id and location
    "head_preset": True,    # the OrcaSlicer preset, on the card instead of only on hover
    "head_rfid": True,
}


def parse_display(value: object) -> dict:
    value = value if isinstance(value, dict) else {}
    return {key: parse_flag(value.get(key), default) for key, default in DISPLAY_DEFAULTS.items()}


def display_settings() -> dict:
    return parse_display(get_settings().get("display"))


def save_display(value: object) -> None:
    """Save Settings > Display on its own, so it never depends on the connection check."""
    if isinstance(value, dict):
        update_settings({"display": parse_display(value)})


# Drying reminders: days a spool of a material may go since it was dried, 0 = never remind.
DRYING_DEFAULTS = {"PETG": 30, "TPU": 14, "PA": 7, "PVA": 7, "PC": 14, "ABS": 0, "ASA": 0, "PLA": 0}
DRYING_MAX_DAYS = 3650
DRIED_FIELD = "dried"  # Spoolman spool extra field (datetime) holding the day a spool was dried


def parse_drying(value: object) -> dict:
    """{MATERIAL: days}. Not a dict means the defaults; a dict is the whole table as saved."""
    if not isinstance(value, dict):
        return dict(DRYING_DEFAULTS)
    table = {}
    for key, days in value.items():
        name = " ".join(str(key).split()).upper()[:24]
        if not name or isinstance(days, bool):
            continue
        try:
            number = int(min(max(float(days), 0), DRYING_MAX_DAYS))  # clamped first: int() of an infinity overflows
        except (TypeError, ValueError, OverflowError):   # float() of a huge whole number overflows too
            number = 0
        table[name] = number
    return table


def drying_settings() -> dict:
    return parse_drying(get_settings().get("drying"))


def save_drying(value: object) -> None:
    """Save Settings > Drying on its own, like the display flags."""
    if isinstance(value, dict):
        update_settings({"drying": parse_drying(value)})


def drying_days(material: object, table: dict | None = None) -> int:
    """Reminder days for a filament material; the longest table name it starts with wins
    ("PA-CF" uses PA, "PETG HF" uses PETG), case-insensitively. 0 when none or switched off."""
    table = drying_settings() if table is None else table
    name = _plate_check._norm(material)
    best = max((k for k in table if name.startswith(_plate_check._norm(k)) and _plate_check._norm(k)), key=lambda k: len(_plate_check._norm(k)), default=None)
    return table[best] if best else 0


def dried_date(spool: dict) -> datetime.date | None:
    """The day a spool was marked dried (its extra field, stored as JSON text), or None."""
    raw = (spool.get("extra") or {}).get(DRIED_FIELD) if isinstance(spool, dict) else None
    try:
        raw = json.loads(raw) if isinstance(raw, str) else raw
        if not isinstance(raw, str):
            return None
        stamp = datetime.datetime.fromisoformat(raw.replace("Z", "+00:00")) if len(raw) > 10 else None
        if stamp is not None and stamp.tzinfo is not None and stamp.time() != datetime.time():
            # An instant (Spoolman's own form stores the local midnight in UTC): the day it is here. Spooler's own
            # "<day>T00:00:00+00:00" is a day, not an instant, and reads as written.
            return stamp.astimezone().date()
        return datetime.date.fromisoformat(raw[:10])
    except ValueError:
        return None


def wizard_pending() -> bool:
    """Whether the setup guide may open by itself: nothing set up yet (no spool source), and not finished in the
    earlier in-page guide of Spooler 0.39.17 and before ("wizard_done" in the settings)."""
    return not get_settings().get("wizard_done") and not _sources.configured()


CURRENCIES = ("spoolman", "gbp", "eur", "usd")


def parse_stats(value: object) -> dict:
    v = value if isinstance(value, dict) else {}
    return {"on": parse_flag(v.get("on")), "cur": v.get("cur") if v.get("cur") in CURRENCIES else "spoolman"}


def stats_settings() -> dict:
    return parse_stats(get_settings().get("stats"))


def plate_settings() -> tuple[bool, int]:
    settings = get_settings()
    return (parse_flag(settings.get("plate_check")),
            parse_margin(settings.get("plate_margin_percent")))


if sys.platform == "win32":
    import msvcrt

    def _lock_now(fh) -> None:
        fh.seek(0)
        msvcrt.locking(fh.fileno(), msvcrt.LK_NBLCK, 1)

    def _unlock(fh) -> None:
        fh.seek(0)
        msvcrt.locking(fh.fileno(), msvcrt.LK_UNLCK, 1)
else:
    import fcntl

    def _lock_now(fh) -> None:
        fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)

    def _unlock(fh) -> None:
        fcntl.flock(fh.fileno(), fcntl.LOCK_UN)


LOCK_WAIT = 10.0   # seconds to wait for another window's lock on a shared file before giving up


class LockBusy(OSError):
    """Another OrcaSlicer window holds a shared file's lock (or its lock file can't be opened): the
    read-modify-write did not run. An OSError, so a caller reporting a failed save reports this too."""


# Leftovers of a crash (OrcaSlicer killed mid-write): temp files and Anycubic key pairs carry a process and thread id,
# so no later run reuses them. A key pair lives for a TLS handshake, a temp file at most for a job download.
LEFTOVERS = ((".kx-*.pem", 5 * 60), (".*.tmp", 60 * 60))


def sweep_leftovers() -> int:
    """Delete stale temp files and key pairs in the data folder (at load). Never raises; returns how many went."""
    gone, now = 0, time.time()
    for pattern, age in LEFTOVERS:
        try:
            found = list(DATA_DIR.glob(pattern))
        except OSError:
            continue
        for path in found:
            try:
                if path.is_file() and now - path.stat().st_mtime > age:
                    path.unlink()
                    gone += 1
            except OSError as exc:
                log.debug("Could not remove %s: %s", path.name, exc)
    return gone


def tmp_name(path: Path) -> Path:
    """A temp file next to path no other thread or OrcaSlicer window (process) uses at the same time."""
    return path.with_name(f".{path.name}.{os.getpid()}-{threading.get_ident()}.tmp")


class SharedLock:
    """A read-modify-write lock that every thread and every other OrcaSlicer window honours: a re-entrant
    thread lock, and while it is held, an exclusive lock on the sidecar file .<name>.lock next to the file
    it guards (opened by path). path is the guarded file, or a function returning it (read at each lock).
    Never entered without the file lock: past LOCK_WAIT it raises LockBusy, holding nothing. .thread is
    the thread lock alone, for a read of a file only ever replaced in one step."""

    def __init__(self, path):
        self._path = path if callable(path) else (lambda: path)
        self._rlock = threading.RLock()
        self.thread = self._rlock
        self._depth = 0
        self._fh = None

    def acquire(self, blocking: bool = True) -> bool:
        """Like threading.RLock.acquire; not blocking, it is False at once when another thread or window holds it."""
        if not self._rlock.acquire(blocking):
            return False
        if self._depth == 0:
            fh = self._lock_file(LOCK_WAIT if blocking else 0.0)
            if fh is None:
                self._rlock.release()
                if not blocking:
                    return False
                raise LockBusy(f"another OrcaSlicer window holds {self._path().name}")
            self._fh = fh
        self._depth += 1
        return True

    def __enter__(self):
        self.acquire()
        return self

    def __exit__(self, *exc):
        self.release()

    def release(self) -> None:
        self._depth -= 1
        if self._depth == 0 and self._fh is not None:
            fh, self._fh = self._fh, None
            try:
                _unlock(fh)
            except OSError:
                pass
            fh.close()
        self._rlock.release()

    def _lock_file(self, wait: float):
        path = self._path()
        lock = path.with_name(f".{path.name}.lock")
        try:
            lock.parent.mkdir(parents=True, exist_ok=True)
            fh = open(lock, "a+b")
        except OSError as exc:
            log.warning("Could not open %s: %s", lock.name, exc)
            return None
        deadline = time.monotonic() + wait
        while True:
            try:
                _lock_now(fh)
                return fh
            except OSError:
                if time.monotonic() >= deadline:
                    if wait:
                        log.warning("Another OrcaSlicer window held %s for %.0f s; not changing it", lock.name, wait)
                    fh.close()
                    return None
                time.sleep(0.05)


_settings_lock = SharedLock(lambda: SETTINGS_FILE)


def settings_form(url, low_stock, plate_check=True, plate_margin=DEFAULT_MARGIN, weight="both", cart=False,
                  src="spoolman", progress=None, columns=None, stats=None) -> dict:
    """The keys the Settings form owns, checked, as a Save writes them with update_settings()."""
    form = {"spool_source": _sources.parse_source(src), "low_stock_grams": parse_low(low_stock),
            "plate_check": parse_flag(plate_check), "plate_margin_percent": parse_margin(plate_margin),
            "weight_display": parse_weights(weight), "show_cart": parse_flag(cart, default=False)}
    if form["spool_source"] == "spoolman":
        form["spoolman_url"] = url
    for key, value, parse in (("spool_columns", columns, parse_columns), ("progress", progress, parse_progress),
                              ("stats", stats, parse_stats)):
        if value is not None:
            form[key] = parse(value)
    return form


def update_settings(changes) -> bool:
    """Write these keys over the saved settings in one locked read-modify-write, so two writers
    (a Settings save and a worker thread, say) never drop each other's change. changes is a dict,
    or a function of the settings as saved now returning one (for a value built on the current
    one); every key it doesn't name stays as saved."""
    try:
        with _settings_lock:
            try:
                settings_readable()
            except OSError as exc:   # there but unreadable: saving the defaults over it would lose every other setting
                log.warning("Settings not saved: %s could not be read (%s)", SETTINGS_FILE.name, exc)
                return False
            current = get_settings()
            return save_settings({**current, **(changes(current) if callable(changes) else changes)})
    except LockBusy:
        log.warning("Settings not saved: another OrcaSlicer window was saving them")
        return False


def save_settings(settings: dict) -> bool:
    try:
        # In one step, and a last good copy; readable by this user only: it can hold Spoolman's password.
        _filament_profiles._write_json(SETTINGS_FILE, settings, mode=0o600, keep=True)
        return True
    except OSError:
        log.exception("Could not write %s", SETTINGS_FILE)
        return False


# The settings shown in OrcaSlicer's plugin manager (Plugins > Spooler > Config). Spooler's own
# settings file stays the source; the plugin manager holds a copy, and a change made there is
# taken back into the file. Each value goes through the same check as the Settings page.
CONFIG_KEYS = {
    "spoolman_url": lambda v: _sources.clean_url(str(v)),
    "spool_source": lambda v: _sources.parse_source(v),
    "low_stock_grams": lambda v: parse_low(v),
    "plate_check": lambda v: parse_flag(v),
    "plate_margin_percent": lambda v: parse_margin(v),
    "weight_display": lambda v: parse_weights(v),
    "show_cart": lambda v: parse_flag(v, default=False),
    "spool_columns": lambda v: parse_columns(v),
    "auto_send": lambda v: parse_flag(v),
    "confirm_send": lambda v: parse_flag(v, default=False),
    "save_calibration": lambda v: _spoolman_sync.parse_calibration_mode(v),
    "auto_keep_slots": lambda v: parse_flag(v, default=False),
    "spoolman_refresh_s": lambda v: _capabilities.parse_refresh(v),
}
_config: dict = {"last": None}
CONFIG_SYNCED = "config_synced"   # in the settings file: the plugin manager's copy as last synced


def config_view(settings: dict) -> dict:
    return {key: settings[key] for key in CONFIG_KEYS if key in settings}


def public_config(settings: dict) -> dict:
    """The plugin manager's copy: the Spoolman address without its user name and password, which stay only in
    Spooler's own settings file (readable by this user only)."""
    view = config_view(settings)
    if isinstance(view.get("spoolman_url"), str):
        view["spoolman_url"] = split_auth(view["spoolman_url"])[0]
    return view


def sync_config(capability) -> None:
    """Keep the plugin manager's copy and the settings file the same. A change made in the
    plugin manager since the last sync (also one of an earlier session) wins; otherwise the file is copied there.
    Never raises."""
    if not (callable(getattr(capability, "get_config", None)) and callable(getattr(capability, "save_config", None))):
        return
    try:
        raw = json.loads(capability.get_config() or "{}")
        stored = config_view(raw) if isinstance(raw, dict) else {}
        unsynced = stored   # with no record of the last sync: the copy as if nothing was edited there since
        if isinstance(raw, dict) and "save_calibration" not in raw and "send_saved_copies" in raw \
                and not parse_flag(raw["send_saved_copies"], True):
            stored = {**stored, "save_calibration": "never"}  # an older config's "don't send saved copies"
        settings = get_settings()
        here, last = public_config(settings), _config["last"]
        if last is None:
            # A new session: the copy synced last, kept in the file, since the plugin manager keeps its copy across
            # restarts. Without one, the file wins: an old copy there must never undo a later save or hand edit.
            # (An older version's "don't send saved copies" is still taken over.)
            last = settings.get(CONFIG_SYNCED) if isinstance(settings.get(CONFIG_SYNCED), dict) else unsynced
        if stored and stored != last and stored != here:
            changed = {}
            for key, value in stored.items():
                # Only what was changed there since the last sync: the other keys may have been saved in Spooler since.
                if (last is not None and last.get(key) == value) or here.get(key) == value:
                    continue
                try:
                    if value is not None:
                        changed[key] = CONFIG_KEYS[key](value)
                except Exception:
                    log.warning("Ignored %s=%r from OrcaSlicer's plugin manager", key, value)
            if changed:
                if not update_settings(changed):
                    return   # not saved: tried again on the next sync
                settings = {**settings, **changed}
                log.info("Took %s from OrcaSlicer's plugin manager", ", ".join(sorted(changed)))
                _capabilities.auto_keep_check()
        current = public_config(settings)
        if current != stored and not capability.save_config(json.dumps(current)):
            # Not stored: the last synced copy stays, so its old values aren't taken for an edit made there.
            log.warning("OrcaSlicer did not store Spooler's settings in the plugin manager")
            return
        _config["last"] = current
        if settings.get(CONFIG_SYNCED) != current:
            update_settings({CONFIG_SYNCED: current})
    except Exception:
        log.exception("Could not sync the plugin manager's settings")


def default_config() -> dict:
    """What the plugin manager's Restore defaults puts back."""
    settings = dict(get_settings())
    defaults = {**settings, "low_stock_grams": LOW_DEFAULT, "plate_check": True,
                "plate_margin_percent": DEFAULT_MARGIN, "weight_display": "both", "show_cart": False,
                "spool_columns": 1, "auto_send": True, "confirm_send": False, "save_calibration": "ask",
                "auto_keep_slots": False, "spoolman_refresh_s": REFRESH_DEFAULT}
    return public_config(defaults)  # The Spoolman address and source stay: they are yours.


def current_spools() -> list[dict]:
    """The cached spool list of the source in Settings now; [] while the cache holds another one's (Settings moved,
    maybe in another OrcaSlicer window, and nothing was read since): spool ids are only unique within one server."""
    key = _spoolman_sync.current_origin()[0]   # a move drops the old source's cache
    return (_spool_cache["spools"] or []) if _spool_cache["url"] == key else []


_placed: dict = {}   # (spool source, spool id) -> (number of the write, location)
_place_seq = {"n": 0}   # writes so far: a clock can't order a write and a read within one tick (15.6 ms on Windows)
_place_lock = threading.Lock()   # guards both


def _set_locations(rows: list[dict], moves: dict) -> None:
    for sid, location in moves.items():
        row = _moonraker._spool_by_id(sid, rows)
        if row is not None:
            row["location"] = location


def place_spools(moves: dict) -> None:
    """Put the locations Spooler just wrote to Spoolman, {spool id: location}, in the lists it keeps, all in one step.
    A list read that began before the write takes them too when it arrives (get_spools): its answer can still hold
    the old locations, and a slot would go back to its earlier spool (#226)."""
    pinned = getattr(_spoolman_sync._op, "origin", None)
    if pinned is not None and not _spoolman_sync.origin_live(pinned):
        return   # Settings moved on: the lists kept now are another server's
    key = (pinned or _spoolman_sync.current_origin())[0]
    kept = _sources.list_key(key)
    with _place_lock:
        _place_seq["n"] += 1
        seq = _place_seq["n"]
        _placed.update({(key, sid): (seq, location) for sid, location in moves.items()})
        _set_locations(_spool_cache["spools"] or [], moves)
        if _sources._listed["key"] == kept:   # other rows than the cache's once something else read the list
            _set_locations(_sources._listed["spools"] or [], moves)


def get_spools(spoolman_url: str) -> dict:
    """Return ``{"ok": True, "spools": [...]}`` or ``{"ok": False, "error": "..."}``."""
    path = "spool?allow_archived=true" if display_settings()["archived"] else "spool"
    with _place_lock:
        began = _place_seq["n"]
    try:
        data = _sources._spoolman_open(spoolman_url, path)
        if not isinstance(data, list):
            raise ValueError(_i18n.tr("Spoolman sent a spool list Spooler doesn't understand"))
        data = [spool for spool in data if isinstance(spool, dict)]
    except OSError as exc:   # no answer (URLError), or one that broke off (a timeout while reading)
        error = _sources.unreachable(exc, spoolman_url)
        _report("Spool list", error)
        _sources.heard(spoolman_url, False, error)
        return {"ok": False, "error": error}
    except Exception as exc:
        _report("Spool list", str(exc), exc_info=True)
        _sources.heard(spoolman_url, False, str(exc))
        return _sources.unread(exc)
    _report("Spool list", None)
    _sources.heard(spoolman_url, True)
    pinned = getattr(_spoolman_sync._op, "origin", None)
    if pinned is not None and not _spoolman_sync.origin_live(pinned):
        return {"ok": True, "spools": data}  # read from a source the settings left: don't cache it
    # Archived spools are only for the Spools tab: everything else reads the cache.
    tags = _rfid.rfid_known(spoolman_url, data, path != "spool")   # may ask Spoolman: not under the lock
    with _place_lock:
        _set_locations(data, {sid: location for (url, sid), (seq, location) in _placed.items()
                              if url == spoolman_url and seq > began})
        _spool_cache.update(url=spoolman_url, time=time.monotonic(), spools=active_spools(data), **tags)
    _peers.publish_stock(spoolman_url, data)   # for u1control, only while it shows the stock
    notices = low_stock_crossed(spoolman_url, _spool_cache["spools"])
    if notices:
        _filament_profiles.spawn(lambda: [_plate_check.push_notice("warning", text) for text in notices])
    return {"ok": True, "spools": data}


_low_seen: dict = {"url": None, "ids": set(), "limit": None}
_low_lock = threading.Lock()


def low_stock_crossed(url: str, spools: list[dict]) -> list[str]:
    """Notice texts for spools that just dropped below the low-stock grams. The first list for an
    address only seeds the set, so nothing fires at start-up; a refilled spool re-arms."""
    limit = parse_low(get_settings().get("low_stock_grams"))
    low = {str(s.get("id")): s for s in spools
           if limit > 0 and isinstance(s.get("remaining_weight"), (int, float)) and s["remaining_weight"] < limit}
    with _low_lock:
        # A new address or a new limit only seeds the set: raising the limit is not a spool dropping under it.
        seeded = _low_seen["url"] == url and _low_seen.get("limit") in (None, limit)
        fresh = [s for key, s in low.items() if key not in _low_seen["ids"]]
        _low_seen.update(url=url, ids=set(low), limit=limit)
    if not seeded or not display_settings()["low_notice"]:
        return []
    return [_i18n.tr("Spooler: {spool} is down to {grams} g", spool=_rfid._spool_label(s), grams=_i18n.fmt_num(s["remaining_weight"]))
            for s in fresh]


def use_first_id(spools: list[dict]) -> dict:
    """{filament id: spool id}: of 2+ live spools of a filament, the opened one to finish first,
    by first used, else registered, else lowest id. An empty spool (0 g left) is not live: there is
    nothing on it to use first, so the next opened spool gets it, or none does."""
    groups: dict = {}
    for s in spools:
        fid = (s.get("filament") or {}).get("id")
        left = s.get("remaining_weight")
        if fid is not None and not s.get("archived") and not (isinstance(left, (int, float)) and left <= 0):
            groups.setdefault(fid, []).append(s)
    pick = {}
    for fid, group in groups.items():
        opened = [s for s in group if s.get("first_used") or (s.get("used_weight") or 0) > 0]
        if len(group) > 1 and opened:
            pick[fid] = min(opened, key=lambda s: (s.get("first_used") or s.get("registered") or "\uffff", s.get("id") or 0))["id"]
    return pick


def active_spools(spools: list) -> list:
    return [s for s in spools if isinstance(s, dict) and not s.get("archived")]



# ---- LAN requests ------------------------------------------------------------------------------------------------
# OrcaSlicer's plugin audit matches a urllib.Request grant against the full URL, query included, so every new
# file name (Moonraker's /server/files/metadata?filename=...) or spool id (Spoolman's /api/v1/spool/<id>) asked the
# user again, and the request failed while the prompt was open. http.client's network events are matched by host
# and port, so one grant of the Spoolman or printer address covers every path on it (as anycubic._kx_http does).

_REDIRECTS = (301, 302, 303, 307, 308)


class LanResponse:
    """What urlopen hands back, for the parts Spooler uses: a context manager with read(), status/code and headers."""

    def __init__(self, resp: http.client.HTTPResponse, conn: http.client.HTTPConnection, url: str,
                 timeout: float = TIMEOUT):
        self._resp, self._conn, self.url = resp, conn, url
        self._deadline = time.monotonic() + max(timeout, 1.0) * READ_TIME_FACTOR
        self.status = self.code = resp.status
        self.reason = resp.reason
        self.headers = resp.headers

    def read(self, amt: int | None = None) -> bytes:
        """The body (or amt bytes of it), at most READ_MAX bytes and within the read deadline; URLError past either:
        a server that never stops sending can't hold the worker or fill OrcaSlicer's memory."""
        if amt is not None and amt >= 0:
            return self._resp.read(amt)
        return read_capped(self._resp, READ_MAX, self._deadline)

    def getcode(self) -> int:
        return self.status

    def getheader(self, name: str, default=None):
        return self._resp.getheader(name, default)

    def geturl(self) -> str:
        return self.url

    def close(self) -> None:
        try:
            self._resp.close()
        finally:
            self._conn.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc) -> None:
        self.close()


READ_MAX = 64 * 1024 * 1024   # bytes of one answer (a Spoolman spool list is a few MB)
ERROR_MAX = 1024 * 1024        # bytes of an error answer's body
READ_TIME_FACTOR = 6           # a whole answer within this many socket timeouts


def read_capped(resp, limit: int, deadline: float) -> bytes:
    """Read a response to its end in chunks, raising URLError past limit bytes or the deadline (time.monotonic())."""
    chunks, size = [], 0
    while True:
        chunk = resp.read(65536)
        if not chunk:
            return b"".join(chunks)
        size += len(chunk)
        if size > limit:
            raise urllib.error.URLError(f"the answer is larger than {limit} bytes")
        if time.monotonic() > deadline:
            raise urllib.error.URLError("the answer took too long to arrive")
        chunks.append(chunk)


def lan_urlopen(req, timeout: float = TIMEOUT, redirects: int = 3) -> LanResponse:
    """urllib.request.urlopen for an address on the user's network (Spoolman, Moonraker), through http.client so
    OrcaSlicer asks once per host instead of once per URL. Raises like urlopen: URLError (reason = the OSError)
    when nothing answers, HTTPError for an answer outside 2xx. Redirects are followed only on the same host."""
    if isinstance(req, str):
        try:
            req = urllib.request.Request(req)
        except ValueError as exc:
            raise urllib.error.URLError(f"not a usable address: {exc}") from exc
    url, method, data = req.full_url, req.get_method(), req.data
    headers = {k: v for k, v in req.header_items()}
    headers.setdefault("Connection", "close")
    for _ in range(redirects + 1):
        try:   # a bad port ("host:99999", "host:abc") or bracket ("[::1") is not sent: URLError, as promised
            parts = urllib.parse.urlsplit(url)
            port = parts.port
        except ValueError as exc:
            raise urllib.error.URLError(f"not a usable address: {exc}") from exc
        if parts.scheme not in ("http", "https") or not parts.hostname:
            raise urllib.error.URLError(f"not an http(s) address: {url[:80]}")
        kind = http.client.HTTPSConnection if parts.scheme == "https" else http.client.HTTPConnection
        conn = kind(parts.hostname, port, timeout=timeout)
        target = (parts.path or "/") + (f"?{parts.query}" if parts.query else "")
        try:   # the connection on its own first: a failure here (machine off, no route, timeout) sent nothing
            conn.connect()
        except OSError as exc:
            conn.close()
            failed = urllib.error.URLError(exc)
            failed.not_sent = True   # read by rfid.maybe_applied: a booking stays open, not "unknown"
            raise failed from exc
        try:
            conn.request(method, target, body=data, headers=headers)
            resp = conn.getresponse()
        except (OSError, http.client.HTTPException) as exc:
            conn.close()
            raise urllib.error.URLError(exc) from exc
        location = resp.getheader("Location")
        if resp.status in _REDIRECTS and location:
            new = urllib.parse.urljoin(url, location)
            resp.close()
            conn.close()
            if not same_place(new, url):   # its user name, password or API key go nowhere else: no other port or scheme
                raise urllib.error.HTTPError(url, resp.status, "redirected to another host", resp.headers, None)
            if resp.status in (301, 302) and method not in ("GET", "HEAD", "POST"):
                # As browsers and curl: only a POST becomes a GET. A PATCH, PUT or DELETE re-sent as a GET would be
                # a read answered 200, and the write reported done though nothing changed.
                raise urllib.error.HTTPError(url, resp.status, "redirected; the request was not applied", resp.headers, None)
            if resp.status == 303 or (resp.status in (301, 302) and method == "POST"):
                method, data = "GET", None
                headers = {k: v for k, v in headers.items() if k.lower() not in ("content-type", "content-length")}
            url = new
            continue
        if not 200 <= resp.status < 300:
            try:
                body = resp.read(ERROR_MAX)
            finally:
                conn.close()
            raise urllib.error.HTTPError(url, resp.status, resp.reason, resp.headers, io.BytesIO(body))
        return LanResponse(resp, conn, url, timeout)
    raise urllib.error.HTTPError(url, 310, "too many redirects", None, None)

# ---- Network permission origins (GitHub #168) ----------------------------------------------------------------------
# OrcaSlicer grants a canonical scheme://host for every port, path and query on that host, and saves a runtime approval
# of a urllib URL for that exact URL only. So the user's own addresses are declared at load as scheme://host, and a
# need that comes up later asks for its scheme://host through the audit hook (ask_origin).

MAX_ORIGINS = 32
_PROBE = urllib.request.OpenerDirector()   # no handlers: open() raises urllib's audit event and reaches nothing


def permission_origin(address: object) -> str:
    """scheme://host (lowercase, no user, port or path) of an address, "http://" when it has no scheme; "" if unusable."""
    text = str(address or "").strip() if isinstance(address, str) else ""
    try:
        parts = urllib.parse.urlsplit(text if "://" in text else "http://" + text)
        host = parts.hostname
    except ValueError:
        return ""
    # OrcaSlicer's own grant matcher (PluginAuditManager::normalize_network_url) takes any host but one with
    # white space or /?#@ in it: "spool_man" and "müller.local" are asked about and granted like any other.
    if parts.scheme not in ("http", "https") or not host or re.search(r"[\s/?#@\\]", host):
        return ""
    return f"{parts.scheme}://[{host}]" if ":" in host else f"{parts.scheme}://{host}"


def _origins(addresses) -> list[str]:
    return list(dict.fromkeys(o for o in map(permission_origin, addresses) if o))


def saved_origins(settings: dict) -> list[str]:
    """The Spoolman address, the saved printers' and the Moonraker hosts seen before (network_origins), as origins."""
    printers = settings.get("printers")
    ips = [p.get("ip") for group in (printers.values() if isinstance(printers, dict) else ())
           if isinstance(group, list) for p in group if isinstance(p, dict)]
    return _origins([settings.get("spoolman_url"), *ips, *_known_origins(settings)])


def _known_origins(settings: dict) -> list:
    known = settings.get("network_origins")
    return known if isinstance(known, list) else []


def remember_origins(addresses) -> None:
    """Keep the origins of hosts found this session (the Moonraker printers in the presets) for the next load."""
    new = _origins(addresses)
    if set(new) - set(_known_origins(get_settings())):
        update_settings(lambda s: {"network_origins": _origins([*_known_origins(s), *new])[-MAX_ORIGINS:]})


def ask_origin(url: str) -> bool:
    """Ask OrcaSlicer for url's scheme://host at runtime: orca.request_permissions works only while the plugin
    registers. On the UI thread OrcaSlicer asks at once and saves a yes for the whole host. False when refused."""
    try:
        _PROBE.open(permission_origin(url))
        return True
    except (PermissionError, ValueError, urllib.error.URLError) as exc:
        log.info("Network permission for %s not given yet: %s", permission_origin(url), exc)
        return False


def same_place(a: str, b: str) -> bool:
    """Same scheme, host and port (the scheme's default when none is given): where a redirect may take credentials."""
    try:
        pa, pb = urllib.parse.urlsplit(a), urllib.parse.urlsplit(b)
        ports = (pa.port or {"http": 80, "https": 443}.get(pa.scheme.lower()), pb.port or {"http": 80, "https": 443}.get(pb.scheme.lower()))
    except ValueError:
        return False
    return (pa.scheme.lower(), (pa.hostname or "").lower(), ports[0]) == (pb.scheme.lower(), (pb.hostname or "").lower(), ports[1])


def split_auth(url: str) -> tuple[str, dict]:
    """(address without user name and password, {"Authorization": ...} for them or {}): urllib can't
    open an address that holds them, so they go as HTTP basic auth."""
    parts = urllib.parse.urlsplit(url)
    if parts.username is None:
        return url, {}
    pair = f"{urllib.parse.unquote(parts.username)}:{urllib.parse.unquote(parts.password or '')}"
    netloc = parts.netloc.rpartition("@")[2]
    return (urllib.parse.urlunsplit(parts._replace(netloc=netloc)),
            {"Authorization": "Basic " + base64.b64encode(pair.encode("utf-8")).decode("ascii")})


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import capabilities as _capabilities  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
