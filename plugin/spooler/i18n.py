# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""tr(): the Python-worded texts in the page's languages, and number formatting."""

import html
import re
import sys

from . import core as _core
from .i18n_fr import TEXT_FR as _FR
from .i18n_presets import TEXT_ROWS as _MORE
from .i18n_rows_a import TEXT_ROWS as _ROWS_A
from .i18n_rows_b import TEXT_ROWS as _ROWS_B
from .i18n_tr import TEXT_TR as _TR


def tr(text: str, /, **values: object) -> str:
    """text in the current language, with its {names} filled in. The English text is the key and what is
    shown when a language has no entry for it."""
    found = _TEXTS.get(_tab.text_language(), {}).get(text, text)
    return found.format(**values) if values else found


def _sentences(parts: list[str]) -> str:
    """Whole sentences in a row: a space between them, none in Chinese."""
    return ("" if _tab.text_language() == "zh-CN" else " ").join(parts)


def fmt_num(value: float, digits: int = 0, group: bool = False) -> str:
    """A number as the current language writes it: 1,234.5 in English and Chinese, 1.234,5 in German,
    Portuguese, Spanish and Turkish, 12 345,5 in Polish, Russian and French (Spanish and Polish group only from 10,000 up, as the page's
    Intl.NumberFormat does; Polish, Russian and French group with a no-break space, U+00A0: French's own U+202F
    is not in the page font)."""
    language = _tab.text_language()
    if group and not (language in ("es", "pl") and abs(value) < 10000):
        text = f"{value:,.{digits}f}"
    else:
        text = f"{value:.{digits}f}"
    if language in ("pt-BR", "es", "de", "tr"):
        text = text.replace(",", "\0").replace(".", ",").replace("\0", ".")
    elif language in ("pl", "ru", "fr"):
        text = text.replace(",", "\u00a0").replace(".", ",")
    return text


def fmt_money(amount: float, code: str) -> str:
    """An amount with its currency sign where the language puts it: "€1.23" (also Turkish), in German, Spanish,
    Polish, Russian and French "1,23 €"."""
    sign, text = _stats.CUR_SIGNS.get(code, code + " "), fmt_num(amount, 2)
    return f"{text}\u00a0{sign.strip()}" if _tab.text_language() in ("de", "es", "pl", "ru", "fr") else sign + text


# Python-worded texts in the page's other languages, by their English text: (pt-BR, es, de, zh-CN, pl, ru), in
# i18n_rows_a.py, i18n_rows_b.py and i18n_presets.py (data only, so each module stays under 150 kB). Terms follow
# OrcaSlicer's own translations (Spanish "carrete", "ranura", "perfil"; German "Spule", "Slot", "Profil", formal "Sie";
# Chinese "料盘", "槽位", "预设", "耗材丝", full-width punctuation; Polish "szpula", "slot", "profil", informal "ty";
# Russian "катушка", "слот", "профиль", "филамент", formal "вы"). French has its own table, TEXT_FR in i18n_fr.py
# (French "bobine", "emplacement", "profil", "filament", formal "vous"). Turkish has its own table, TEXT_TR in
# i18n_tr.py (Turkish "makara", "yuva", "profil", "filament", formal "siz").
# Spoolman data (names, vendors, notes) is never translated.
_TEXT_LANGS = ("pt-BR", "es", "de", "zh-CN", "pl", "ru")
_TEXT_ROWS: dict[str, tuple[str, str, str, str, str, str]] = {**_ROWS_A, **_ROWS_B, **_MORE}   # each module under 150 kB
_TEXTS = {lang: {en: row[i] for en, row in _TEXT_ROWS.items()} for i, lang in enumerate(_TEXT_LANGS)}
_TEXTS["fr"] = _FR
_TEXTS["tr"] = _TR


def settings_boot(current_url: str, low_stock_grams: float, plate_check: bool = True,
                  plate_margin: int = _core.DEFAULT_MARGIN, weight: str = "both", cart: bool = False,
                  source: str = "spoolman", progress: dict | None = None, columns: int = 1,
                  stats: dict | None = None, verified_url: str = "") -> dict:
    return {
        "url": current_url or "", "verified_url": verified_url, "default_url": _core.DEFAULT_SPOOLMAN_URL,
        "source": _sources.parse_source(source), "low_stock": low_stock_grams, "plate_check": bool(plate_check),
        "plate_margin": plate_margin, "weight_display": _core.parse_weights(weight), "show_cart": bool(cart),
        "spool_columns": _core.parse_columns(columns), "spool_view": _core.spool_view(), "progress": _core.parse_progress(progress), "stats": _core.parse_stats(stats),
        "display": _core.display_settings(), "drying": _core.drying_settings(), "presets": _filament_profiles.presets_settings(),
        "parents": _filament_profiles.parent_bases(_filament_profiles._ui_snap.get("parents") or []), "cur_code": _stats.cached_currency(current_url),
        "log_path": str(_core.LOG_FILE), "auto_keep_slots": _capabilities.auto_keep_on(), "refresh_s": _capabilities.refresh_secs(),
        "rfid_skipped": _rfid.rfid_skipped_count(),
        "save_calibration": _spoolman_sync.calibration_mode(), "auto_send": _spoolman_sync.auto_send_on(),
        "confirm_send": _spoolman_sync.confirm_send_on(), "project_check": _project_refresh.check_on(),
    }


def page_html(mode: str, view: str = "main", settings: dict | None = None, page: str = "") -> str:
    """The page for one surface, or error_page() when building it fails: OrcaSlicer leaves the tab an empty grey
    panel when get_ui() raises."""
    try:
        return _page_html(mode, view, settings, page)
    except Exception as exc:  # noqa: BLE001 - shown on the page and logged instead
        _core.log.exception("Could not build the %s page", mode)
        return error_page(exc)


def error_page(error: object) -> str:
    """A small page that says the real one failed, with the error and a Copy diagnostics button, instead of a
    blank tab. No settings, no app.html: only what is certain to work. Never raises."""
    try:
        return _error_page(error)
    except Exception:  # noqa: BLE001 - last resort: still not a blank tab
        _core.log.exception("Could not build the error page")
        return "<!doctype html><meta charset=utf-8><p>Spooler could not open its page. See spooler.log.</p>"


def _error_page(error: object) -> str:
    detail = f"{type(error).__name__}: {error}" if isinstance(error, BaseException) else str(error)
    diagnostics = "\n".join((
        f"{_core.PLUGIN_NAME} {_core.PLUGIN_VERSION} ({_core.BUILD_TARGET} build)",
        f"Python {sys.version.split()[0]}, {sys.platform}",
        f"Error: {_core.redact(detail)}",
        f"Log: {_core.LOG_FILE}",
    ))
    try:
        title, copy = tr("Spooler could not open its page."), tr("Copy diagnostics")
        log_at = tr("The log is at {path}.", path=_core.LOG_FILE)
    except Exception:  # noqa: BLE001 - the error page must not fail in turn
        title, copy, log_at = "Spooler could not open its page.", "Copy diagnostics", f"The log is at {_core.LOG_FILE}."
    esc = html.escape
    return f"""<!doctype html><html><head><meta charset="utf-8"><style>
body{{font:14px system-ui,sans-serif;margin:24px;color:#e6e6e6;background:#2b2b2b}}
@media (prefers-color-scheme:light){{body{{color:#222;background:#f4f4f4}}}}
h1{{font-size:16px}}pre{{white-space:pre-wrap;user-select:text;padding:8px;border:1px solid #8884}}
</style></head><body><h1>{esc(title)}</h1>
<p>{esc(log_at)}</p>
<pre id="d">{esc(diagnostics)}</pre><button id="c">{esc(copy)}</button>
<script>document.getElementById("c").onclick=function(){{var r=document.createRange();
r.selectNodeContents(document.getElementById("d"));var s=getSelection();s.removeAllRanges();s.addRange(r);
try{{document.execCommand("copy")}}catch(e){{}}}};</script></body></html>"""


def _page_html(mode: str, view: str = "main", settings: dict | None = None, page: str = "") -> str:
    """The page for one surface: "tab" (spool views + Settings), "main" (spool window) or "settings" (window).

    ``page`` is the settings page to open first (s-src, ...), as a "Settings" link in the spool window asked."""
    _tab.text_language(fresh=True)  # built on the UI thread: Python's own texts follow the same choice
    boot = {
        "mode": mode, "view": view, "version": _core.PLUGIN_VERSION, "lang": _tab.host_language(), "pref": _tab.ui_language(),
        "low_stock_default": _core.LOW_DEFAULT, "refresh_ms": _core.REFRESH_SECS * 1000, "display_defaults": _core.DISPLAY_DEFAULTS,
        "own_fields": sorted(_editor.EDITOR_OWN), "logo": _tab.LOGO_DATA_URI,
        "page": page if isinstance(page, str) and re.fullmatch(r"s-[a-z]{1,16}", page) else "",
        "settings": settings or settings_boot(_core.get_settings().get("spoolman_url", ""), _core.parse_low(_core.get_settings().get("low_stock_grams"))),
    }
    return fit_webview(_tab.ui_page().replace("__BOOT__", _tab._json_for_html(boot), 1))


# OrcaSlicer on Windows shows a page through WebView2, which takes at most 2 MiB once the page is base64-encoded:
# 1.5 MiB of UTF-8. A bigger page stays blank (0.30.0's tab was 1,573,958 bytes, 1,094 over, and never loaded).
WEBVIEW_PAGE_LIMIT = 1_572_864
_FONT_DATA = re.compile(r"url\(data:font/[\w.+-]+;base64,[A-Za-z0-9+/=]+\)(?:\s*format\([^)]*\))?")   # local() takes no format()


def fit_webview(html: str) -> str:
    """The page, without its embedded web fonts when they would push it over WEBVIEW_PAGE_LIMIT: it then draws
    in the system font instead of staying blank."""
    if len(html.encode("utf-8")) <= WEBVIEW_PAGE_LIMIT:
        return html
    lighter = _FONT_DATA.sub('local("Manrope")', html)
    size = len(lighter.encode("utf-8"))
    if size > WEBVIEW_PAGE_LIMIT:
        _core.log.warning("The page is %d bytes, over OrcaSlicer's %d on Windows; it may stay blank", size, WEBVIEW_PAGE_LIMIT)
    return lighter


def main_html() -> str:
    return page_html("main")


def settings_html(current_url: str, spoolman_info: dict, low_stock_grams: float,
                  plate_check: bool = True, plate_margin: int = _core.DEFAULT_MARGIN,
                  weight: str = "both", cart: bool = False, source: str = "spoolman",
                  progress: dict | None = None, columns: int = 1, stats: dict | None = None,
                  page: str = "") -> str:
    """``spoolman_info`` describes the saved URL, not whatever is typed in the field."""
    verified_url = _sources.clean_url(current_url) if spoolman_info.get("ok") else ""
    return page_html("settings", "settings", settings_boot(
        current_url, low_stock_grams, plate_check, plate_margin, weight, cart, source, progress, columns, stats,
        verified_url), page)


def tab_html(initial_view: str, current_url: str, low_stock_grams: float,
             plate_check: bool = True, plate_margin: int = _core.DEFAULT_MARGIN,
             weight: str = "both", cart: bool = False, source: str = "spoolman",
             progress: dict | None = None, columns: int = 1, stats: dict | None = None) -> str:
    """The spool views and Settings as two views of one page (the native tab)."""
    return page_html("tab", "main" if initial_view == "main" else "settings", settings_boot(
        current_url, low_stock_grams, plate_check, plate_margin, weight, cart, source, progress, columns, stats))


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import capabilities as _capabilities  # noqa: E402
from . import editor as _editor  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import project_refresh as _project_refresh  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
from . import stats as _stats  # noqa: E402
from . import tab as _tab  # noqa: E402
