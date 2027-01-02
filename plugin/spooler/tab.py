# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""The tab icon, the page and the UI language."""

import base64
import json
import os
import pkgutil
import re

import orca

from . import core as _core

LOGO_DATA_URI = (
    "data:image/svg+xml;base64,"
    "PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHdpZHRoPSIxMDI0IiBoZWlnaHQ9IjEwMjQiIHZpZX"
    "dCb3g9IjAgMCAxMjggMTI4IiByb2xlPSJpbWciIGFyaWEtbGFiZWxsZWRieT0idGl0bGUiPgo8dGl0bGUgaWQ9InRpdGxl"
    "Ij5TcG9vbGVyPC90aXRsZT4KPGRlZnM+CiAgPGxpbmVhckdyYWRpZW50IGlkPSJlbmFtZWwiIHgxPSIuMjIiIHgyPSIuNz"
    "giIHkyPSIxIj4KICAgIDxzdG9wIHN0b3AtY29sb3I9IiNmZDY1YTAiLz48c3RvcCBvZmZzZXQ9Ii41IiBzdG9wLWNvbG9y"
    "PSIjZDMyMzczIi8+PHN0b3Agb2Zmc2V0PSIxIiBzdG9wLWNvbG9yPSIjODcwNTUzIi8+CiAgPC9saW5lYXJHcmFkaWVudD"
    "4KICA8bGluZWFyR3JhZGllbnQgaWQ9InJpbSIgeDI9IjAiIHkyPSIxIj4KICAgIDxzdG9wIHN0b3AtY29sb3I9IiNmZmYi"
    "IHN0b3Atb3BhY2l0eT0iLjQzIi8+PHN0b3Agb2Zmc2V0PSIuNCIgc3RvcC1jb2xvcj0iI2ZmZiIgc3RvcC1vcGFjaXR5PS"
    "IuMDQiLz48c3RvcCBvZmZzZXQ9IjEiIHN0b3AtY29sb3I9IiM1MTA4M2EiIHN0b3Atb3BhY2l0eT0iLjM2Ii8+CiAgPC9s"
    "aW5lYXJHcmFkaWVudD4KICA8bGluZWFyR3JhZGllbnQgaWQ9ImljZSIgeDI9Ii4yNSIgeTI9IjEiPjxzdG9wIHN0b3AtY2"
    "9sb3I9IiNmZmZmZmYiLz48c3RvcCBvZmZzZXQ9IjEiIHN0b3AtY29sb3I9IiNmZmI4ZGQiLz48L2xpbmVhckdyYWRpZW50"
    "PgogIDxsaW5lYXJHcmFkaWVudCBpZD0ic2lnbmFsIiB4Mj0iLjIiIHkyPSIxIj48c3RvcCBzdG9wLWNvbG9yPSIjZmZlZT"
    "k3Ii8+PHN0b3Agb2Zmc2V0PSIxIiBzdG9wLWNvbG9yPSIjZmZhZjUzIi8+PC9saW5lYXJHcmFkaWVudD4KICA8bGluZWFy"
    "R3JhZGllbnQgaWQ9IndlbGwiIHgyPSIwIiB5Mj0iMSI+PHN0b3Agc3RvcC1jb2xvcj0iIzUxMDgzYSIvPjxzdG9wIG9mZn"
    "NldD0iMSIgc3RvcC1jb2xvcj0iIzg3MDU1MyIvPjwvbGluZWFyR3JhZGllbnQ+CiAgPGZpbHRlciBpZD0ibGlmdCIgeD0i"
    "LTQwJSIgeT0iLTQwJSIgd2lkdGg9IjE4MCUiIGhlaWdodD0iMjAwJSIgY29sb3ItaW50ZXJwb2xhdGlvbi1maWx0ZXJzPS"
    "JzUkdCIj4KICAgIDxmZURyb3BTaGFkb3cgZHg9IjAiIGR5PSI0IiBzdGREZXZpYXRpb249IjMuMyIgZmxvb2QtY29sb3I9"
    "IiM1MTA4M2EiIGZsb29kLW9wYWNpdHk9Ii4zOCIvPgogICAgPGZlRHJvcFNoYWRvdyBkeD0iMCIgZHk9IjEuMiIgc3RkRG"
    "V2aWF0aW9uPSIuMzUiIGZsb29kLWNvbG9yPSIjNTEwODNhIiBmbG9vZC1vcGFjaXR5PSIuMjgiLz4KICA8L2ZpbHRlcj4K"
    "PC9kZWZzPgo8cmVjdCB3aWR0aD0iMTI4IiBoZWlnaHQ9IjEyOCIgcng9IjMwIiBmaWxsPSJ1cmwoI2VuYW1lbCkiLz4KPH"
    "JlY3QgeD0iMSIgeT0iMSIgd2lkdGg9IjEyNiIgaGVpZ2h0PSIxMjYiIHJ4PSIyOSIgZmlsbD0ibm9uZSIgc3Ryb2tlPSJ1"
    "cmwoI3JpbSkiIHN0cm9rZS13aWR0aD0iMS41Ii8+CjxnIGZpbHRlcj0idXJsKCNsaWZ0KSIgZmlsbD0iI2ZmZiIgc3Ryb2"
    "tlLWxpbmVjYXA9InJvdW5kIiBzdHJva2UtbGluZWpvaW49InJvdW5kIj4KPGcgdHJhbnNmb3JtPSJyb3RhdGUoLTIzIDY0"
    "IDY0KSI+CjxlbGxpcHNlIGN4PSI4MCIgY3k9IjYyIiByeD0iMjUiIHJ5PSI0MSIgZmlsbD0idXJsKCNpY2UpIi8+CjxwYX"
    "RoIGQ9Ik00NyAyOEg3OEMxMDYgMjggMTA2IDk2IDc4IDk2SDQ3WiIgZmlsbD0idXJsKCNzaWduYWwpIi8+CjxwYXRoIGQ9"
    "Ik02NSAzMEM4NiAzOCA4NiA4NiA2NSA5NE03NCAzMEM5NSAzOCA5NSA4NiA3NCA5NCIgZmlsbD0ibm9uZSIgc3Ryb2tlPS"
    "IjODcwNTUzIiBzdHJva2Utd2lkdGg9IjMiIG9wYWNpdHk9Ii40MyIvPgo8ZWxsaXBzZSBjeD0iNDgiIGN5PSI2MiIgcng9"
    "IjI3IiByeT0iNDEiIGZpbGw9InVybCgjaWNlKSIvPgo8ZWxsaXBzZSBjeD0iNDQiIGN5PSI2MSIgcng9IjI0IiByeT0iND"
    "AiLz4KPGVsbGlwc2UgY3g9IjQ0IiBjeT0iNjEiIHJ4PSIxMiIgcnk9IjIwIiBmaWxsPSJ1cmwoI3dlbGwpIi8+CjxwYXRo"
    "IGQ9Ik00MSA0MkMyOSA0NyAyOSA3NSA0MSA4MEM0NSA3NCA0NiA1MyA0MSA0MiIgZmlsbD0iI2QzMjM3MyIvPgo8L2c+Cj"
    "xwYXRoIGQ9Ik05MiA1NlE5NCA2MyA5MyA3NFY4NlE5MyA5OCAxMDUgOThIMTA5IiBmaWxsPSJub25lIiBzdHJva2U9InVy"
    "bCgjc2lnbmFsKSIgc3Ryb2tlLXdpZHRoPSI3Ii8+CjwvZz4KPC9zdmc+Cg=="
)

# Tab icon: the brand tile (assets/orca-cloud/spooler-tile.png) at 40x40 with transparent corners,
# the same bytes as assets/spooler-plugin-icon.png. OrcaSlicer draws it 20 px high. get_icon() must return the
# path of an image file; SVG markup or a data: URI shows no icon. OrcaSlicer drops the extension and tries .svg
# first, so the file needs a new name: the spooler_tab.svg older versions wrote would win over spooler_tab.png.
TAB_ICON_PNG = (
    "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"
)
TAB_ICON_FILE = _core.DATA_DIR / "spooler-icon.png"


def icon_path() -> str:
    try:
        png = base64.b64decode(TAB_ICON_PNG)
        if not TAB_ICON_FILE.exists() or TAB_ICON_FILE.read_bytes() != png:
            TAB_ICON_FILE.parent.mkdir(parents=True, exist_ok=True)
            tmp = _core.tmp_name(TAB_ICON_FILE)   # in one step: another window may be reading it
            try:
                tmp.write_bytes(png)
                os.replace(tmp, TAB_ICON_FILE)
            finally:
                tmp.unlink(missing_ok=True)
    except OSError:
        _core.log.exception("Could not write the tab icon to %s", TAB_ICON_FILE)
        return ""
    return str(TAB_ICON_FILE)


# The UI: one compiled Vue 3 page (ui/, shared Orca UI foundation), written by scripts/embed_ui.py to
# app.html next to this file (spooler/app.html in the wheel); its hash, size and licences are at the end of this file. The native tab, the separate spool window and the separate Settings window all serve
# it; the boot JSON says which surface it is and carries the saved settings.
UI_LANGUAGES = ("auto", "en", "pt-BR", "es", "de", "zh-CN", "pl", "ru", "fr", "tr")
# OrcaSlicer's language codes ("pt_BR", "es", "de", "zh_CN", "zh_TW", "pl_PL", "ru_RU", "fr_FR", "tr_TR") by their language part. Traditional
# Chinese takes the Simplified texts: closer to its reader than English. The page maps them the same way.
_LANGUAGE_OF = {"en": "en", "pt": "pt-BR", "es": "es", "de": "de", "zh": "zh-CN", "pl": "pl", "ru": "ru", "fr": "fr", "tr": "tr"}
_lang: dict = {"value": None}


def _read_page() -> str:
    """The page file: from the package (pkgutil reads it from a folder or a zip alike), else the file next to this one."""
    if __package__:
        data = pkgutil.get_data(__package__, "app.html")
        if data is None:
            raise FileNotFoundError("app.html is missing from the spooler package")
        return data.decode("utf-8")
    return (_core.PLUGIN_DIR / "app.html").read_text(encoding="utf-8")


# Read once, while the package imports, like the page that used to be inside the code. OrcaSlicer's sandbox checks
# every file a plugin opens during a capability call such as get_ui(), where a refused or failed read leaves the
# tab blank (0.32.1 to 0.32.3 read it there); a module import is not checked. An error is kept and shown instead.
try:
    _PAGE, _PAGE_ERROR = _read_page(), ""
except Exception as exc:  # noqa: BLE001 - shown on the error page, never raised at import
    _PAGE, _PAGE_ERROR = "", f"{type(exc).__name__}: {exc}"
    _core.log.exception("Could not read the page app.html")


def ui_page() -> str:
    """The served page, as read at import."""
    if _PAGE_ERROR:
        raise RuntimeError("Could not read the page app.html: " + _PAGE_ERROR)
    return _PAGE


def _json_for_html(data: object) -> str:
    """JSON safe inside a <script> block: no literal <, > or & can end it or open a tag."""
    return json.dumps(data).replace("<", "\\u003c").replace(">", "\\u003e").replace("&", "\\u0026")


_host_lang: dict = {"value": None}   # the last language OrcaSlicer gave, for a thread app_info refuses


def host_language() -> str | None:
    """OrcaSlicer's UI language (e.g. "pt_BR"): `orca.host.app_info()["language"]` on OrcaSlicer 2.5+ (UI thread
    only; on another thread the last one read), else `orca.host.app_language()` of the pre-release builds that
    had it, else None. The page and tr() map it to a language Spooler has, else English; an explicit choice wins."""
    refused = False
    try:
        lang = orca.host.app_info().get("language")
    except AttributeError:   # no app_info, or it gave no dict
        lang = None
    except Exception:  # noqa: BLE001 - app_info answers on the UI thread only
        lang, refused = None, True
    if not (isinstance(lang, str) and lang):
        try:
            attr = orca.host.app_language
            lang = attr() if callable(attr) else attr
        except Exception:  # noqa: BLE001 - an optional host call; the page has its own fallback
            lang = None
    if isinstance(lang, str) and lang:
        _host_lang["value"] = lang
        return lang
    return _host_lang["value"] if refused else None


def ui_language() -> str:
    value = _core.get_settings().get("ui_language")
    return value if value in UI_LANGUAGES else "auto"


def save_ui_language(value: object) -> None:
    """The page's language choice ("auto" or one of UI_LANGUAGES); anything else is ignored."""
    if value in UI_LANGUAGES:
        _core.update_settings({"ui_language": value})
        text_language(fresh=True)


def normalize_language(value: object) -> str | None:
    """A language code as one of Spooler's languages: "pt_BR" → "pt-BR", "es_ES" → "es", "de" → "de",
    "zh_CN" and "zh_TW" → "zh-CN", "pl_PL" → "pl", "ru_RU" → "ru", "fr_FR" and "fr_CA" → "fr", "tr_TR" and "tr" → "tr", any English → "en"; None for the rest and for anything
    that isn't text."""
    if not isinstance(value, str):
        return None
    return _LANGUAGE_OF.get(re.split(r"[-_]", value.strip().lower())[0])


def text_language(fresh: bool = False) -> str:
    """The language of the texts worded in Python (notices, dialogs, action results, plate rows): the choice
    made on the page, else OrcaSlicer's language, else English. Kept after the first call, since worker
    threads word texts too; reading it again (fresh) happens on the UI thread: when a page is built and
    when the choice is saved."""
    if fresh or _lang["value"] is None:
        pref = ui_language()
        _lang["value"] = pref if pref != "auto" else normalize_language(host_language()) or "en"
    return _lang["value"]
