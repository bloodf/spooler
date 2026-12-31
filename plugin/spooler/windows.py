# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""The Spooler tab and its windows: the page bridge."""

import json
import platform
import sys
import threading

import orca

from . import core as _core

_test_lock = threading.Lock()   # guards each bridge's _testing and _queued_test


def _never_raises(handler):
    """A host window's message callback: what a handler raises is logged, as SpoolerPage.on_message does,
    never thrown back into OrcaSlicer's window code."""
    def guarded(self, data):
        try:
            handler(self, data)
        except Exception:
            _core.log.exception("%s() raised (%s)", handler.__name__, _core.message_summary(data))
    return guarded


_refresh_lock = threading.Lock()


def _again_taken(view) -> bool:
    """A refresh worker's end, under the lock: True (and taken) when another read was asked for meanwhile, else
    False with the read marked finished, so a request arriving now starts its own."""
    with _refresh_lock:
        if view._again:
            view._again = False
            return True
        view._refreshing = False
        return False


def _refresh_done(view) -> None:
    """A refresh that failed ends here, under the lock (as _again_taken ends one that read): only the read that
    claimed _refreshing clears it, never a new one's claim."""
    with _refresh_lock:
        view._again = False
        view._refreshing = False


def _spawn_refresh(view, worker) -> None:
    try:
        _filament_profiles.spawn(worker, name="spooler-refresh")
    except BaseException:
        _refresh_done(view)
        raise


def _start_spool_detail(data: dict, post) -> None:
    """Keep history and the presets read on the UI thread on the same server and list generation."""
    origin = _spoolman_sync.current_origin()
    generation = data.get("origin", origin[1])
    if type(generation) is not int or generation != origin[1] or origin[0] == _sources.BAMBU_KEY:
        return
    sid, ref = data.get("id"), data.get("ref")
    send = _spoolman_sync.sendable(sid)

    def worker():
        if not _spoolman_sync.origin_live(origin):
            return
        detail = _stats.spool_detail(sid, send)
        if _spoolman_sync.origin_live(origin):
            post({"type": "spool_detail", "detail": detail, "origin": generation,
                  **({"ref": ref} if type(ref) is int else {})})

    _filament_profiles.spawn(worker, name="spooler-detail")


def _refresh_message(msg_type: str, data: dict, post) -> None:
    """Refresh project from Spoolman (#235): the page's preview, apply, open, folder, cancel and banner dismissal.
    On the UI thread, where OrcaSlicer lets a plugin export and open projects."""
    if msg_type == "refresh_preview":
        _project_refresh.start_preview(post)
    elif msg_type == "refresh_apply":
        _project_refresh.start_apply(data, post)
    elif msg_type == "refresh_open":
        post(_project_refresh.open_copy(data))
    elif msg_type == "refresh_folder":
        _project_refresh.show_folder()
    elif msg_type == "refresh_cancel":
        _project_refresh.cancel()
    elif msg_type == "refresh_dismiss":
        _project_refresh.dismiss()


def source_unchanged(src: str, url: str) -> bool:
    """Whether Save keeps the spool source and address already saved: that needs no new connection test, so the
    other settings save while Spoolman is unreachable (owner, SPL-047). A changed source needs a passed test."""
    if src != _sources.source():
        return False
    return src == "bambu" or _sources.clean_url(url) == _sources.clean_url(_core.get_settings().get("spoolman_url"))


def _form_update(now: dict, settings: dict, data: dict) -> dict:
    """Collect all submitted fields under update_settings' lock. Nothing takes effect until the write succeeds."""
    changes = dict(settings)
    for key, parse in (("display", _core.parse_display), ("drying", _core.parse_drying)):
        if isinstance(data.get(key), dict):
            changes[key] = parse(data[key])
    if isinstance(data.get("presets"), dict):
        changes["presets"] = _filament_profiles.form_presets(
            now, data["presets"], _spoolman_sync._origin_key(settings), data.get("confirm_gcode") is True,
            data.get("confirm_calibration_fields") is True)
    for key in ("auto_keep_slots", "auto_send", "confirm_send", "project_check"):
        if isinstance(data.get(key), bool):
            changes[key] = data[key]
    refresh = data.get("refresh_s")
    if type(refresh) is int and _capabilities.parse_refresh(refresh) == refresh:
        changes["spoolman_refresh_s"] = refresh
    if data.get("spool_view") is not None:
        changes["spool_view"] = _core.parse_view(data["spool_view"])
    if data.get("save_calibration") in _spoolman_sync.CALIBRATION_MODES:
        changes["save_calibration"] = data["save_calibration"]
    return changes


# Settings handlers shared by both hosts: the separate window (SpoolerWindow, OrcaSlicer without plugin pages) and
# the tab (SpoolerPage). Plain functions assigned in each class body, not a mixin: no multiple inheritance with a
# pybind11 base class (SPL-106). Written for the window, where the Settings window may be closed; the tab's view
# (_SettingsView) is always open.
def _host_save_settings(self, url, low_stock, plate_check=True,
                   plate_margin=_core.DEFAULT_MARGIN, weight="both", cart=False, src="spoolman",
                        progress=None, columns=None, stats=None, data=None):
    _core.sync_config(self)  # take a pending plugin-manager edit first, so this save wins over it
    settings = _core.settings_form(url, low_stock, plate_check, plate_margin, weight, cart, src, progress, columns, stats)
    if _core.update_settings(lambda now: _form_update(now, settings, data or {})):
        if data and isinstance(data.get("auto_keep_slots"), bool):
            _capabilities.auto_keep_check()
        _core.log.info("Settings saved (url=%s, low stock=%s g, filament check=%s, margin=%s%%)",
                 _core.split_auth(url or "")[0], settings["low_stock_grams"], settings["plate_check"],
                 settings["plate_margin_percent"])
        _core.sync_config(self)
        return True
    orca.host.ui.message(
        _i18n.tr("Could not write settings to {file}. Check that this folder is writable.", file=_core.SETTINGS_FILE),
        title=_core.PLUGIN_NAME,
        icon="error",
    )
    return False

def _host_check_connection(self, url, window, src=None, asked=False):
    src = _sources.parse_source(src or _sources.source())
    if src != "bambu" and not asked:
        # Here, on the thread the press came on, before a Test is queued: OrcaSlicer asks about a new address only
        # on the UI thread, and refuses it on the worker (where a queued Test runs), so it failed with no prompt.
        _core.ask_origin(url)
    with _test_lock:   # the check-and-queue and the worker's clear-and-take can't interleave
        if self._testing:
            # A Test pressed while another check runs goes next, not nowhere: dropped, the page stayed on "Testing…".
            self._queued_test = (url, window, src)
            return
        self._testing = True

    def worker():
        try:
            _test_answer()
        except Exception:
            _core.log.exception("Connection test failed")
        finally:   # whatever failed after the ping, _testing never stays set: every later Test would wait behind it
            with _test_lock:
                queued, self._queued_test = self._queued_test, None
                self._testing = False
        if queued:
            self._check_connection(*queued, asked=True)

    def _test_answer():
        try:
            info = _sources.bambu_ping() if src == "bambu" else _sources.ping(url)
        except Exception as exc:
            _core.log.exception("Connection test failed")
            info = _sources.unread(exc)
        _sources.heard(_sources.BAMBU_KEY if src == "bambu" else url, info.get("ok"),
              (info.get("account") or info.get("version")) if info.get("ok") else info.get("error"), sure=True)
        if src == "bambu":
            self._verified_bambu = bool(info.get("ok"))
        elif info.get("ok"):
            self._verified_url = _sources.clean_url(url)
            try:   # Settings shows "From Spoolman (SEK)" once connected; a failed read never fails the Test
                _stats.spoolman_currency(self._verified_url)
                info = {**info, "cur_code": _stats.cached_currency(self._verified_url)}
            except Exception as exc:
                _core.log.info("Could not read the currency from Spoolman: %s", exc)
        try:
            if window.is_open():
                window.post({"type": "test_result", "source": src, "url": url, **info, "requirements": _sources.requirements()})
        except Exception as exc:   # closed between the check and the post
            _core.log.debug("Could not post the test result: %s", exc)

    try:
        _filament_profiles.spawn(worker)
    except BaseException:
        with _test_lock:
            self._testing = False   # no thread: never testing for good
        raise

def _host_bambu_sign_in(self, data, window):
    if data.get("action") == "sign_out":
        self._verified_bambu = False

    def worker():
        result = _sources.bambu_sign_in(data)
        if window.is_open():
            window.post({"type": "bambu_auth_result", **result})

    _filament_profiles.spawn(worker)


@_never_raises
def _host_on_settings(self, data):
    msg_type = data.get("type") if isinstance(data, dict) else None
    if msg_type == "page_error":
        _core.log_page_error(data)
    elif msg_type in ("ready", "requirements"):  # Check again: the same test, counted at once
        # Only check the connection once the page confirms its message
        # listener is registered, so the result can never arrive too early.
        if self._settings_window is not None:
            self._check_connection(self._spoolman_url(), self._settings_window)
    elif msg_type == "test":
        url = (data.get("url") or "").strip()
        if self._settings_window is not None:
            self._check_connection(url, self._settings_window, data.get("source"))
    elif msg_type == "ofd":   # Settings > Presets: the Open Filament Database consent; revoke (refresh: read its list now, no longer offered by the page)
        window = self._settings_window
        if data.get("revoke") is True:
            _filament_profiles.set_ofd_consent(False)
        if window is not None:
            _filament_profiles.spawn(lambda: window.is_open() and window.post({"type": "ofd_state", **_filament_profiles.ofd_status(data.get("refresh") is True)}))
    elif msg_type == "save":
        # The page already gates Save; enforce it here too, before anything is written (SPL-047).
        url = (data.get("url") or "").strip()
        src = _sources.parse_source(data.get("source"))
        verified = source_unchanged(src, url) or (
            self._verified_bambu if src == "bambu" else _sources.clean_url(url) == self._verified_url)
        if not verified:
            if self._settings_window is not None:
                self._settings_window.post({
                    "type": "test_result",
                    "source": src,
                    "ok": False,
                    "url": url,
                    "error": _i18n.tr("Test the connection successfully before saving."),
                })
            return
        saved = self._save_settings(url, data.get("low_stock"), data.get("plate_check"),
                                    data.get("plate_margin"), data.get("weight_display"),
                                    data.get("show_cart"), src, data.get("progress"),
                                    data.get("spool_columns"), data.get("stats"), data=data)
        if saved:
            self._after_save()
            if self._settings_window is not None:
                self._settings_window.close()
        elif self._settings_window is not None:
            self._settings_window.post({"type": "settings_error"})  # the host dialog already explains the failure
    elif msg_type == "open_guide":
        _guide.open_guide()
    elif msg_type == "rfid_unskip":
        _rfid.rfid_unskip()
        if self._settings_window is not None:
            self._settings_window.post({"type": "rfid_skipped", "count": _rfid.rfid_skipped_count()})
    elif msg_type == "bambu_auth":
        if self._settings_window is not None:
            self._bambu_sign_in(data, self._settings_window)
    elif msg_type == "feedback":
        _plate_check.open_url(_core.FEEDBACK_URL)
    elif msg_type == "spoolman_help":
        _plate_check.open_url(_core.SPOOLMAN_HELP)
    elif msg_type == "check_update":
        if self._checking_update or self._settings_window is None:
            return
        self._checking_update = True
        window = self._settings_window

        def worker():
            result = _plate_check.get_release()
            self._checking_update = False
            if result["ok"]:
                self._release_url = result["url"]
                result["newer"] = _plate_check.is_newer(result["version"], _core.PLUGIN_VERSION)
            if window.is_open():
                window.post({"type": "update_result", **result})

        _filament_profiles.spawn(worker)
    elif msg_type == "release" and self._release_url.startswith("https://"):
        _plate_check.open_url(self._release_url)
    elif msg_type == "cancel" and self._settings_window is not None:
        self._settings_window.close()
    elif msg_type == "ui_language":
        _tab.save_ui_language(data.get("value"))


class SpoolerWindow(orca.script.ScriptPluginCapabilityBase):
    def __init__(self):
        super().__init__()
        self._panel = None
        self._settings_window = None
        self._verified_url = ""
        self._verified_bambu = False
        self._release_url = ""
        self._refreshing = False
        self._again = False   # a write finished while a read ran: that read is older than it
        self._testing = False
        self._queued_test = None
        self._checking_update = False

    def get_name(self):
        return _core.PLUGIN_NAME

    def _spoolman_url(self):
        return _core.get_settings().get("spoolman_url", "")

    def _after_save(self):
        self._open_panel()
        self._push_data()

    def _open_settings(self, page=None):
        if self._settings_window is not None and self._settings_window.is_open():
            return
        saved_url = self._spoolman_url()
        self._settings_window = orca.host.ui.create_window(
            html=_i18n.settings_html(
                saved_url,
                spoolman_info={"ok": False, "pending": True},
                source=_sources.source(),
                low_stock_grams=_core.parse_low(_core.get_settings().get("low_stock_grams")),
                plate_check=_core.plate_settings()[0],
                plate_margin=_core.plate_settings()[1],
                weight=_core.weight_mode(),
                cart=_core.cart_on(),
                progress=_core.progress_settings(),
                columns=_core.spool_columns(),
                stats=_core.stats_settings(),
                page=page or "",
            ),
            title=_i18n.tr("{plugin} - Settings & About", plugin=_core.PLUGIN_NAME),
            width=_core.SETTINGS_SIZE[0],
            height=_core.SETTINGS_SIZE[1],
            on_message=self._on_settings,
            on_close=self._on_settings_close,
        )

    _save_settings = _host_save_settings
    _check_connection = _host_check_connection
    _bambu_sign_in = _host_bambu_sign_in
    _on_settings = _host_on_settings

    def _on_settings_close(self):
        self._settings_window = None

    def on_unload(self):
        # Without this, open windows would outlive OrcaSlicer's shutdown.
        _core.log.info("Unloading")
        _live_updates.stop_workers()
        _peers.stop_presence()
        if self._panel is not None and self._panel.is_open():
            self._panel.close()
        if self._settings_window is not None and self._settings_window.is_open():
            self._settings_window.close()
        _guide.close_guide()

    def _post(self, data):
        """Post to the window if it is still open. Workers answer after their work is done, and the
        window may have closed meanwhile: the work (a booking, say) has still happened."""
        panel = self._panel
        try:
            if panel is not None and panel.is_open():
                panel.post(data)
        except Exception as exc:  # closed between the check and the post
            _core.log.debug("Could not post to the closed window: %s", exc)

    @_never_raises
    def on_message(self, data):
        msg_type = data.get("type") if isinstance(data, dict) else None
        if msg_type == "page_error":
            _core.log_page_error(data)
        elif msg_type in ("ready", "refresh"):
            if msg_type == "refresh":
                if data.get("manual") is True:   # the Refresh button, not the timed read
                    _live_updates.recheck_links()   # printers waiting for a login or not recognised: asked again now
                    _sources.bambu_refresh_now()   # Bambu Cloud read now, not after its 5 minutes
            else:   # once a session, after the grants: booking files without the Spoolman password (Neon #9)
                _filament_profiles.spawn(_stats.scrub_origins)
            _core.sync_config(self)
            self._push_data(fast=msg_type == "ready" or data.get("cached") is True)
        elif msg_type == "settings":
            self._open_settings(data.get("page"))
        elif msg_type == "order":
            _plate_check.open_search(data.get("query"))
        elif msg_type == "printers":
            if not _printers.save_from_page(data):   # refused: the page redraws from the saved printers now
                self._post(_printers.live_message())
        elif msg_type == "printer_trust":   # Printer replaced - trust new certificate
            _live_updates.trust_printer(data.get("id"))
            self._post(_printers.live_message())
        elif msg_type == "printer_remove":
            _printers.remove_auto(data.get("ip"), data.get("restore") is not True)
            self._post(_printers.live_message())
        elif msg_type == "live":
            self._post(_printers.live_message())
        elif msg_type == "rfid_skip":
            _rfid.rfid_skip(data.get("printer"), data.get("tag"))
            self._post(_printers.live_message())
        elif msg_type == "slice_pick":
            pick = _netprinters.take_pick(data)  # off the list now, so no reply sent meanwhile asks it again
            _filament_profiles.spawn(lambda: (_netprinters.apply_pick(pick, data), self._post(_printers.live_message())), name="spooler-slice-pick")
        elif msg_type == "slice_map":
            _netprinters.save_slice_map(data.get("map"))
        elif msg_type == "printer_code":
            _live_updates.save_printer_code(data.get("id"), data.get("code"))
        elif msg_type in ("usage_mode", "usage_book", "usage_undo", "usage_resolve"):
            _filament_profiles.spawn(lambda: self._post({"type": "usage", "usage": _stats.usage_action(data)}), name="spooler-usage")
        elif msg_type == "stats":
            _filament_profiles.spawn(lambda: self._post({"type": "stats", "stats": _stats.stats_data(data.get("period"))}), name="spooler-stats")
        elif msg_type == "stats_export":
            _filament_profiles.spawn(lambda: self._post({"type": "stats_export", **_stats.export_history(data.get("period"))}), name="spooler-export")
        elif msg_type == "spool_detail":
            _start_spool_detail(data, self._post)
        elif msg_type == "send":
            _spoolman_sync.start_send(self._post, chosen=data)
        elif msg_type in ("calibration_save", "calibration_skip"):
            _spoolman_sync.answer_calibration(data, self._post)
        elif msg_type == "sync_presets":
            _peers.start_preset_sync(self._post)
        elif msg_type == "spool_action":
            _editor.start_spool_action(data, self._post)
        elif msg_type == "moon_spool":
            _moonraker.start_moon_spool(data, self._post)
        elif msg_type == "tick":
            _spoolman_sync.auto_send(self._post)
        elif msg_type == "ui_language":
            _tab.save_ui_language(data.get("value"))
        elif isinstance(msg_type, str) and msg_type.startswith("refresh_"):
            _refresh_message(msg_type, data, self._post)

    def _push_data(self, fast=False):
        """Read the spool list and post it. fast: show the last list first (the page just opened, or a card action
        patched it), then replace it with the read."""
        if self._panel is None or not self._panel.is_open():
            return
        _live_updates.ws_sync(self._panel.post)
        url = self._spoolman_url()
        if _sources.source() == "spoolman" and not url:
            self._panel.post({
                "type": "spools",
                "ok": False,
                "error": _i18n.tr("No Spoolman URL configured yet - click Settings to set one."),
                "error_code": "no_url", "source": "spoolman", **_printers.printer_state(), **_peers.peer_context(),
            })
            return
        with _refresh_lock:   # the worker ends its read under it too: no request falls between
            if self._refreshing:
                self._again = True   # the read under way began before this request (a save, Refresh): read once more after it
                return
            self._refreshing = True   # claimed under the lock: two requests at once never both start a read
        try:
            snapshot = _moonraker.refresh_snapshot()
            _live_updates._local_sync()
        except BaseException:
            _refresh_done(self)   # never leave _refreshing set: the list would stop refreshing for good
            raise
        panel = self._panel

        snapshot = snapshot if _sources.source() == "spoolman" else None

        def worker():
            try:
                cached = _peers.cached_spools() if fast else None
                if cached and panel.is_open():
                    panel.post(cached)
                result = _peers.fresh_spools(snapshot)
                while _again_taken(self):
                    result = _peers.fresh_spools(snapshot)
            except Exception as exc:  # never leave _refreshing set: the list would stop refreshing for good
                _core.log.exception("Reading the spool list failed")
                result = _sources.unread(exc)
                _refresh_done(self)
            if panel.is_open():
                panel.post({"type": "spools", "low_stock_grams": _core.parse_low(_core.get_settings().get("low_stock_grams")),
                            "weight_display": _core.weight_mode(), "show_cart": _core.cart_on(), "display": _core.display_settings(),
                            "spool_columns": _core.spool_columns(), "spool_view": _core.spool_view(), "source": _sources.source(), **_printers.printer_state(),
                            "calibration": _spoolman_sync.calibration_asks(),
                            **_peers.spools_message_extras(result), **result})

        _spawn_refresh(self, worker)

    def _on_panel_close(self):
        self._panel = None
        _live_updates.ws_sync(None)

    def _open_panel(self):
        if self._panel is not None and self._panel.is_open():
            self._push_data()
            return
        self._panel = orca.host.ui.create_window(
            html=_i18n.main_html(),
            title=_core.PLUGIN_NAME,
            width=_core.MAIN_SIZE[0],
            height=_core.MAIN_SIZE[1],
            on_message=self.on_message,
            on_close=self._on_panel_close,
        )

    def _open(self):
        if not _sources.configured():
            self._open_settings()
            return
        self._open_panel()

    def get_default_config(self):
        return _core.default_config()

    def on_load(self):
        _core.log.info(
            "%s %s loaded (Python %s, %s)",
            _core.PLUGIN_NAME,
            _core.PLUGIN_VERSION,
            platform.python_version(),
            sys.platform + "-" + platform.machine(),  # platform.platform() opens files Orca's audit blocks
        )
        _core.sync_config(self)
        _live_updates.resume_workers()
        # Booking follows a print from the start, not once the page loads (returns at once with no link to keep).
        _filament_profiles.spawn(_live_updates._local_sync)
        _peers.start_presence()
        self._open()

    def execute(self):
        self._open()
        return orca.ExecutionResult.success(_i18n.tr("Opened {plugin}", plugin=_core.PLUGIN_NAME))



class _SettingsView:
    """Stands in for a settings window when Settings is a view inside the tab.

    Same post / is_open / close calls as a host window, so the settings code is shared.
    """

    def __init__(self, page):
        self._page = page

    def post(self, data):
        self._page.post_message({**data, "view": "settings"})

    def is_open(self):
        return True

    def close(self):
        self._page.post_message({"type": "show_view", "view": "main"})


if _core._PAGES:

    class SpoolerPage(orca.pages.PagesPluginCapabilityBase):
        """The Spooler tab, with Settings as a second view inside it.

        Used instead of SpoolerWindow when orca.pages exists. Its Settings handlers are the module's _host_*
        functions, shared with SpoolerWindow (no mixin: no multiple inheritance with a pybind11 base class).
        """

        def __init__(self):
            super().__init__()
            self._settings_window = _SettingsView(self)
            self._verified_url = ""
            self._verified_bambu = False
            self._release_url = ""
            self._refreshing = False
            self._again = False
            self._testing = False
            self._queued_test = None
            self._checking_update = False
            with _plate_check._plate_lock:
                _plate_check._plate["page"] = self

        def get_name(self):
            return _core.PLUGIN_NAME

        def get_type(self):
            return orca.PluginType.Pages

        def get_icon(self):
            return _tab.icon_path()

        def get_ui(self):
            try:
                url = self._spoolman_url()
                return _i18n.tab_html(
                    source=_sources.source(),
                    initial_view="main" if _sources.configured() else "settings",
                    current_url=url,
                    low_stock_grams=_core.parse_low(_core.get_settings().get("low_stock_grams")),
                    plate_check=_core.plate_settings()[0],
                    plate_margin=_core.plate_settings()[1],
                    weight=_core.weight_mode(),
                    cart=_core.cart_on(),
                    progress=_core.progress_settings(),
                    columns=_core.spool_columns(),
                    stats=_core.stats_settings(),
                )
            except Exception as exc:  # noqa: BLE001 - raising leaves OrcaSlicer's tab an empty grey panel
                _core.log.exception("get_ui() raised")
                return _i18n.error_page(exc)

        def on_message(self, arg0):
            # The base class hints "arg0: str", but a parsed dict arrives (as with
            # create_window). A string is still accepted in case that changes.
            try:
                data = json.loads(arg0) if isinstance(arg0, str) else arg0
                if not isinstance(data, dict):
                    return
                if data.get("view") == "settings":
                    self._on_settings(data)
                    return
                msg_type = data.get("type")
                if msg_type == "page_error":
                    _core.log_page_error(data)
                elif msg_type in ("ready", "refresh"):
                    if msg_type == "refresh":
                        if data.get("manual") is True:   # the Refresh button, not the timed read
                            _live_updates.recheck_links()   # printers waiting for a login or not recognised: asked again now
                            _sources.bambu_refresh_now()   # Bambu Cloud read now, not after its 5 minutes
                    else:   # once a session, after the grants: booking files without the Spoolman password (Neon #9)
                        _filament_profiles.spawn(_stats.scrub_origins)
                    _core.sync_config(self)
                    self._push_data(fast=msg_type == "ready" or data.get("cached") is True)
                    if msg_type == "ready":
                        _plate_check.replay_plate(self)
                        _project_refresh.replay(self)
                elif msg_type == "settings":
                    self._open_settings()
                elif msg_type == "order":
                    _plate_check.open_search(data.get("query"))
                elif msg_type == "printers":
                    if not _printers.save_from_page(data):   # refused: the page redraws from the saved printers now
                        self.post_message(_printers.live_message())
                elif msg_type == "printer_trust":   # Printer replaced - trust new certificate
                    _live_updates.trust_printer(data.get("id"))
                    self.post_message(_printers.live_message())
                elif msg_type == "printer_remove":
                    _printers.remove_auto(data.get("ip"), data.get("restore") is not True)
                    self.post_message(_printers.live_message())
                elif msg_type == "live":
                    self.post_message(_printers.live_message())
                elif msg_type == "rfid_skip":
                    _rfid.rfid_skip(data.get("printer"), data.get("tag"))
                    self.post_message(_printers.live_message())
                elif msg_type == "slice_pick":
                    pick = _netprinters.take_pick(data)
                    _filament_profiles.spawn(lambda: (_netprinters.apply_pick(pick, data), self.post_message(_printers.live_message())), name="spooler-slice-pick")
                elif msg_type == "slice_map":
                    _netprinters.save_slice_map(data.get("map"))
                elif msg_type == "printer_code":
                    _live_updates.save_printer_code(data.get("id"), data.get("code"))
                elif msg_type in ("usage_mode", "usage_book", "usage_undo", "usage_resolve"):
                    _filament_profiles.spawn(lambda: self.post_message({"type": "usage", "usage": _stats.usage_action(data)}))
                elif msg_type == "stats":
                    _filament_profiles.spawn(lambda: self.post_message({"type": "stats", "stats": _stats.stats_data(data.get("period"))}))
                elif msg_type == "stats_export":
                    _filament_profiles.spawn(lambda: self.post_message({"type": "stats_export", **_stats.export_history(data.get("period"))}))
                elif msg_type == "spool_detail":
                    _start_spool_detail(data, self.post_message)
                elif msg_type == "plate_recheck":
                    _plate_check.request_recheck()
                elif msg_type == "plate_dismiss":
                    # A result already in post_message can arrive after the local dismissal.
                    if _plate_check.reset_plate()[1]:
                        _filament_profiles.spawn(lambda: _plate_check.clear_plate(only_if_empty=True))
                elif msg_type == "send":
                    _spoolman_sync.start_send(self.post_message, chosen=data)
                elif msg_type in ("calibration_save", "calibration_skip"):
                    _spoolman_sync.answer_calibration(data, self.post_message)
                elif msg_type == "sync_presets":
                    _peers.start_preset_sync(self.post_message)
                elif msg_type == "spool_action":
                    _editor.start_spool_action(data, self.post_message)
                elif msg_type == "moon_spool":
                    _moonraker.start_moon_spool(data, self.post_message)
                elif msg_type == "tick":
                    _spoolman_sync.auto_send(self.post_message)
                elif msg_type == "ui_language":
                    _tab.save_ui_language(data.get("value"))
                elif isinstance(msg_type, str) and msg_type.startswith("refresh_"):
                    _refresh_message(msg_type, data, self.post_message)
            except Exception:
                _core.log.exception("on_message() raised (%s)", _core.message_summary(arg0))

        def _spoolman_url(self):
            return _core.get_settings().get("spoolman_url", "")

        def _push_data(self, fast=False):
            """As SpoolerWindow._push_data."""
            _live_updates.ws_sync(self.post_message)
            url = self._spoolman_url()
            if _sources.source() == "spoolman" and not url:
                self.post_message({
                    "type": "spools",
                    "ok": False,
                    "error": _i18n.tr("No Spoolman URL configured yet - click Settings to set one."),
                "error_code": "no_url", "source": "spoolman", **_printers.printer_state(), **_peers.peer_context(),
                })
                return
            with _refresh_lock:   # the worker ends its read under it too: no request falls between
                if self._refreshing:
                    self._again = True   # the read under way began before this request: read once more after it
                    return
                self._refreshing = True   # claimed under the lock: two requests at once never both start a read
            try:
                snapshot = _moonraker.refresh_snapshot()
                _live_updates._local_sync()
            except BaseException:
                _refresh_done(self)
                raise

            snapshot = snapshot if _sources.source() == "spoolman" else None

            def worker():
                try:
                    cached = _peers.cached_spools() if fast else None
                    if cached:
                        self.post_message(cached)
                    result = _peers.fresh_spools(snapshot)
                    while _again_taken(self):
                        result = _peers.fresh_spools(snapshot)
                except Exception as exc:  # never leave _refreshing set: the list would stop refreshing for good
                    _core.log.exception("Reading the spool list failed")
                    result = _sources.unread(exc)
                    _refresh_done(self)
                self.post_message({"type": "spools", "low_stock_grams": _core.parse_low(_core.get_settings().get("low_stock_grams")),
                                   "weight_display": _core.weight_mode(), "show_cart": _core.cart_on(), "display": _core.display_settings(),
                                   "spool_columns": _core.spool_columns(), "spool_view": _core.spool_view(), "source": _sources.source(), **_printers.printer_state(),
                            "calibration": _spoolman_sync.calibration_asks(),
                            **_peers.spools_message_extras(result), **result})

            _spawn_refresh(self, worker)

        def _after_save(self):
            self._push_data()

        def _open_settings(self):
            saved_url = self._spoolman_url()
            self.post_message({
                "type": "show_view",
                "view": "settings",
                "source": _sources.source(),
                "url": saved_url,
                "low_stock": _core.parse_low(_core.get_settings().get("low_stock_grams")),
                "plate_check": _core.plate_settings()[0],
                "plate_margin": _core.plate_settings()[1],
                "weight_display": _core.weight_mode(),
                "show_cart": _core.cart_on(),
                "spool_columns": _core.spool_columns(),
                "spool_view": _core.spool_view(),
                "display": _core.display_settings(),
                "drying": _core.drying_settings(),
                "presets": _filament_profiles.presets_settings(), "parents": _filament_profiles.parent_bases(_filament_profiles._ui_snap.get("parents") or []),
                "progress": _core.progress_settings(),
                "stats": _core.stats_settings(),
                "cur_code": _stats.cached_currency(saved_url),
                "auto_keep_slots": _capabilities.auto_keep_on(), "refresh_s": _capabilities.refresh_secs(),
                "rfid_skipped": _rfid.rfid_skipped_count(),
                "save_calibration": _spoolman_sync.calibration_mode(), "auto_send": _spoolman_sync.auto_send_on(),
                "confirm_send": _spoolman_sync.confirm_send_on(), "project_check": _project_refresh.check_on(),
            })
            self._check_connection(saved_url, self._settings_window)

        _save_settings = _host_save_settings
        _check_connection = _host_check_connection
        _bambu_sign_in = _host_bambu_sign_in
        _on_settings = _host_on_settings

        def get_default_config(self):
            return _core.default_config()

        def on_load(self):
            _core.log.info(
                "%s %s loaded as a native tab (Python %s, %s)",
                _core.PLUGIN_NAME,
                _core.PLUGIN_VERSION,
                platform.python_version(),
                sys.platform + "-" + platform.machine(),  # platform.platform() opens files Orca's audit blocks
            )
            _core.sync_config(self)
            _live_updates.resume_workers()
            # Booking follows a print from the start, not once the page loads (returns at once with no link to keep).
            _filament_profiles.spawn(_live_updates._local_sync)
            _peers.start_presence()   # called on load even when the tab is disabled in the Plugins dialog

        def on_unload(self):
            _core.log.info("Unloading")
            _live_updates.stop_workers()
            _peers.stop_presence()
            _guide.close_guide()
            with _plate_check._plate_lock:
                if _plate_check._plate.get("page") is self:
                    _plate_check._plate["page"] = None


if _core._SLICING:

    class SpoolerFilamentCheck(orca.slicing.SlicingPipelineCapabilityBase):
        """After each slice, checks the plate's filament against the spools in Spoolman."""

        def get_name(self):
            return "Spooler Filament Check"

        def execute(self, ctx):
            clear = False
            try:
                if ctx.step not in (getattr(orca.slicing.Step, "posSlice", None), orca.slicing.Step.psGCodePostProcess):
                    return orca.ExecutionResult.success()
                request, clear = _plate_check.reset_plate()
                if ctx.step != orca.slicing.Step.psGCodePostProcess:
                    if clear:
                        _filament_profiles.spawn(lambda: _plate_check.clear_plate(only_if_empty=True))
                    return orca.ExecutionResult.success()
                enabled, margin = _core.plate_settings()
                slots = _plate_check.plate_slots(ctx, _plate_check.parse_usage(_plate_check.read_tail(ctx.gcode_path)))
                _netprinters.usage_plan(slots, *_netprinters.slice_dest(ctx))
                _netprinters.slice_fill_ctx(ctx, slots)
                if enabled and any(slot["grams"] > 0 or slot.get("missing_grams") for slot in slots):
                    # Fetching stock and posting to the UI must stay off the slicing thread.
                    plate = _plate_check.for_plate(ctx, slots)
                    threading.Thread(target=_plate_check.run_check, args=(plate, margin, request, clear),
                                     daemon=True).start()
                    clear = False  # run_check owns the clear after a successful start
            except Exception:
                _core.log.exception("Filament check failed")
            if clear:
                _filament_profiles.spawn(lambda: _plate_check.clear_plate(only_if_empty=True))
            return orca.ExecutionResult.success()


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import capabilities as _capabilities  # noqa: E402
from . import editor as _editor  # noqa: E402
from . import filament_profiles as _filament_profiles  # noqa: E402
from . import guide as _guide  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import moonraker as _moonraker  # noqa: E402
from . import netprinters as _netprinters  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import printers as _printers  # noqa: E402
from . import project_refresh as _project_refresh  # noqa: E402
from . import rfid as _rfid  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import spoolman_sync as _spoolman_sync  # noqa: E402
from . import stats as _stats  # noqa: E402
from . import tab as _tab  # noqa: E402
