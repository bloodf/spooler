"""Edge cases of both page bridges (windows.py): SpoolerWindow, SpoolerPage, _SettingsView and the filament check.
Every message type, malformed fields, closed windows and the refresh / test / update flags."""

import json
import types
import unittest
from contextlib import ExitStack
from unittest import mock

from plugin_loader import load

sp, orca = load()


def run_now(fn, *args, name=""):
    fn(*args)


class FakeWindow:
    def __init__(self, open_=True):
        self.open, self.posted, self.closed = open_, [], 0

    def is_open(self):
        return self.open

    def post(self, data):
        self.posted.append(data)

    def close(self):
        self.closed += 1
        self.open = False


COLLABORATORS = ("save_printers", "remove_auto", "rfid_skip", "take_pick", "apply_pick", "save_slice_map",
                 "save_printer_code", "start_send", "answer_calibration", "start_preset_sync", "start_spool_action",
                 "start_moon_spool", "auto_send", "save_ui_language", "open_search", "open_url", "rfid_unskip",
                 "open_guide", "set_ofd_consent", "recheck", "log_page_error", "sync_config",
                 "save_display", "save_drying", "save_presets", "save_auto_keep", "save_refresh", "save_spool_view",
                 "save_calibration_mode")


class Base(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.m = {n: stack.enter_context(mock.patch.object(sp, n)) for n in COLLABORATORS}
        self.m["live_message"] = stack.enter_context(mock.patch.object(sp, "live_message", return_value={"type": "live"}))
        self.m["usage_action"] = stack.enter_context(mock.patch.object(sp, "usage_action", return_value={"u": 1}))
        self.m["stats_data"] = stack.enter_context(mock.patch.object(sp, "stats_data", return_value={"s": 1}))
        self.m["export_history"] = stack.enter_context(mock.patch.object(sp, "export_history", return_value={"ok": True}))
        self.m["spool_detail"] = stack.enter_context(mock.patch.object(sp, "spool_detail", return_value={"d": 1}))
        self.m["sendable"] = stack.enter_context(mock.patch.object(sp, "sendable", return_value="S"))
        self.m["ofd_status"] = stack.enter_context(mock.patch.object(sp, "ofd_status", return_value={"on": False}))
        self.m["rfid_skipped_count"] = stack.enter_context(mock.patch.object(sp, "rfid_skipped_count", return_value=2))
        self.m["requirements"] = stack.enter_context(mock.patch.object(sp, "requirements", return_value=[]))
        self.m["ping"] = stack.enter_context(mock.patch.object(sp, "ping", return_value={"ok": True, "version": "2"}))
        self.m["bambu_ping"] = stack.enter_context(mock.patch.object(sp, "bambu_ping", return_value={"ok": True, "account": "a"}))
        self.m["bambu_sign_in"] = stack.enter_context(mock.patch.object(sp, "bambu_sign_in", return_value={"ok": True, "step": "out"}))
        self.m["get_release"] = stack.enter_context(mock.patch.object(
            sp, "get_release", return_value={"ok": True, "url": "https://example.invalid/r", "version": "99.0"}))
        self.m["spoolman_currency"] = stack.enter_context(mock.patch.object(sp, "spoolman_currency", return_value="EUR"))
        self.m["spawn"] = stack.enter_context(mock.patch.object(sp, "spawn", side_effect=run_now))
        self.windows = []
        self.ui = types.SimpleNamespace(message=mock.Mock(), create_window=mock.Mock(side_effect=self._new_window))
        stack.enter_context(mock.patch.object(orca.host, "ui", self.ui))

    def _new_window(self, **kwargs):
        w = FakeWindow()
        w.kwargs = kwargs
        self.windows.append(w)
        return w


# --- SpoolerWindow: main messages ----------------------------------------------------------------------------


class DetailReads(Base):
    def test_both_bridges_bind_each_detail_to_its_request_and_origin(self):
        window = sp.SpoolerWindow()
        window._panel = FakeWindow()
        page = sp.SpoolerPage()
        out = []
        page.post_message = out.append
        jobs = []
        self.m["spawn"].side_effect = lambda fn, **kwargs: jobs.append(fn)
        current = ("https://a.invalid", 3)
        changed = ("https://b.invalid", 4)
        with mock.patch.object(sp._spoolman_sync, "current_origin") as source:
            for host, posted in ((window, window._panel.posted), (page, out)):
                with self.subTest(host=type(host).__name__):
                    source.return_value = current
                    request = {"type": "spool_detail", "id": 1, "origin": 3, "ref": 42}
                    host.on_message(request)
                    jobs.pop()()
                    self.assertEqual(posted, [{"type": "spool_detail", "detail": {"d": 1}, "origin": 3, "ref": 42}])
                    posted.clear()
                    self.m["spool_detail"].reset_mock()
                    host.on_message(request)
                    source.return_value = changed
                    jobs.pop()()
                    self.m["spool_detail"].assert_not_called()
                    host.on_message(request)
                    self.assertEqual(jobs, [])
                    source.return_value = current
                    host.on_message(request)
                    with mock.patch.object(sp._stats, "spool_detail", side_effect=lambda *_: setattr(source, "return_value", changed)):
                        jobs.pop()()
                    self.assertEqual(posted, [])


class WindowMain(Base):
    def setUp(self):
        super().setUp()
        self.win = sp.SpoolerWindow()
        self.panel = self.win._panel = FakeWindow()

    def test_not_a_dict_is_ignored(self):
        for data in (None, "ready", 5, [], {"type": None}, {"type": "no_such_type"}, {"type": ["ready"]}):
            self.win.on_message(data)
        self.assertEqual(self.panel.posted, [])

    def test_page_error(self):
        self.win.on_message({"type": "page_error", "errors": ["x" * 100000]})
        self.m["log_page_error"].assert_called_once()

    def test_settings_opens_with_page(self):
        with mock.patch.object(self.win, "_open_settings") as opened:
            self.win.on_message({"type": "settings", "page": "presets"})
            self.win.on_message({"type": "settings"})
        self.assertEqual(opened.call_args_list, [mock.call("presets"), mock.call(None)])

    def test_routes(self):
        self.win.on_message({"type": "order", "query": "PLA ü 中文"})
        self.m["open_search"].assert_called_once_with("PLA ü 中文")
        self.win.on_message({"type": "printers", "printers": None})
        self.m["save_printers"].assert_called_once_with(None, ask=True, stale=False, origin=mock.ANY)
        self.win.on_message({"type": "printer_remove"})
        self.m["remove_auto"].assert_called_once_with(None, True)
        self.win.on_message({"type": "live"})
        self.win.on_message({"type": "rfid_skip", "printer": "p", "tag": "t"})
        self.m["rfid_skip"].assert_called_once_with("p", "t")
        self.win.on_message({"type": "slice_pick", "spool": "7"})
        self.m["apply_pick"].assert_called_once()
        self.win.on_message({"type": "slice_map", "map": "not a dict"})
        self.m["save_slice_map"].assert_called_once_with("not a dict")
        self.win.on_message({"type": "printer_code", "id": 1, "code": None})
        self.m["save_printer_code"].assert_called_once_with(1, None)
        for kind in ("usage_mode", "usage_book", "usage_undo", "usage_resolve"):
            self.win.on_message({"type": kind})
        self.win.on_message({"type": "stats", "period": "∞"})
        self.win.on_message({"type": "stats_export"})
        self.win.on_message({"type": "spool_detail", "id": "abc"})
        self.m["spool_detail"].assert_called_once_with("abc", "S")
        self.win.on_message({"type": "send"})
        self.win.on_message({"type": "calibration_save"})
        self.win.on_message({"type": "calibration_skip"})
        self.assertEqual(self.m["answer_calibration"].call_count, 2)
        self.win.on_message({"type": "sync_presets"})
        self.win.on_message({"type": "spool_action"})
        self.win.on_message({"type": "moon_spool"})
        self.win.on_message({"type": "tick"})
        self.m["auto_send"].assert_called_once()
        self.win.on_message({"type": "ui_language", "value": 42})
        self.m["save_ui_language"].assert_called_once_with(42)
        kinds = [p["type"] for p in self.panel.posted]
        self.assertEqual(kinds.count("live"), 4)
        self.assertEqual(kinds.count("usage"), 4)
        self.assertIn("stats", kinds)
        self.assertIn("stats_export", kinds)
        self.assertIn("spool_detail", kinds)

    def test_ready_and_refresh_push(self):
        with mock.patch.object(self.win, "_push_data") as push:
            self.win.on_message({"type": "ready"})
            self.win.on_message({"type": "refresh"})
            self.win.on_message({"type": "refresh", "cached": True})
            self.win.on_message({"type": "refresh", "cached": "yes"})
        self.assertEqual([c.kwargs["fast"] for c in push.call_args_list], [True, False, True, False])

    def test_refresh_asks_waiting_printers_again(self):
        # #175: a printer that needed a login, or wasn't recognised, is asked again on Refresh, not only later.
        with mock.patch.object(self.win, "_push_data"), mock.patch.object(sp._live_updates, "recheck_links") as recheck, \
                mock.patch.object(sp._filament_profiles, "spawn") as spawn:
            self.win.on_message({"type": "ready"})
            self.assertEqual(recheck.call_count, 0)
            spawn.assert_called_once_with(sp._stats.scrub_origins)   # the booking files are cleaned once ready
            self.win.on_message({"type": "refresh"})   # the timed read: no new connection attempts
            self.assertEqual(recheck.call_count, 0)
            self.win.on_message({"type": "refresh", "manual": True})
        self.assertEqual(recheck.call_count, 1)

    def test_post_to_closed_or_raising_window(self):
        self.win._panel = None
        self.win._post({"type": "x"})
        self.win._panel = FakeWindow(open_=False)
        self.win._post({"type": "x"})
        self.assertEqual(self.win._panel.posted, [])
        raising = mock.Mock(is_open=lambda: True, post=mock.Mock(side_effect=RuntimeError("gone")))
        self.win._panel = raising
        self.win._post({"type": "x"})   # logged at debug, never raised


# --- SpoolerWindow: settings messages ------------------------------------------------------------------------


class WindowSettings(Base):
    def setUp(self):
        super().setUp()
        self.win = sp.SpoolerWindow()
        self.sw = self.win._settings_window = FakeWindow()

    def test_not_a_dict(self):
        for data in (None, "x", 0, ["test"]):
            self.win._on_settings(data)
        self.assertEqual(self.sw.posted, [])

    def test_page_error(self):
        self.win._on_settings({"type": "page_error", "errors": "text"})
        self.m["log_page_error"].assert_called_once()

    def test_no_settings_window_is_quiet(self):
        self.win._settings_window = None
        for kind in ("ready", "requirements", "test", "rfid_unskip", "bambu_auth", "check_update", "cancel"):
            self.win._on_settings({"type": kind})
        self.m["ping"].assert_not_called()
        self.m["bambu_sign_in"].assert_not_called()
        self.m["get_release"].assert_not_called()

    def test_ready_tests_saved_url(self):
        with mock.patch.object(sp, "get_settings", return_value={"spoolman_url": "http://s.invalid"}):
            self.win._on_settings({"type": "ready"})
        self.m["ping"].assert_called_once_with("http://s.invalid")
        self.assertEqual(self.sw.posted[-1]["type"], "test_result")

    def test_test_strips_and_handles_none_url(self):
        self.win._on_settings({"type": "test", "url": "  http://x.invalid/  "})
        self.m["ping"].assert_called_with("http://x.invalid/")
        self.assertEqual(self.win._verified_url, "http://x.invalid")
        self.win._on_settings({"type": "test", "url": None})
        self.m["ping"].assert_called_with("")

    def test_test_result_carries_the_spoolman_currency(self):
        """#233: Settings learns Spoolman's currency from a connection test."""
        with mock.patch.dict(sp._cur, {"url": "http://c.invalid", "good": "SEK"}):
            self.win._on_settings({"type": "test", "url": "http://c.invalid/"})
        self.m["spoolman_currency"].assert_called_with("http://c.invalid")
        self.assertEqual((self.sw.posted[-1]["type"], self.sw.posted[-1]["ok"], self.sw.posted[-1]["cur_code"]),
                         ("test_result", True, "SEK"))
        self.m["spoolman_currency"].side_effect = OSError("down")
        self.win._on_settings({"type": "test", "url": "http://d.invalid"})
        self.assertEqual((self.sw.posted[-1]["type"], self.sw.posted[-1]["ok"]), ("test_result", True))
        self.assertNotIn("cur_code", self.sw.posted[-1])
        self.m["ping"].return_value = {"ok": False, "error": "no"}
        self.win._on_settings({"type": "test", "url": "http://e.invalid"})
        self.assertNotIn("cur_code", self.sw.posted[-1])

    def test_bambu_test(self):
        self.win._on_settings({"type": "test", "source": "bambu"})
        self.assertTrue(self.win._verified_bambu)
        self.m["bambu_ping"].return_value = {"ok": False, "error": "e"}
        self.win._on_settings({"type": "test", "source": "bambu"})
        self.assertFalse(self.win._verified_bambu)

    def test_failed_test_keeps_old_verified(self):
        self.win._verified_url = "http://old.invalid"
        self.m["ping"].return_value = {"ok": False, "error": "no"}
        self.win._on_settings({"type": "test", "url": "http://new.invalid"})
        self.assertEqual(self.win._verified_url, "http://old.invalid")

    def test_result_to_closed_window_dropped(self):
        self.sw.open = False
        self.win._on_settings({"type": "test", "url": "http://x.invalid"})
        self.assertEqual(self.sw.posted, [])

    def test_queued_test_runs_after(self):
        self.win._testing = True
        self.win._on_settings({"type": "test", "url": "http://q.invalid"})
        self.m["ping"].assert_not_called()
        self.assertEqual(self.win._queued_test[0], "http://q.invalid")
        self.win._testing = False
        self.win._on_settings({"type": "test", "url": "http://first.invalid"})
        self.assertEqual([c.args[0] for c in self.m["ping"].call_args_list], ["http://first.invalid", "http://q.invalid"])
        self.assertIsNone(self.win._queued_test)
        self.assertFalse(self.win._testing)

    def test_ofd(self):
        self.win._on_settings({"type": "ofd", "revoke": True, "refresh": True})
        self.m["set_ofd_consent"].assert_called_once_with(False)
        self.m["ofd_status"].assert_called_with(True)
        self.win._on_settings({"type": "ofd", "revoke": "true"})
        self.m["set_ofd_consent"].assert_called_once()
        self.m["ofd_status"].assert_called_with(False)
        self.assertEqual(self.sw.posted[-1]["type"], "ofd_state")
        self.sw.open = False
        self.win._on_settings({"type": "ofd"})
        self.assertEqual(len(self.sw.posted), 2)
        self.win._settings_window = None
        self.win._on_settings({"type": "ofd"})

    def test_save_unverified_refused(self):
        self.win._on_settings({"type": "save", "url": "http://x.invalid", "display": None})
        self.assertEqual(self.sw.posted[-1]["type"], "test_result")
        self.assertFalse(self.sw.posted[-1]["ok"])
        self.win._settings_window = None
        self.win._on_settings({"type": "save", "url": None, "source": "bambu"})

    def test_save_verified(self):
        self.win._verified_url = "http://x.invalid"
        with mock.patch.object(self.win, "_save_settings", return_value=True) as save, \
                mock.patch.object(self.win, "_after_save") as after:
            self.win._on_settings({"type": "save", "url": " http://x.invalid/ ", "low_stock": "ü"})
        self.assertEqual(save.call_args.args[:2], ("http://x.invalid/", "ü"))
        after.assert_called_once()
        self.assertEqual(self.sw.closed, 1)

    def test_save_verified_no_window_and_failed_save(self):
        self.win._verified_bambu = True
        with mock.patch.object(self.win, "_save_settings", return_value=False), \
                mock.patch.object(self.win, "_after_save") as after:
            self.win._on_settings({"type": "save", "source": "bambu"})
        after.assert_not_called()
        self.win._settings_window = None
        with mock.patch.object(self.win, "_save_settings", return_value=True), mock.patch.object(self.win, "_after_save"):
            self.win._on_settings({"type": "save", "source": "bambu"})

    def test_misc(self):
        self.win._on_settings({"type": "open_guide"})
        self.m["open_guide"].assert_called_once()
        self.win._on_settings({"type": "rfid_unskip"})
        self.assertEqual(self.sw.posted[-1], {"type": "rfid_skipped", "count": 2})
        self.win._on_settings({"type": "bambu_auth", "action": "sign_out"})
        self.assertEqual(self.sw.posted[-1]["type"], "bambu_auth_result")
        self.win._on_settings({"type": "feedback"})
        self.win._on_settings({"type": "spoolman_help"})
        self.assertEqual(self.m["open_url"].call_count, 2)
        self.win._on_settings({"type": "ui_language", "value": "de"})
        self.m["save_ui_language"].assert_called_once_with("de")
        self.win._on_settings({"type": "cancel"})
        self.assertEqual(self.sw.closed, 1)

    def test_bambu_sign_out_clears_verified_even_if_window_closed(self):
        self.win._verified_bambu = True
        self.sw.open = False
        self.win._on_settings({"type": "bambu_auth", "action": "sign_out"})
        self.assertFalse(self.win._verified_bambu)
        self.assertEqual(self.sw.posted, [])

    def test_update_check(self):
        self.win._on_settings({"type": "check_update"})
        self.assertEqual(self.sw.posted[-1]["type"], "update_result")
        self.assertTrue(self.sw.posted[-1]["newer"])
        self.assertFalse(self.win._checking_update)
        self.win._on_settings({"type": "release"})
        self.m["open_url"].assert_called_once_with("https://example.invalid/r")

    def test_update_check_failure_and_busy(self):
        self.m["get_release"].return_value = {"ok": False, "error": "x"}
        self.sw.open = False
        self.win._on_settings({"type": "check_update"})
        self.assertEqual(self.sw.posted, [])
        self.win._checking_update = True
        self.win._on_settings({"type": "check_update"})
        self.assertEqual(self.m["get_release"].call_count, 1)

    def test_release_needs_https(self):
        for url in ("", "http://x.invalid", "javascript:alert(1)", "file:///etc/passwd"):
            self.win._release_url = url
            self.win._on_settings({"type": "release"})
        self.m["open_url"].assert_not_called()

    def test_close_and_unload(self):
        self.win._on_settings_close()
        self.assertIsNone(self.win._settings_window)
        self.win._panel = FakeWindow()
        self.win._settings_window = FakeWindow()
        with mock.patch.object(sp, "stop_workers"), mock.patch.object(sp, "stop_presence"):
            self.win.on_unload()
        self.assertEqual((self.win._panel.closed, self.win._settings_window.closed), (1, 1))
        self.win._panel.open = self.win._settings_window.open = False
        with mock.patch.object(sp, "stop_workers"), mock.patch.object(sp, "stop_presence"):
            self.win.on_unload()
        self.assertEqual((self.win._panel.closed, self.win._settings_window.closed), (1, 1))


# --- SpoolerWindow: windows, saving, the spool list ----------------------------------------------------------


class WindowLifecycle(Base):
    def setUp(self):
        super().setUp()
        self.win = sp.SpoolerWindow()

    def test_open_settings_once(self):
        with mock.patch.object(sp, "settings_html", return_value="<html>") as html:
            self.win._open_settings("presets")
            self.win._open_settings()
        self.assertEqual(len(self.windows), 1)
        self.assertEqual(html.call_args.kwargs["page"], "presets")
        self.windows[0].open = False
        with mock.patch.object(sp, "settings_html", return_value="<html>") as html:
            self.win._open_settings()
        self.assertEqual(html.call_args.kwargs["page"], "")
        self.assertEqual(len(self.windows), 2)

    def test_open_panel_and_open(self):
        with mock.patch.object(sp, "main_html", return_value="<html>"), \
                mock.patch.object(sp, "configured", return_value=False), \
                mock.patch.object(self.win, "_open_settings") as settings:
            self.win._open()
        settings.assert_called_once()
        with mock.patch.object(sp, "main_html", return_value="<html>"), \
                mock.patch.object(sp, "configured", return_value=True), \
                mock.patch.object(self.win, "_push_data") as push:
            self.win._open()
            self.assertEqual(len(self.windows), 1)
            self.win._open()   # open already: push instead
            push.assert_called_once()
        self.win._on_panel_close()
        self.assertIsNone(self.win._panel)

    def test_load_execute_defaults(self):
        with mock.patch.object(sp, "start_presence"), mock.patch.object(self.win, "_open") as opened:
            self.win.on_load()
            self.assertEqual(self.win.execute()[0], "success")
        self.assertEqual(opened.call_count, 2)
        self.assertEqual(self.win.get_name(), sp.PLUGIN_NAME)
        self.assertIsInstance(self.win.get_default_config(), dict)

    def test_save_settings(self):
        with mock.patch.object(sp, "update_settings", return_value=True):
            self.assertTrue(self.win._save_settings("http://x.invalid", "50"))
        with mock.patch.object(sp, "update_settings", return_value=False):
            self.assertFalse(self.win._save_settings("http://x.invalid", None))
        self.ui.message.assert_called_once()
        with mock.patch.object(self.win, "_open_panel") as op, mock.patch.object(self.win, "_push_data") as pd:
            self.win._after_save()
        op.assert_called_once()
        pd.assert_called_once()


class PushData(Base):
    """The spool list read: no window, no URL, one read at a time, a newer write re-reads, a raising read."""

    def make(self):
        return sp.SpoolerWindow()

    def attach(self, owner):
        owner._panel = FakeWindow()
        return owner._panel

    def setUp(self):
        super().setUp()
        stack = ExitStack()
        self.addCleanup(stack.close)
        for name, value in (("ws_sync", None), ("refresh_snapshot", {"snap": 1}), ("_local_sync", None),
                            ("cached_spools", {"type": "spools", "cached": True}),
                            ("fresh_spools", {"ok": True, "spools": []}), ("printer_state", {}),
                            ("calibration_asks", []), ("spools_message_extras", {}), ("peer_context", {})):
            stack.enter_context(mock.patch.object(sp, name, return_value=value))
        self.settings = {"spoolman_url": "http://s.invalid"}
        stack.enter_context(mock.patch.object(sp, "get_settings", side_effect=lambda: self.settings))
        self.owner = self.make()
        self.out = self.attach(self.owner)

    def test_no_url(self):
        self.settings = {}
        self.owner._push_data()
        self.assertEqual(self.out.posted[-1]["error_code"], "no_url")

    def test_fast_posts_cache_first(self):
        self.owner._push_data(fast=True)
        self.assertEqual([p.get("cached") for p in self.out.posted], [True, None])
        self.assertFalse(self.owner._refreshing)

    def test_busy_reads_again(self):
        self.owner._refreshing = True
        self.owner._push_data(fast=True)
        self.assertTrue(self.owner._again)
        self.assertEqual(self.out.posted, [])
        self.owner._refreshing = False
        self.owner._push_data()
        self.assertFalse(self.owner._again)
        self.assertEqual(sp.fresh_spools.call_count, 2)

    def test_raising_read_clears_flag(self):
        with mock.patch.object(sp, "fresh_spools", side_effect=RuntimeError("bad")):
            self.owner._push_data()
        self.assertFalse(self.owner._refreshing)
        self.assertFalse(self.out.posted[-1]["ok"])

    def test_bambu_drops_snapshot(self):
        self.settings = {"spool_source": "bambu"}
        self.owner._push_data()
        sp.fresh_spools.assert_called_with(None)


class PushDataWindowOnly(PushData):
    def test_closed_panel(self):
        self.owner._panel = None
        self.owner._push_data()
        self.owner._panel = FakeWindow(open_=False)
        self.owner._push_data()
        sp.fresh_spools.assert_not_called()

    def test_panel_closed_during_read(self):
        def close(*a):
            self.out.open = False
            return {"ok": True}
        with mock.patch.object(sp, "fresh_spools", side_effect=close):
            self.owner._push_data(fast=True)
        self.assertEqual(len(self.out.posted), 1)   # the cache only


class PushDataPage(PushData):
    def make(self):
        return sp.SpoolerPage()

    def attach(self, owner):
        out = FakeWindow()
        owner.post_message = out.post
        return out

    def test_fast_without_cache(self):
        with mock.patch.object(sp, "cached_spools", return_value=None):
            self.owner._push_data(fast=True)
        self.assertEqual(len(self.out.posted), 1)


# --- SpoolerPage --------------------------------------------------------------------------------------------


class PageMain(Base):
    def setUp(self):
        super().setUp()
        self.page = sp.SpoolerPage()
        self.out = []
        self.page.post_message = self.out.append

    def test_basics(self):
        self.assertEqual(self.page.get_name(), sp.PLUGIN_NAME)
        self.assertEqual(self.page.get_type(), "Pages")
        with mock.patch.object(sp, "icon_path", return_value="/x.png"):
            self.assertEqual(self.page.get_icon(), "/x.png")
        self.assertIsInstance(self.page.get_default_config(), dict)
        with mock.patch.object(sp, "start_presence"), mock.patch.object(sp, "stop_workers"), \
                mock.patch.object(sp, "stop_presence") as stop:
            self.page.on_load()
            self.page.on_unload()
        stop.assert_called_once()

    def test_get_ui_and_its_error_page(self):
        with mock.patch.object(sp, "tab_html", return_value="<ok>"):
            self.assertEqual(self.page.get_ui(), "<ok>")
        with mock.patch.object(sp, "tab_html", side_effect=RuntimeError("no page")), \
                mock.patch.object(sp, "error_page", return_value="<err>"):
            self.assertEqual(self.page.get_ui(), "<err>")

    def test_garbage(self):
        for data in (None, 1, [], "", "not json", "[1,2]", '"str"', "{", "\udcff", {"type": None},
                     {"type": "nope"}, json.dumps({"type": "x" * 100000}), b"{}"):
            self.page.on_message(data)
        self.assertEqual(self.out, [])

    def test_json_string_routes(self):
        self.page.on_message(json.dumps({"type": "order", "query": "ü"}))
        self.m["open_search"].assert_called_once_with("ü")

    def test_routes(self):
        p = self.page.on_message
        p({"type": "page_error", "errors": None})
        self.m["log_page_error"].assert_called_once()
        with mock.patch.object(self.page, "_open_settings") as opened:
            p({"type": "settings", "page": "x"})
        opened.assert_called_once_with()
        p({"type": "printers", "printers": "x"})
        p({"type": "live"})
        p({"type": "rfid_skip"})
        p({"type": "printer_code"})
        for kind in ("usage_mode", "usage_book", "usage_undo", "usage_resolve", "stats", "stats_export", "spool_detail"):
            p({"type": kind})
        p({"type": "plate_recheck"})
        self.m["recheck"].assert_called_once()
        sp._plate.update(payload={"p": 1}, slots=[1])
        p({"type": "plate_dismiss"})
        self.assertEqual((sp._plate["payload"], sp._plate["slots"]), (None, []))
        for kind in ("send", "calibration_save", "calibration_skip", "sync_presets", "spool_action", "moon_spool",
                     "tick", "ui_language"):
            p({"type": kind})
        for name in ("start_send", "answer_calibration", "start_preset_sync", "start_spool_action",
                     "start_moon_spool", "auto_send", "save_ui_language"):
            self.assertTrue(self.m[name].called, name)
        kinds = [m["type"] for m in self.out]
        self.assertEqual(kinds.count("live"), 2)
        self.assertEqual(kinds.count("usage"), 4)

    def test_refresh_asks_waiting_printers_again(self):
        with mock.patch.object(self.page, "_push_data"), mock.patch.object(sp._live_updates, "recheck_links") as recheck:
            self.page.on_message({"type": "ready"})
            self.page.on_message({"type": "refresh"})
            self.assertEqual(recheck.call_count, 0)
            self.page.on_message({"type": "refresh", "manual": True})
        self.assertEqual(recheck.call_count, 1)

    def test_ready_resends_plate(self):
        with mock.patch.object(self.page, "_push_data") as push, mock.patch.object(sp, "send_plate") as send:
            sp._plate["payload"] = None
            self.page.on_message({"type": "ready"})
            send.assert_not_called()
            sp._plate["payload"] = {"p": 1}
            self.page.on_message({"type": "ready"})
            send.assert_called_once_with({"p": 1}, page=self.page)
            self.page.on_message({"type": "refresh", "cached": True})
        sp._plate["payload"] = None
        self.assertEqual([c.kwargs["fast"] for c in push.call_args_list], [True, True, True])

    def test_handler_raising_is_logged(self):
        self.m["save_printers"].side_effect = RuntimeError("boom")
        with self.assertLogs(sp.log, "ERROR"):
            self.page.on_message({"type": "printers"})

    def test_open_settings_posts_view_and_tests(self):
        with mock.patch.object(self.page, "_check_connection") as check:
            self.page._open_settings()
        self.assertEqual(self.out[-1]["type"], "show_view")
        self.assertEqual(self.out[-1]["view"], "settings")
        check.assert_called_once()

    def test_save_settings(self):
        with mock.patch.object(sp, "update_settings", return_value=True):
            self.assertTrue(self.page._save_settings("u", 1))
        with mock.patch.object(sp, "update_settings", return_value=False):
            self.assertFalse(self.page._save_settings("u", 1))
        with mock.patch.object(self.page, "_push_data") as push:
            self.page._after_save()
        push.assert_called_once()


class PageSettings(Base):
    def setUp(self):
        super().setUp()
        self.page = sp.SpoolerPage()
        self.out = []
        self.page.post_message = self.out.append

    def s(self, **data):
        self.page.on_message({"view": "settings", **data})

    def test_settings_view(self):
        view = sp._SettingsView(self.page)
        self.assertTrue(view.is_open())
        view.post({"type": "x"})
        view.close()
        self.assertEqual(self.out, [{"type": "x", "view": "settings"}, {"type": "show_view", "view": "main"}])

    def test_tests(self):
        self.s(type="ready")
        self.s(type="requirements")
        self.s(type="test", url=" http://a.invalid ")
        self.s(type="test", source="bambu")
        self.assertTrue(self.page._verified_bambu)
        self.assertEqual(self.page._verified_url, "http://a.invalid")
        self.assertEqual(sum(m["type"] == "test_result" for m in self.out), 4)

    def test_test_queued_while_running(self):
        self.page._testing = True
        self.s(type="test", url="http://q.invalid")
        self.assertEqual(self.out, [])
        self.assertIsNotNone(self.page._queued_test)

    def test_failed_test(self):
        self.m["ping"].return_value = {"ok": False, "error": "x"}
        self.m["bambu_ping"].return_value = {"ok": False, "error": "x"}
        self.s(type="test", url="http://a.invalid")
        self.s(type="test", source="bambu")
        self.assertEqual(self.page._verified_url, "")
        self.assertFalse(self.page._verified_bambu)

    def test_test_wrong_typed_url_logged(self):
        with self.assertLogs(sp.log, "ERROR"):
            self.s(type="test", url=["http://a.invalid"])
        self.assertFalse(self.page._testing)

    def test_ofd(self):
        self.s(type="ofd", revoke=True)
        self.s(type="ofd")
        self.m["set_ofd_consent"].assert_called_once_with(False)
        self.assertEqual([m["type"] for m in self.out], ["ofd_state", "ofd_state"])

    def test_save(self):
        self.s(type="save", url="http://x.invalid")
        self.assertFalse(self.out[-1]["ok"])
        self.page._verified_url = "http://x.invalid"
        with mock.patch.object(self.page, "_save_settings", return_value=False):
            self.s(type="save", url="http://x.invalid")
        self.page._verified_bambu = True
        with mock.patch.object(self.page, "_save_settings", return_value=True), \
                mock.patch.object(self.page, "_after_save") as after:
            self.s(type="save", source="bambu")
        after.assert_called_once()
        self.assertEqual(self.out[-1], {"type": "show_view", "view": "main"})

    def test_misc(self):
        self.s(type="open_guide")
        self.m["open_guide"].assert_called_once()
        self.s(type="rfid_unskip")
        self.assertEqual(self.out[-1]["count"], 2)
        self.page._verified_bambu = True
        self.s(type="bambu_auth", action="sign_out")
        self.assertFalse(self.page._verified_bambu)
        self.s(type="bambu_auth", action="password")
        self.page._settings_window = None
        self.s(type="bambu_auth")
        self.page._settings_window = sp._SettingsView(self.page)
        self.s(type="feedback")
        self.s(type="spoolman_help")
        self.s(type="ui_language", value="pl")
        self.s(type="cancel")
        self.assertEqual(self.out[-1], {"type": "show_view", "view": "main"})
        self.assertEqual(self.m["bambu_sign_in"].call_count, 2)

    def test_update(self):
        self.s(type="check_update")
        self.assertTrue(self.out[-1]["newer"])
        self.s(type="release")
        self.m["open_url"].assert_called_once()
        self.page._checking_update = True
        self.s(type="check_update")
        self.m["get_release"].return_value = {"ok": False}
        self.page._checking_update = False
        self.s(type="check_update")
        self.assertEqual(self.m["get_release"].call_count, 2)
        self.page._release_url = "http://plain.invalid"
        self.s(type="release")
        self.m["open_url"].assert_called_once()


# --- The filament check after each slice ---------------------------------------------------------------------


class FilamentCheck(Base):
    def setUp(self):
        super().setUp()
        self.check = sp.SpoolerFilamentCheck()
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(mock.patch.dict(sp._plate, payload=None, slots=[]))
        self.slots = [{"grams": 5.0}]
        for name, value in (("read_tail", []), ("parse_usage", []), ("usage_plan", None), ("slice_fill_ctx", None),
                            ("slice_dest", ("h", "p"))):
            stack.enter_context(mock.patch.object(sp, name, return_value=value))
        stack.enter_context(mock.patch.object(sp, "plate_slots", side_effect=lambda *a: self.slots))
        self.thread = stack.enter_context(mock.patch.object(sp.threading, "Thread"))
        stack.enter_context(mock.patch.object(sp, "clear_plate"))

    def ctx(self, step):
        return types.SimpleNamespace(step=step, gcode_path="/nowhere.gcode")

    def test_name(self):
        self.assertIn("Filament Check", self.check.get_name())

    def test_pos_slice_clears_plate(self):
        sp._plate["payload"] = {"p": 1}
        self.assertEqual(self.check.execute(self.ctx(orca.slicing.Step.posSlice))[0], "success")
        sp.clear_plate.assert_called_once()
        sp._plate["payload"] = None
        self.check.execute(self.ctx(orca.slicing.Step.posSlice))
        sp.clear_plate.assert_called_once()

    def test_other_steps_skip(self):
        self.check.execute(self.ctx(99))
        sp.read_tail.assert_not_called()

    def test_missing_slot_without_positive_amount_still_reports_an_incomplete_check(self):
        self.slots = [{"grams": 0, "missing_grams": True}, {"grams": 0}]
        with mock.patch.object(sp, "plate_settings", return_value=(True, 10)):
            self.check.execute(self.ctx(orca.slicing.Step.psGCodePostProcess))
        self.thread.assert_called_once_with(target=sp.run_check, args=(self.slots, 10, sp._plate["request"], False),
                                            daemon=True)

    def test_post_process(self):
        with mock.patch.object(sp, "plate_settings", return_value=(True, 10)):
            self.check.execute(self.ctx(orca.slicing.Step.psGCodePostProcess))
            self.thread.assert_called_once()
            self.slots = [{"grams": 0}]
            self.check.execute(self.ctx(orca.slicing.Step.psGCodePostProcess))
            self.thread.assert_called_once()
        with mock.patch.object(sp, "plate_settings", return_value=(False, 10)):
            self.slots = [{"grams": 5.0}]
            self.check.execute(self.ctx(orca.slicing.Step.psGCodePostProcess))
        self.thread.assert_called_once()

    def test_raising_never_escapes(self):
        with mock.patch.object(sp, "plate_slots", side_effect=KeyError("grams")), self.assertLogs(sp.log, "ERROR"):
            self.assertEqual(self.check.execute(self.ctx(orca.slicing.Step.psGCodePostProcess))[0], "success")


if __name__ == "__main__":
    unittest.main()
