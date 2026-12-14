"""Edge cases of the page bridge (windows.py): every message type, with missing, wrong-typed, unicode and huge
fields, handlers that raise, and the flags the worker threads must always clear."""

import threading
import types
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()


def run_now(fn, *args, name=""):
    """spawn(), run on the calling thread so the test sees the result at once."""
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


class Base(unittest.TestCase):
    def setUp(self):
        for patch in (mock.patch.object(sp, "spawn", side_effect=run_now),
                      mock.patch.object(orca.host, "ui", types.SimpleNamespace(
                          message=mock.Mock(), create_window=mock.Mock(side_effect=lambda **k: FakeWindow())),
                          create=True)):
            patch.start()
            self.addCleanup(patch.stop)


# --- Bugs ---------------------------------------------------------------------------------------------------


class TabRoutesEveryMainMessage(Base):
    """The page's Printer tab sends printer_remove, slice_pick and slice_map through postMain; in the native tab
    (SpoolerPage) they used to fall through every branch and do nothing."""

    def setUp(self):
        super().setUp()
        self.page = sp.SpoolerPage()
        self.page.posted = []

    def test_printer_remove(self):
        with mock.patch.object(sp, "remove_auto") as remove, \
                mock.patch.object(sp, "live_message", return_value={"type": "live"}):
            self.page.on_message({"type": "printer_remove", "ip": "10.0.0.5"})
            self.page.on_message({"type": "printer_remove", "ip": "10.0.0.5", "restore": True})
        self.assertEqual(remove.call_args_list, [mock.call("10.0.0.5", True), mock.call("10.0.0.5", False)])
        self.assertEqual(self.page.posted, [{"type": "live"}, {"type": "live"}])

    def test_slice_pick(self):
        msg = {"type": "slice_pick", "printer": "p", "n": 1, "slice": 3, "spool": 7}
        with mock.patch.object(sp, "take_pick", return_value={"pick": 1}) as take, \
                mock.patch.object(sp, "apply_pick") as apply, \
                mock.patch.object(sp, "live_message", return_value={"type": "live"}):
            self.page.on_message(msg)
        take.assert_called_once_with(msg)
        apply.assert_called_once_with({"pick": 1}, msg)
        self.assertEqual(self.page.posted, [{"type": "live"}])

    def test_slice_map(self):
        with mock.patch.object(sp, "save_slice_map") as save:
            self.page.on_message({"type": "slice_map", "map": {"Preset ü": "auto-1"}})
        save.assert_called_once_with({"Preset ü": "auto-1"})


class WindowBridgeNeverRaises(Base):
    """SpoolerWindow (hosts without orca.pages) let a raising handler escape into OrcaSlicer's create_window
    callback; SpoolerPage logs it instead. Both bridges must log and carry on."""

    def setUp(self):
        super().setUp()
        self.win = sp.SpoolerWindow()

    def test_main_message_handler_raises(self):
        with mock.patch.object(sp, "save_printers", side_effect=RuntimeError("boom")), \
                self.assertLogs(sp.log, "ERROR") as logs:
            self.win.on_message({"type": "printers", "printers": [{"ip": "x"}]})
        self.assertIn("boom", "\n".join(logs.output))

    def test_settings_message_handler_raises(self):
        self.win._settings_window = FakeWindow()
        self.win._verified_url = "http://saved.invalid"
        with (mock.patch.object(sp, "sync_config"),
              mock.patch.object(sp, "update_settings", side_effect=lambda changes: changes({})),
              mock.patch.object(sp, "parse_display", side_effect=RuntimeError("bad display")),
              self.assertLogs(sp.log, "ERROR") as logs):
            self.win._on_settings({"type": "save", "url": self.win._verified_url, "display": {"dried": True}})
        self.assertIn("bad display", "\n".join(logs.output))
        self.assertTrue(self.win._settings_window.is_open())

    def test_wrong_typed_url_on_test(self):
        self.win._settings_window = FakeWindow()
        with self.assertLogs(sp.log, "ERROR"):
            self.win._on_settings({"type": "test", "url": 1234})


class ConnectionTestAlwaysEnds(Base):
    """A connection test that raised left _testing set: every later Test was queued behind it and never ran,
    and the page stayed on "Testing…" until OrcaSlicer restarted."""

    def check(self, owner):
        window = FakeWindow()
        with mock.patch.object(sp, "ping", side_effect=RuntimeError("weird answer")), \
                mock.patch.object(sp, "requirements", return_value=[]):
            owner._check_connection("http://a.invalid", window)
        self.assertFalse(owner._testing)
        self.assertEqual(window.posted[-1]["type"], "test_result")
        self.assertFalse(window.posted[-1]["ok"])
        with mock.patch.object(sp, "ping", return_value={"ok": True, "version": "1"}), \
                mock.patch.object(sp, "requirements", return_value=[]):
            owner._check_connection("http://b.invalid", window)
        self.assertTrue(window.posted[-1]["ok"])
        self.assertEqual(owner._verified_url, "http://b.invalid")

    def test_window(self):
        self.check(sp.SpoolerWindow())

    def test_page(self):
        self.check(sp.SpoolerPage())


class TestPressedAsACheckEnds(Base):
    """A Test pressed while the running check finishes: the press read _testing as still set, the worker then
    cleared it and found no queued test, and only then did the press queue its test. Nothing ran it, and the
    page stayed on "Testing…". Reproduced by running the worker in between the press's read and its write."""

    def race(self, cls):
        class Racy(cls):
            race = None

            @property
            def _testing(self):
                value = self.__dict__.get("_t", False)
                race, self.race = self.race, None
                if race:
                    race()
                return value

            @_testing.setter
            def _testing(self, value):
                self.__dict__["_t"] = value

        workers = []
        owner, window = Racy(), FakeWindow()
        owner.post_message = lambda data: None
        with mock.patch.object(sp, "spawn", side_effect=lambda fn, *a, name="": workers.append(fn)), \
                mock.patch.object(sp, "ping", return_value={"ok": True, "version": "1"}), \
                mock.patch.object(sp, "requirements", return_value=[]):
            owner._check_connection("http://a.invalid", window)
            first = threading.Thread(target=workers[0])
            owner.race = lambda: (first.start(), first.join(0.5))
            owner._check_connection("http://b.invalid", window)   # the press, as the first check ends
            first.join(5)
        self.assertEqual(len(workers), 2, "the Test pressed as the check ended never ran")
        self.assertIsNone(owner._queued_test)

    def test_window(self):
        self.race(sp.SpoolerWindow)

    def test_page(self):
        self.race(sp.SpoolerPage)


class QueuedAndSignIn(Base):
    def test_page_queued_test_runs_after(self):
        page = sp.SpoolerPage()
        page.post_message = lambda data: None
        page._testing = True
        with mock.patch.object(sp, "ping", return_value={"ok": True}) as ping, \
                mock.patch.object(sp, "requirements", return_value=[]):
            page._check_connection("http://second.invalid", page._settings_window)
            page._testing = False
            page._check_connection("http://first.invalid", page._settings_window)
        self.assertEqual([c.args[0] for c in ping.call_args_list], ["http://first.invalid", "http://second.invalid"])
        self.assertIsNone(page._queued_test)

    def test_window_sign_in_keeps_verified(self):
        win = sp.SpoolerWindow()
        win._verified_bambu = True
        window = FakeWindow()
        with mock.patch.object(sp, "bambu_sign_in", return_value={"ok": False, "error": "wrong"}):
            win._bambu_sign_in({"action": "password", "password": "ü" * 10000}, window)
        self.assertTrue(win._verified_bambu)
        self.assertEqual(window.posted, [{"type": "bambu_auth_result", "ok": False, "error": "wrong"}])


if __name__ == "__main__":
    unittest.main()
