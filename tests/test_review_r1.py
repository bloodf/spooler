"""Review round 1 (Neon and Astra, 2026-12-09): each test fails on the code before the fixes."""
import json
import re
import tempfile
import threading
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

from plugin_loader import PACKAGE, load
from test_review_fixes import Settings

sp, orca = load()

URL = "http://store.invalid:7912"


class Files(unittest.TestCase):
    """usage.json and history.json in a temp folder, Spoolman as the source."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        for patcher in (mock.patch.object(sp, "USAGE_FILE", root / "usage.json"),
                        mock.patch.object(sp, "HISTORY_FILE", root / "history.json"),
                        mock.patch.object(sp, "get_settings", Settings(URL))):
            patcher.start()
            self.addCleanup(patcher.stop)
        self.addCleanup(self.tmp.cleanup)

    def save(self, *entries, **extra):
        sp.USAGE_FILE.write_text(json.dumps({"prints": list(entries), **extra}), encoding="utf-8")

    def entry(self, entry_id="p-1"):
        return next(e for e in sp.usage_load()["prints"] if e["id"] == entry_id)


def row(slot, state, spool=None, grams=10.0):
    return {"slot": slot, "state": state, "spool": spool, "grams": grams, "label": "", "error": ""}


# --- Spoolman password: never in the launched address or the log ------------------------------------------------


class PasswordTest(unittest.TestCase):
    def test_open_url_launches_without_credentials(self):
        with mock.patch.object(sp._plate_check.sys, "platform", "linux"), \
                mock.patch.object(sp._plate_check.webbrowser, "open", return_value=True) as opened:
            self.assertTrue(sp.open_url("http://user:secret@store.invalid:7912/spool/show/3"))
        opened.assert_called_once_with("http://store.invalid:7912/spool/show/3")

    def test_connected_log_has_no_password(self):
        with mock.patch.object(sp, "_spoolman_open", return_value={"version": "0.22"}), \
                mock.patch.object(sp._core.log, "info") as info:
            self.assertTrue(sp.ping("http://user:secret@store.invalid:7912")["ok"])
        self.assertNotIn("secret", " ".join(str(c) for c in info.call_args_list))

    def test_settings_saved_log_has_no_password(self):
        window = sp.SpoolerWindow()
        with mock.patch.object(sp._core, "update_settings", return_value=True), \
                mock.patch.object(sp._core, "sync_config"), mock.patch.object(sp._core.log, "info") as info:
            window._save_settings("http://user:secret@store.invalid:7912", 100)
        self.assertNotIn("secret", " ".join(str(c) for c in info.call_args_list))


# --- open_url on a worker thread: never an OrcaSlicer dialog there -------------------------------------------------


class OpenUrlWorkerTest(unittest.TestCase):
    def test_no_dialog_with_notify_false(self):
        with mock.patch.object(sp._plate_check.sys, "platform", "linux"), \
                mock.patch.object(sp._plate_check.webbrowser, "open", return_value=False), \
                mock.patch.object(orca.host.ui, "message") as dialog:
            self.assertFalse(sp.open_url("http://store.invalid/x", notify=False))
            dialog.assert_not_called()
            self.assertFalse(sp.open_url("http://store.invalid/x"))
            dialog.assert_called_once()

    def test_open_in_spoolman_is_quiet(self):
        with mock.patch.object(sp, "get_settings", Settings(URL)), \
                mock.patch.object(sp._plate_check, "open_url", return_value=False) as opened:
            out = sp._spool_write("open", 3, {})
        self.assertFalse(out["ok"])
        self.assertEqual(opened.call_args.kwargs, {"notify": False})


# --- an undone row is never booked again; a row still to book keeps the print bookable ------------------------------


class UndoneRowTest(Files):
    def test_book_skips_undone_row(self):
        self.save({"id": "p-1", "state": "pending", "origin": URL, "time": 1.0, "name": "cube",
                   "rows": [row(1, "undone", spool=3), row(2, "open")]})
        with mock.patch.object(sp, "plate_spools", return_value=[]), mock.patch.object(sp, "spoolman_use") as use:
            sp.usage_book("p-1", [{"slot": 1, "spool": 3, "grams": 10.0}, {"slot": 2, "spool": 4, "grams": 10.0}])
        use.assert_called_once_with(4, 10.0)
        entry = self.entry()
        self.assertEqual([r["state"] for r in entry["rows"]], ["undone", "booked"])
        self.assertEqual(entry["state"], "booked")   # nothing left to book: not pending forever

    def test_resolve_keeps_open_row_bookable(self):
        for outcome in ("applied", "not_applied"):
            unknown = dict(row(1, "unknown", spool=3), op="undo")
            self.save({"id": "p-1", "state": "unknown", "origin": URL, "time": 1.0, "name": "cube",
                       "rows": [unknown, row(2, "open")]})
            sp.usage_resolve("p-1", 1, outcome)
            self.assertEqual(self.entry()["state"], "pending", outcome)

    def test_states(self):
        state = lambda *states: sp._book_state({"rows": [{"state": s} for s in states]})  # noqa: E731
        self.assertEqual(state("booked", "open"), "pending")
        self.assertEqual(state("undone", "open"), "pending")
        self.assertEqual(state("booked", "unknown"), "unknown")
        self.assertEqual(state("booked", "undone"), "booked")
        self.assertEqual(state("undone", "undone"), "undone")


# --- Used and Add spool: an answer lost after Spoolman may have applied it is no plain error ---------------------


class MaybeAppliedTest(unittest.TestCase):
    def test_use_timeout_says_check_first(self):
        lost = urllib.error.URLError(TimeoutError("timed out"))
        with mock.patch.object(sp, "get_settings", Settings(URL)), mock.patch.object(sp, "stale_list", return_value=False), \
                mock.patch.object(sp, "spoolman_call", side_effect=lost):
            used = sp.spool_action({"action": "use", "id": 3, "grams": "50"})
            added = sp.spool_action({"action": "add", "id": 3, "filament": 5})
        for out in (used, added):
            self.assertFalse(out["ok"])
            self.assertIn("Check the spool in Spoolman before you try again", out["text"])

    def test_refusal_stays_plain(self):
        refused = urllib.error.URLError(ConnectionRefusedError())
        with mock.patch.object(sp, "get_settings", Settings(URL)), mock.patch.object(sp, "stale_list", return_value=False), \
                mock.patch.object(sp, "spoolman_call", side_effect=refused):
            out = sp.spool_action({"action": "use", "id": 3, "grams": "50"})
        self.assertNotIn("before you try again", out["text"])

    def test_translated(self):
        self.assertIn(sp.MAYBE_APPLIED, sp._i18n._TEXT_ROWS)


# --- bookings still owed are kept however many prints end after them ---------------------------------------------


class OwedKeptTest(Files):
    def test_sixth_print_keeps_pending(self):
        owed = {"id": "old", "state": "pending", "rows": [row(1, "open")]}
        done = [{"id": f"d{i}", "state": "booked", "rows": [row(1, "booked")]} for i in range(5)]
        kept = sp.keep_prints(done + [owed, {"id": "gone", "state": "booked", "rows": []}])
        self.assertEqual([e["id"] for e in kept], ["d0", "d1", "d2", "d3", "d4", "old"])


# --- usage.json there but unreadable: a writer stops, never saves an empty ledger over it -------------------------


class UnreadableLedgerTest(Files):
    def test_strict_raises_and_book_keeps_file(self):
        self.save({"id": "p-1", "state": "pending", "origin": URL, "time": 1.0, "name": "cube", "rows": [row(1, "open")]})
        before = sp.USAGE_FILE.read_text(encoding="utf-8")
        unreadable = mock.patch.object(sp._filament_profiles, "read_json_kept", side_effect=PermissionError("locked"))
        with unreadable:
            self.assertEqual(sp.usage_load()["prints"], [])   # a reader: empty
            with self.assertRaises(OSError):
                sp.usage_load(strict=True)
            out = sp.usage_action({"type": "usage_resolve", "run": "p-1", "slot": 1, "outcome": "applied"})
        self.assertEqual(out["tone"], "error")
        self.assertEqual(sp.USAGE_FILE.read_text(encoding="utf-8"), before)

    def test_finish_not_saved_keeps_active_run(self):
        run = {"id": "r-1", "name": "cube", "printer": "X1", "printer_id": "p1", "result": "finished", "pct": 100,
               "job": {"name": "cube", "file": "cube.gcode"}, "file": [{"n": 1, "grams": 5.0, "preset": "", "material": "PLA", "colour": ""}]}
        self.save(active={"p1": run})
        with mock.patch.object(sp, "plate_spools", return_value=[]), \
                mock.patch.object(sp, "usage_save", side_effect=OSError("disk full")):
            self.assertIs(sp.usage_finish(run, ""), False)
        with mock.patch.object(sp, "usage_finish", return_value=False):
            sp._end("p1", run)
        self.assertEqual(sp.usage_load()["active"]["p1"]["id"], "r-1")


# --- one print, two windows; a quick reprint; a finished run never comes back --------------------------------------


class TwinTest(unittest.TestCase):
    JOB = {"name": "cube", "file": "cube.gcode", "task_id": "upload-1"}

    def test_reprint_after_the_first_ended_is_not_a_twin(self):
        first = {"id": "a", "printer_id": "p1", "start": 1000.0, "time": 1030.0, "job": self.JOB}
        self.assertFalse(sp._twin_in([first], {"id": "b", "start": 1060.0, "job": self.JOB}, "p1"))
        same = dict(first, time=4600.0)   # ended after this run started: the same print, seen by another window
        self.assertTrue(sp._twin_in([same], {"id": "b", "start": 1004.0, "job": self.JOB}, "p1"))


class MissedTest(Files):
    def test_finished_by_another_window_is_not_missed(self):
        ident = {"name": "cube", "file": "cube.gcode"}
        self.save(last={"p1": ident})
        with mock.patch.object(sp, "_try_fetch") as fetch, mock.patch.object(sp, "usage_finish") as finish:
            sp._missed("p1", {"job": ident, "printer": "X1", "result": "finished", "pct": 100, "record": False})
        fetch.assert_not_called()
        finish.assert_not_called()


class JobFetchTest(Files):
    def test_ended_run_is_not_saved_back(self):
        run = {"id": "r-1", "job": {"name": "cube", "file": "cube.gcode"}}
        self.save(active={})   # _end dropped it while the file was read
        with sp._live_lock:
            sp._live["printers"]["p1"] = {"run": dict(run)}
        self.addCleanup(lambda: sp._live["printers"].pop("p1", None))
        with mock.patch.object(sp, "_try_fetch", return_value=[{"n": 1, "grams": 3.0}]):
            sp._job_fetch("p1", "r-1")
        self.assertEqual(sp.usage_load()["active"], {})


# --- Settings: a queued Test still asks OrcaSlicer for the address on the UI thread -----------------------------------


class QueuedTestOriginTest(unittest.TestCase):
    def test_asked_before_queueing(self):
        window = sp.SpoolerWindow()
        window._testing = True   # the automatic test still runs
        asked = []
        with mock.patch.object(sp._core, "ask_origin", side_effect=lambda url: asked.append((url, threading.current_thread()))):
            window._check_connection("http://new.invalid:7912", mock.Mock(), "spoolman")
        self.assertEqual(asked, [("http://new.invalid:7912", threading.current_thread())])
        self.assertEqual(window._queued_test[0], "http://new.invalid:7912")


# --- calibration saved in another window: the page's Saving… ends ---------------------------------------------------


class CalibrationGoneTest(unittest.TestCase):
    def test_sent_posted(self):
        posted = []
        with mock.patch.object(sp._spoolman_sync, "_asks", return_value={}):
            sp.answer_calibration({"type": "calibration_save", "name": "PLA copy"}, posted.append)
        self.assertEqual(posted[0], {"type": "sent", "ok": True, "text": ""})


# --- spool list refresh: claimed under the lock ----------------------------------------------------------------------


class RefreshClaimTest(unittest.TestCase):
    def test_claimed_under_lock_and_released_on_failure(self):
        window = sp.SpoolerWindow()
        window._panel = mock.Mock()
        window._panel.is_open.return_value = True
        with mock.patch.object(sp, "get_settings", Settings(URL)), mock.patch.object(sp._live_updates, "ws_sync"), \
                mock.patch.object(sp._moonraker, "refresh_snapshot", side_effect=RuntimeError("boom")):
            with self.assertRaises(RuntimeError):
                window._push_data()
        self.assertFalse(window._refreshing)
        seen = []
        with mock.patch.object(sp, "get_settings", Settings(URL)), mock.patch.object(sp._live_updates, "ws_sync"), \
                mock.patch.object(sp._moonraker, "refresh_snapshot", side_effect=lambda: seen.append(window._refreshing)), \
                mock.patch.object(sp._live_updates, "_local_sync"), mock.patch.object(sp._filament_profiles, "spawn"):
            window._push_data()
        self.assertEqual(seen, [True])   # already claimed while the snapshot is read
        self.assertTrue(window._refreshing)


# --- unload closes the setup guide on hosts without orca.pages ---------------------------------------------------------


class UnloadGuideTest(unittest.TestCase):
    def test_guide_closed(self):
        window = sp.SpoolerWindow()
        with mock.patch.object(sp._live_updates, "stop_workers"), mock.patch.object(sp._peers, "stop_presence"), \
                mock.patch.object(sp._guide, "close_guide") as close:
            window.on_unload()
        close.assert_called_once()


# --- every calibrated setting has a name in the page's catalogues ------------------------------------------------------


class CalibrationNamesTest(unittest.TestCase):
    def test_every_key_named(self):
        text = (PACKAGE.parent.parent / "ui" / "src" / "core" / "messages.ts").read_text(encoding="utf-8")
        bed = re.compile(r"^(cool|eng|hot|supertack|textured_cool|textured)_plate_temp(_initial_layer)?$")
        missing = sorted(k for k in sp._filament_profiles.ORCA_SETTINGS_KEYS if not bed.match(k) and f"'cal.key.{k}'" not in text)
        self.assertEqual(missing, [])
        self.assertIn("'cal.key.adaptive_pressure_advance_overhangs': 'Adaptive pressure advance for overhangs'", text)


if __name__ == "__main__":
    unittest.main()
