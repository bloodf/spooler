"""Round 2 of the outside review (2026-12-04): a usage lock another window holds never aborts the live loop or
a print's booking, and the Spoolman password never reaches the "open it yourself" message."""

import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()
core = sp._core

if sys.platform == "win32":
    import msvcrt

    def hold(path):
        fh = open(path, "a+b")
        fh.seek(0)
        msvcrt.locking(fh.fileno(), msvcrt.LK_NBLCK, 1)
        return fh

    def free(fh):
        fh.seek(0)
        msvcrt.locking(fh.fileno(), msvcrt.LK_UNLCK, 1)
        fh.close()
else:
    import fcntl

    def hold(path):
        fh = open(path, "a+b")
        fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        return fh

    def free(fh):
        fcntl.flock(fh.fileno(), fcntl.LOCK_UN)
        fh.close()

URL = "http://spoolman.invalid"
ITEMS = [{"n": 1, "grams": 12.5, "preset": "P", "material": "PLA", "colour": "FF0000"}]


def run(rid="r1", result="finished"):
    return {"id": rid, "plan": None, "file": ITEMS, "job": {"name": "cube", "file": ""}, "trays": [], "name": "cube",
            "printer": "X1", "result": result, "pct": 100}


class OtherWindowHoldsTheUsageLock(unittest.TestCase):
    """The other window holds .usage.json.lock (as it does across its Spoolman requests); LOCK_WAIT is short."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        for patch in (mock.patch.object(sp._netprinters, "USAGE_FILE", self.dir / "usage.json"),
                      mock.patch.object(core, "DATA_DIR", self.dir),
                      mock.patch.object(sp._stats, "HISTORY_FILE", self.dir / "history.json"),
                      mock.patch.object(core, "LOCK_WAIT", 0.1),
                      mock.patch.object(sp, "source", return_value="spoolman"),
                      mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(URL, 1)),
                      mock.patch.object(sp, "plate_spools", return_value=[]),
                      mock.patch.object(sp, "spoolman_use")):
            patch.start()
            self.addCleanup(patch.stop)

    def held(self):
        other = hold(self.dir / ".usage.json.lock")
        self.addCleanup(lambda: free(other) if not other.closed else None)
        return other

    def test_store_logs_and_carries_on(self):
        self.held()
        with self.assertLogs(core.log, "WARNING"):
            sp._store(lambda d: d["active"].__setitem__("p1", {"id": "r1"}))   # no LockBusy out of the live loop

    def test_usage_track_first_load_never_waits(self):
        """A pure read on the poll thread: only the thread lock."""
        self.held()
        state = {"job": {"gcode_state": "IDLE"}, "link": "p1", "name": "X1"}
        started = time.monotonic()
        with mock.patch.object(core, "LOCK_WAIT", 5):
            sp.usage_track("p1", state, True)
        self.assertLess(time.monotonic() - started, 1)

    def test_missed_and_finish_reads_never_wait(self):
        self.held()
        started = time.monotonic()
        with mock.patch.object(core, "LOCK_WAIT", 5), mock.patch.object(sp, "_try_fetch", return_value=None):
            sp._missed("p1", {"job": {"name": "cube", "file": ""}, "printer": "X1", "result": "finished", "pct": 100})
            sp.usage_finish({**run(), "file": None, "plan": None, "record": True}, "p1")   # noted only, no items: stops after its read
        self.assertLess(time.monotonic() - started, 1)

    def test_a_print_ending_while_the_lock_is_held_is_kept_for_later(self):
        """usage_finish couldn't save, so _end must not drop the saved run: it is finished again later, not lost."""
        sp._store(lambda d: d["active"].__setitem__("p1", run()))
        other = self.held()
        with self.assertLogs(core.log, "WARNING"), mock.patch.object(sp, "END_TRIES", 1):
            sp._end("p1", run())
        free(other)
        data = sp.usage_load()
        self.assertEqual(data["active"].get("p1", {}).get("id"), "r1", "the run was dropped though it was never booked")
        self.assertNotIn("r1", data["done"])
        sp._end("p1", run())   # the lock is free: finished now
        data = sp.usage_load()
        self.assertIn("r1", data["done"])
        self.assertNotIn("p1", data["active"])

    def test_record_logs_and_carries_on(self):
        self.held()
        with self.assertLogs(core.log, "WARNING"):
            sp.usage_finish({**run(), "record": True}, "p1")

    def test_auto_book_held_by_the_other_window_leaves_the_print_to_book(self):
        """usage_finish saved the print, then the other window took the lock before the automatic booking: the
        booking's LockBusy must not escape; the print stays pending for the user."""
        real = sp._editor.usage_book

        def book_after_the_other_window_took_it(entry_id, chosen):
            other = self.held()
            try:
                return real(entry_id, chosen)
            finally:
                free(other)
        with mock.patch.object(sp._netprinters, "usage_mode", return_value="auto"), \
                mock.patch.object(sp._editor, "usage_book", side_effect=book_after_the_other_window_took_it), \
                mock.patch.object(sp, "_link_kind", return_value="bambu"), self.assertLogs(core.log, "WARNING"):
            sp.usage_finish(run(), "p1")
        entry = sp.usage_load()["prints"][0]
        self.assertEqual((entry["id"], entry["state"]), ("r1", "pending"))
        sp.spoolman_use.assert_not_called()

    def test_kobra_prints_wait_for_the_next_tick(self):
        self.held()
        path = self.dir / "kobra_prints.json"
        path.write_text('{"schema": "x"}', encoding="utf-8")
        with mock.patch.object(sp._peers, "kobra_entry", return_value={"id": "k1", "origin": URL, "rows": []}), \
                mock.patch.object(sp._peers, "_peer", {**sp._peers._peer, "prints": None}), \
                mock.patch.object(sp._peers.json, "loads", return_value={"schema": sp._peers.KOBRA_PRINTS_SCHEMA, "version": 1,
                                                                        "prints": [{}]}), \
                mock.patch.object(sp._filament_profiles, "_orca_data_dir", return_value=self.dir), \
                mock.patch.object(sp._peers, "KOBRACONTROL", "."), mock.patch.object(sp._peers, "KOBRA_PRINTS", path.name):
            sp._peers.note_kobra_prints()   # no LockBusy out of the peer tick, and no wait on the lock (SPL-043)
        self.assertIsNone(sp._peers._peer["prints"], "marked done though nothing was noted")


class NoPasswordInOpenItYourself(unittest.TestCase):
    def test_no_browser_message_drops_the_password(self):
        shown = []
        with mock.patch.object(sp.webbrowser, "open", return_value=False), mock.patch.object(sp.sys, "platform", "linux"), \
                mock.patch.object(orca.host, "ui") as ui:
            ui.message.side_effect = lambda text, *a, **k: shown.append(text)
            self.assertFalse(sp.open_url("http://alice:s3cret@spoolman.invalid:7912/spool/show/1"))
        self.assertTrue(shown)
        self.assertNotIn("s3cret", shown[0])
        self.assertNotIn("alice", shown[0])
        self.assertIn("spoolman.invalid:7912/spool/show/1", shown[0])

    def test_the_browser_gets_the_plain_address(self):
        # Owner, 2026-12-09: the plain address; the browser asks for the login.
        with mock.patch.object(sp.webbrowser, "open", return_value=True) as browser, mock.patch.object(sp.sys, "platform", "linux"):
            sp.open_url("http://alice:s3cret@spoolman.invalid:7912/spool/show/1")
        browser.assert_called_once_with("http://spoolman.invalid:7912/spool/show/1")


if __name__ == "__main__":
    unittest.main()
