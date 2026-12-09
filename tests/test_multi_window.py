"""Two OrcaSlicer windows (two processes) share Spooler's data folder.

Each shared file is written through a temp name no other process uses, each read-modify-write holds a sidecar lock
another process honours, a write retries while another process has the file open (Windows), no window deletes
another's live files, and a file found damaged falls back to the last good copy (<name>.bak) instead of defaults.
The other window's lock is played by a second open of the sidecar lock file: file locks are per open file, so
it conflicts with this process's own like another process's would.
"""

import json
import os
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()
core, fp = sp._core, sp._filament_profiles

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


class Folder(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def waits_for(self, lock_path, action):
        """action() must wait while another window holds lock_path, and finish once it lets go."""
        lock_path.parent.mkdir(parents=True, exist_ok=True)
        other = hold(lock_path)
        done = threading.Event()
        worker = threading.Thread(target=lambda: (action(), done.set()), daemon=True)
        worker.start()
        try:
            self.assertFalse(done.wait(0.4), "went ahead while another window held the lock")
        finally:
            free(other)
        self.assertTrue(done.wait(5), "never finished after the other window let go")


class TempNames(Folder):
    def test_json_temp_name_is_unique_per_process(self):
        names = []
        real = os.replace
        with mock.patch.object(fp.os, "replace", side_effect=lambda a, b: (names.append(Path(a).name), real(a, b))):
            fp._write_json(self.dir / "settings.json", {"a": 1})
        self.assertIn(str(os.getpid()), names[0])
        self.assertIn(str(threading.get_ident()), names[0])

    def test_bundle_restore_temp_name_is_unique_per_process(self):
        names = []
        real = os.replace
        with mock.patch.object(fp.os, "replace", side_effect=lambda a, b: (names.append(Path(a).name), real(a, b))):
            fp.restore_bundle(self.dir / "b", {"filament/x.json": b"{}"})
        self.assertIn(str(os.getpid()), names[0])

    def test_job_scratch_file_is_unique_per_process(self):
        seen = []

        class Ftp:
            def pull(self, cmd, out, limit):
                seen.append(out.name)
                raise sp.ftplib.error_perm("550")

            def quit(self):
                pass
        with mock.patch.object(sp, "_ftp_open", return_value=Ftp()), mock.patch.object(core, "DATA_DIR", self.dir), \
                mock.patch.object(sp, "_find_job", return_value="/cache/a.3mf"):
            with self.assertRaises(sp.ftplib.error_perm):
                sp.fetch_job({}, {"name": "a"}, "p")
        self.assertIn(str(os.getpid()), Path(seen[0]).name)

    def test_anycubic_key_files_are_this_windows_own(self):
        """Two windows reading one Anycubic printer wrote the same key files, and each deleted them in its finally:
        one window's TLS setup could find its key gone."""
        captured = {}

        class Stop(Exception):
            pass

        def fake_socket(host, bundle, files):
            captured["files"] = files
            raise Stop
        bundle = {"deviceId": "d", "modelId": "m", "username": "u", "password": "p"}
        with mock.patch.object(sp, "kx_credentials", return_value=bundle), mock.patch.object(sp, "_kx_socket", fake_socket):
            with self.assertRaises(Stop):
                sp._kx_session("auto-1", {"ip": "10.0.0.2", "name": "K"}, threading.Event())
        for path in captured["files"]:
            self.assertIn(str(os.getpid()), path.name)


class WriteWhileRead(Folder):
    def test_replace_retries_while_another_window_has_the_file_open(self):
        """Windows refuses to replace a file another process has open (a sharing violation, PermissionError):
        a save at that moment was lost."""
        real, calls = os.replace, []

        def flaky(a, b):
            calls.append(a)
            if len(calls) < 3:
                raise PermissionError(13, "in use")
            return real(a, b)
        with mock.patch.object(fp.os, "replace", side_effect=flaky), mock.patch.object(fp.time, "sleep"):
            fp._write_json(self.dir / "s.json", {"a": 1})
        self.assertEqual(json.loads((self.dir / "s.json").read_text()), {"a": 1})


class SharedLocks(Folder):
    def test_settings_update_waits_for_the_other_window(self):
        path = self.dir / "settings.json"
        with mock.patch.object(core, "SETTINGS_FILE", path), mock.patch.object(core, "OLD_SETTINGS", self.dir / "old.json"), \
                mock.patch.object(core, "DATA_DIR", self.dir):
            self.waits_for(self.dir / ".settings.json.lock", lambda: core.update_settings({"a": 1}))
            self.assertEqual(core.get_settings()["a"], 1)

    def test_usage_store_waits_for_the_other_window(self):
        with mock.patch.object(sp._netprinters, "USAGE_FILE", self.dir / "usage.json"), mock.patch.object(core, "DATA_DIR", self.dir):
            self.waits_for(self.dir / ".usage.json.lock", lambda: sp._store(lambda d: d["done"].append("r1")))
            self.assertEqual(sp.usage_load()["done"], ["r1"])

    def test_printer_code_waits_for_the_other_window(self):
        with mock.patch.object(sp._live_updates, "CODES_FILE", self.dir / "printer_codes.json"), \
                mock.patch.object(core, "DATA_DIR", self.dir), \
                mock.patch.object(sp._printers, "printers_cfg", return_value=[{"id": "p1", "type": "bambu"}]):
            self.waits_for(self.dir / ".printer_codes.json.lock", lambda: sp.save_printer_code("p1", "12345678"))
            self.assertEqual(list(sp.read_codes().values()), ["12345678"])

    def test_profile_install_waits_for_the_other_window(self):
        """Two windows installing the bundle at once: one's restore could delete the other's new presets."""
        root = self.dir / "orca"
        with mock.patch.object(core, "DATA_DIR", self.dir):
            self.waits_for(self.dir / ".profiles.lock",
                           lambda: fp._install_profiles(root, {"folder": "default"}, {"a.json": {"name": "a"}}, "h"))
        self.assertTrue((root / "user" / "default" / "_local" / fp.PROFILE_BUNDLE / "filament" / "a.json").exists())

    def test_ui_thread_read_never_waits_for_the_other_window(self):
        with mock.patch.object(sp._netprinters, "USAGE_FILE", self.dir / "usage.json"), mock.patch.object(core, "DATA_DIR", self.dir):
            sp._store(lambda d: d["prints"].append({"id": "r1", "rows": []}))
            sp._usage_seen["prints"] = []
            other = hold(self.dir / ".usage.json.lock")
            try:
                with mock.patch.object(sp, "source", return_value="spoolman"):
                    self.assertEqual(sp.usage_state()["prints"], [])   # the list as last read, at once
            finally:
                free(other)
            with mock.patch.object(sp, "source", return_value="spoolman"):
                self.assertEqual([p["id"] for p in sp.usage_state()["prints"]], ["r1"])

    def test_reentrant_in_one_thread(self):
        lock = core.SharedLock(self.dir / "x.json")
        with lock, lock:
            pass

    def test_a_lock_held_too_long_fails_and_never_enters_without_it(self):
        """After LOCK_WAIT the lock used to be entered without the file lock, so both windows could read and
        replace the same file (two windows booking one print). It must fail, and let go of the thread lock."""
        lock = core.SharedLock(self.dir / "x.json")
        other = hold(self.dir / ".x.json.lock")
        entered = []
        try:
            with mock.patch.object(core, "LOCK_WAIT", 0.2):
                with self.assertRaises(core.LockBusy):
                    with lock:
                        entered.append(True)
                self.assertFalse(lock.acquire(blocking=False))
        finally:
            free(other)
        self.assertEqual(entered, [])
        got = []
        worker = threading.Thread(target=lambda: got.append(lock._rlock.acquire(timeout=1) and lock._rlock.release() is None))
        worker.start()
        worker.join(2)
        self.assertEqual(got, [True], "the thread lock was left held after the failure")
        with lock:   # free now: taken normally
            self.assertIsNotNone(lock._fh)

    def test_lock_file_that_cant_be_opened_fails_the_write(self):
        lock = core.SharedLock(self.dir / "missing" / "deeper" / "x.json")
        with mock.patch("builtins.open", side_effect=PermissionError(13, "denied")):
            with self.assertRaises(core.LockBusy):
                with lock:
                    self.fail("entered without the file lock")
            self.assertFalse(lock.acquire(blocking=False))
        self.assertEqual(lock._depth, 0)

    def test_settings_save_while_the_other_window_holds_it_reports_failure(self):
        path = self.dir / "settings.json"
        with mock.patch.object(core, "SETTINGS_FILE", path), mock.patch.object(core, "OLD_SETTINGS", self.dir / "old.json"), \
                mock.patch.object(core, "DATA_DIR", self.dir), mock.patch.object(core, "LOCK_WAIT", 0.2):
            other = hold(self.dir / ".settings.json.lock")
            try:
                self.assertFalse(core.update_settings({"a": 1}))
            finally:
                free(other)
            self.assertNotIn("a", core.get_settings())
            self.assertTrue(core.update_settings({"a": 1}))

    def test_a_booking_never_sends_while_the_other_window_books(self):
        """The other window holds the usage lock across its Spoolman requests: this one must not send too."""
        url = "http://spoolman.invalid"
        entry = {"id": "r1", "state": "pending", "origin": url, "rows": [
            {"slot": 1, "spool": 7, "grams": 10.0, "state": "open", "error": ""}]}
        with mock.patch.object(sp._netprinters, "USAGE_FILE", self.dir / "usage.json"), mock.patch.object(core, "DATA_DIR", self.dir), \
                mock.patch.object(sp._stats, "HISTORY_FILE", self.dir / "history.json"), mock.patch.object(core, "LOCK_WAIT", 0.2), \
                mock.patch.object(sp, "source", return_value="spoolman"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(url, 1)), \
                mock.patch.object(sp, "plate_spools", return_value=[]), mock.patch.object(sp, "spoolman_use") as use:
            sp._store(lambda d: d["prints"].append(entry))
            other = hold(self.dir / ".usage.json.lock")
            try:
                out = sp.usage_action({"type": "usage_book", "run": "r1", "rows": []})
            finally:
                free(other)
            use.assert_not_called()
            self.assertIn("Another OrcaSlicer window", out["notice"])
            self.assertEqual(sp.usage_load()["prints"][0]["rows"][0]["state"], "open")

    def test_reads_never_wait_for_the_other_window(self):
        """Stats and the print tracker only read; usage.json and history.json are replaced in one step, so a read
        needs no lock another window holds (the poll thread would otherwise wait, then fail)."""
        with mock.patch.object(sp._netprinters, "USAGE_FILE", self.dir / "usage.json"), mock.patch.object(core, "DATA_DIR", self.dir), \
                mock.patch.object(sp._stats, "HISTORY_FILE", self.dir / "history.json"), mock.patch.object(core, "LOCK_WAIT", 5):
            other = hold(self.dir / ".usage.json.lock")
            try:
                started = time.monotonic()
                sp.stats_data("30")
                sp.spool_detail(1)
                sp.usage_plan([{"n": 1, "grams": 2.0, "preset": "", "colour": "", "material": ""}])
                sp.take_plan("p1")
                self.assertLess(time.monotonic() - started, 2)
            finally:
                free(other)


class DamagedFileKeepsData(Folder):
    def test_damaged_settings_fall_back_to_the_last_good_copy(self):
        path = self.dir / "settings.json"
        with mock.patch.object(core, "SETTINGS_FILE", path), mock.patch.object(core, "OLD_SETTINGS", self.dir / "old.json"), \
                mock.patch.object(core, "DATA_DIR", self.dir):
            core.update_settings({"spoolman_url": "http://spoolman.lan:7912", "low_stock_grams": 123})
            path.write_text('{"spoolman_url": "http://spo', encoding="utf-8")   # a sync tool cut it short
            got = core.get_settings()
        self.assertEqual((got["spoolman_url"], got["low_stock_grams"]), ("http://spoolman.lan:7912", 123))
        self.assertTrue((self.dir / "settings.json.bad").exists())

    def test_damaged_usage_and_history_fall_back(self):
        with mock.patch.object(sp._netprinters, "USAGE_FILE", self.dir / "usage.json"), \
                mock.patch.object(sp._stats, "HISTORY_FILE", self.dir / "history.json"), mock.patch.object(core, "DATA_DIR", self.dir):
            sp._store(lambda d: d["done"].append("r1"))
            fp._write_json(self.dir / "history.json", [{"id": "a", "time": 1, "rows": []}], keep=True)
            (self.dir / "usage.json").write_text("{", encoding="utf-8")
            (self.dir / "history.json").write_text("[", encoding="utf-8")
            self.assertEqual(sp.usage_load()["done"], ["r1"])
            self.assertEqual([e["id"] for e in sp.hist_load()], ["a"])

    def test_damaged_codes_fall_back(self):
        with mock.patch.object(sp._live_updates, "CODES_FILE", self.dir / "printer_codes.json"), mock.patch.object(core, "DATA_DIR", self.dir), \
                mock.patch.object(sp._printers, "printers_cfg", return_value=[{"id": "p1", "type": "bambu"}]):
            sp.save_printer_code("p1", "12345678")
            (self.dir / "printer_codes.json").write_text("{", encoding="utf-8")
            self.assertEqual(list(sp.read_codes().values()), ["12345678"])

    def test_no_good_copy_still_starts_clean(self):
        path = self.dir / "settings.json"
        path.write_text("{", encoding="utf-8")
        (self.dir / "settings.json.bak").write_text("also bad", encoding="utf-8")
        with mock.patch.object(core, "SETTINGS_FILE", path), mock.patch.object(core, "OLD_SETTINGS", self.dir / "old.json"):
            self.assertEqual(core.get_settings()["spoolman_url"], "")


class IconWrite(Folder):
    def test_icon_is_written_in_one_step(self):
        """Another window reading the icon mid-write got half a PNG."""
        target = self.dir / "spooler-icon.png"
        with mock.patch.object(sp._tab, "TAB_ICON_FILE", target):
            real, moved = os.replace, []
            with mock.patch.object(os, "replace", side_effect=lambda a, b: (moved.append(Path(b)), real(a, b))):
                self.assertEqual(sp._tab.icon_path(), str(target))
        self.assertEqual(moved, [target])


if __name__ == "__main__":
    unittest.main()


TWO_WINDOWS = r"""
import sys
from pathlib import Path
sys.path.insert(0, sys.argv[1])
from plugin_loader import load
sp, orca = load()
core = sp._core
folder = Path(sys.argv[2])
core.SETTINGS_FILE, core.OLD_SETTINGS, core.DATA_DIR = folder / "settings.json", folder / "old.json", folder
key = sys.argv[3]
for _ in range(40):
    core.update_settings(lambda now: {key: int(now.get(key) or 0) + 1})
"""


class TwoProcesses(Folder):
    def test_two_windows_counting_in_the_settings_lose_nothing(self):
        """Two OrcaSlicer windows each saving a setting: without a shared lock one read the file, the other wrote,
        and the first then wrote back what it read, dropping the other's change."""
        import subprocess
        tests = str(Path(__file__).resolve().parent)
        procs = [subprocess.Popen([sys.executable, "-c", TWO_WINDOWS, tests, str(self.dir), key])
                 for key in ("a", "b")]
        for proc in procs:
            self.assertEqual(proc.wait(120), 0)
        saved = json.loads((self.dir / "settings.json").read_text(encoding="utf-8"))
        self.assertEqual((saved.get("a"), saved.get("b")), (40, 40))


class SharedLog(Folder):
    def test_log_keeps_writing_when_another_window_blocks_the_rollover(self):
        """Windows can't rename spooler.log while another OrcaSlicer window has it open: each rollover failed and
        took its record with it, so once the log was full neither window logged anything."""
        import logging
        log = logging.getLogger("spooler-rollover-test")
        log.propagate = False
        path = self.dir / "spooler.log"
        with mock.patch.object(core, "log", log), mock.patch.object(core, "LOG_MAX", 200):
            core.setup_log(path)
        handler = next(h for h in log.handlers)
        self.addCleanup(lambda: (log.removeHandler(handler), handler.close()))
        with mock.patch("os.rename", side_effect=PermissionError(13, "in use")), \
                mock.patch.object(handler, "handleError") as broke:
            for n in range(20):
                log.warning("line %d %s", n, "x" * 40)
        handler.flush()
        broke.assert_not_called()
        self.assertIn("line 19", path.read_text(encoding="utf-8"))
