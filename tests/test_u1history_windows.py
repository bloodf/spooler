"""A recovering reader or a monitor in another window cannot erase confirmed U1 history."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import SERVER, receipt, run

first, _ = load()
second, _ = load()
SPOOLS = [{"id": sid, "price": 20, "initial_weight": 1000, "filament": {"name": "PLA"}} for sid in (7, 9)]
INITIAL = {"head": 0, "spool": 7, "grams": 15}
LATE = {"head": 1, "spool": 9, "grams": 20}


class ReceiptWindows(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = root / "u1control" / "prints.json"
        self.path.parent.mkdir()
        self.history = root / "history.json"
        settings = {"book_usage": "ask", "spoolman_url": SERVER}
        for sp in (first, second):
            for name, value in (("HISTORY_FILE", self.history), ("USAGE_FILE", root / "usage.json"),
                                ("_orca_data_dir", lambda: root), ("get_settings", lambda: settings)):
                self.enterContext(mock.patch.object(sp, name, value))
            self.enterContext(mock.patch.dict(sp._peer, u1_prints=None))
            sp.current_origin()
            self.enterContext(mock.patch.dict(sp._spool_cache, url=SERVER, spools=SPOOLS))
            for name in ("plate_spools", "_spoolman_open", "load_spools", "usage_book",
                         "spoolman_call", "spoolman_use", "spoolman_unuse", "_try_fetch"):
                guard = self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
                self.addCleanup(guard.assert_not_called)

    def publish(self, records):
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": records}))
        tmp.replace(self.path)

    def rotate(self):
        self.publish([receipt(slots=[INITIAL])])
        first.note_u1_prints()
        others = [receipt(n, n * 100, slots=[INITIAL]) for n in range(2, 202)]
        self.publish(others)
        second.note_u1_prints()
        self.assertEqual(len(first.hist_raw()), 201)
        self.publish(others[1:] + [receipt(slots=[LATE])])

    def check_heads(self):
        entries = first.hist_raw()
        self.assertEqual(len(entries), 201)
        [target] = [e for e in entries if e["receipt"] == receipt()["id"]]
        self.assertEqual([(r["head"], r["grams"], r["cost"]) for r in target["rows"]],
                         [(0, 15, .3), (1, 20, .4)])
        self.assertEqual(json.loads(self.history.with_name("history.json.bak").read_bytes()), entries)

    def test_lock_loser_keeps_a_head_evicted_between_read_and_retry(self):
        self.rotate()
        # The late head is the oldest record. One more print evicts it.
        others = [receipt(n, n * 100, slots=[INITIAL]) for n in range(202, 402)]
        self.publish([receipt(slots=[LATE]), *others[:-1]])
        acquire = first._usage_lock.acquire
        newest = dict(LATE, head=2)

        def another_window_wins(blocking):
            self.assertFalse(blocking)
            self.publish(others)
            second.note_u1_prints()
            self.publish(others[1:] + [receipt(slots=[newest])])
            with second._usage_lock:
                second.note_u1_prints()
                self.assertFalse(acquire(blocking=False))
                return False

        with mock.patch.object(first._usage_lock, "acquire", another_window_wins):
            first.note_u1_prints()
        first.note_u1_prints()
        saved = self.history.read_bytes()
        second.note_u1_prints()
        self.assertEqual(self.history.read_bytes(), saved)
        [target] = [e for e in first.hist_raw() if e["receipt"] == receipt()["id"]]
        self.assertCountEqual([(r["head"], r["grams"], r["cost"]) for r in target["rows"]],
                              [(0, 15, .3), (1, 20, .4), (2, 20, .4)])
        self.assertFalse(first.USAGE_FILE.exists())

    def test_reader_with_old_backup_cannot_restore_over_a_late_head(self):
        self.rotate()
        self.history.write_bytes(b"[")
        read = Path.read_text
        interleaved = False

        def read_then_import(path, *args, **kwargs):
            nonlocal interleaved
            data = read(path, *args, **kwargs)
            if path.name == "history.json.bak" and not interleaved:
                interleaved = True
                second.note_u1_prints()
            return data

        with mock.patch.object(Path, "read_text", read_then_import):
            self.assertEqual(len(first.hist_load()), 201)
        self.assertTrue(interleaved)
        self.check_heads()

    def test_restart_during_repair_preserves_the_evicted_head_and_unrelated_history(self):
        self.rotate()
        self.history.write_bytes(b"[")
        with mock.patch.object(first._filament_profiles, "_replace", side_effect=SystemExit), self.assertRaises(SystemExit):
            first.note_u1_prints()
        second.note_u1_prints()
        self.check_heads()

    def test_reader_defers_quarantine_while_the_other_window_is_writing(self):
        self.history.write_bytes(b"[")
        with second._usage_lock:
            self.assertEqual(first.hist_load(), [])
            self.assertTrue(self.history.exists())
        self.assertEqual(first.hist_load(), [])
        self.assertFalse(self.history.exists())
        self.assertEqual(self.history.with_name("history.json.bad").read_bytes(), b"[")

    def test_unknown_history_shape_cannot_be_replaced_with_new_receipts(self):
        self.publish([receipt(slots=[INITIAL])])
        backup = self.history.with_name("history.json.bak")
        for data, copy in ((b'{"next":1}', b"[]"), (b"[", b'{"next":2}')):
            with self.subTest(data=data):
                self.history.write_bytes(data)
                backup.write_bytes(copy)
                self.assertEqual(first.hist_load(), [])
                first.note_u1_prints()
                self.assertEqual(self.history.read_bytes(), data)
                self.assertEqual(backup.read_bytes(), copy)
                with first._usage_lock, self.assertRaises(OSError):
                    first.hist_raw(strict=True)

    def test_quarantine_failure_preserves_history_until_a_successful_retry(self):
        self.publish([receipt(slots=[INITIAL])])
        self.history.write_bytes(b"[")
        quarantine = self.history.with_name("history.json.bad")
        quarantine.mkdir()
        first.note_u1_prints()
        self.assertEqual(self.history.read_bytes(), b"[")
        quarantine.rmdir()
        first.note_u1_prints()
        self.assertEqual(quarantine.read_bytes(), b"[")
        self.assertEqual(len(first.hist_load()), 1)

    def test_repeated_quarantine_preserves_distinct_damage_in_same_second(self):
        with mock.patch("time.time", return_value=112):
            for text in (b"[", b"{", b'["x"'):
                self.history.write_bytes(text)
                self.assertEqual(first.hist_load(), [])
        copies = sorted(p.read_bytes() for p in self.history.parent.glob("history.json*.bad"))
        self.assertEqual(copies, sorted([b"[", b"{", b'["x"']))

    def test_backup_restore_never_overwrites_a_previous_quarantine(self):
        self.history.write_bytes(b"[")
        backup = self.history.with_name("history.json.bak")
        backup.write_bytes(b'[{"id": 7}]')
        occupied = [self.history.with_name(name) for name in ("history.json.bad", "history.json.101.bad")]
        for path in occupied:
            path.write_bytes(b"{")
        with mock.patch("time.time_ns", return_value=101), first._usage_lock, self.assertRaises(OSError):
            first.hist_raw(strict=True)
        self.assertEqual(self.history.read_bytes(), b"[")
        self.assertEqual(backup.read_bytes(), b'[{"id": 7}]')
        self.assertEqual([p.read_bytes() for p in occupied], [b"{", b"{"])
        with first._usage_lock:
            self.assertEqual(first.hist_raw(strict=True), [{"id": 7}])
        self.assertEqual(json.loads(self.history.read_bytes()), [{"id": 7}])

    def observe(self):
        live = run()
        entry = {**live, "u1_key": receipt()["job_key"], "time": 162,
                 "job": {**live["job"], "observed_end": 162}, "rows": [{"spool": 7, "grams": 9}]}
        return second._rfid._record(live, entry, {})

    def check_collision(self, collision):
        self.rotate()
        saved = first.hist_raw()
        original = [*saved, {"id": "u1-" + receipt()["id"], **collision}]
        self.history.write_text(json.dumps(original))
        retry = self.observe()
        first.note_u1_prints()
        self.assertEqual(first.hist_raw(), original)
        self.assertIs(retry, False)
        self.assertEqual(second.usage_load()["done"], [])
        self.history.write_text(json.dumps(saved))
        self.assertIsNot(self.observe(), False)
        first.note_u1_prints()
        self.check_heads()

    def test_monitor_cannot_replace_an_opaque_owner_of_the_receipt_id(self):
        self.check_collision({"future": True})

    def test_monitor_cannot_replace_another_servers_owner_of_the_receipt_id(self):
        self.check_collision({"origin": "https://other.invalid", "rows": [{"spool": 7, "grams": 4}]})

    def test_monitor_before_receipt_respects_an_opaque_history_id(self):
        other = {"id": run()["id"], "future": "preserve"}
        self.history.write_text(json.dumps([other]))
        retry = self.observe()
        self.assertEqual(first.hist_raw(), [other])
        self.assertIs(retry, False)
        self.assertEqual(second.usage_load()["done"], [])
