"""A history write must account for both files, including a backup left on its own."""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, _ = load()
OLD = [{"id": "opaque", "future": [1, None]},
       {"id": "A", "time": 100, "rows": [{"spool": 17, "grams": 12.5, "cost": .25, "extra": True},
                                        {"spool": 19, "grams": 6, "cost": .18}]},
       {"id": "A2", "time": 110, "rows": [{"spool": 21, "grams": 2.5, "cost": .11}]}]
BACKUP = json.dumps(OLD).encode("utf-8-sig")
FUTURE = b'{"version": 2, "items": []}'


class HistoryRecovery(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = self.root / "history.json"
        self.backup = self.root / "history.json.bak"
        self.enterContext(mock.patch.object(sp, "HISTORY_FILE", self.path))
        self.enterContext(mock.patch.object(sp, "USAGE_FILE", self.root / "usage.json"))

    def note(self):
        row = {"spool": 22, "grams": 7.25, "state": "booked", "booking_detail": {"cost": .2175}}
        with sp._usage_lock:
            sp.hist_note({"id": "B", "time": 120, "rows": [row]}, {})

    def files(self):
        return {p.name: p.read_bytes() for p in self.root.glob("history.json*")}

    def test_only_backup_is_visible_without_a_repair(self):
        self.backup.write_bytes(BACKUP)
        self.assertEqual([e["id"] for e in sp.hist_load(kept=[])], ["A", "A2"])
        self.assertEqual(sp.hist_raw(), OLD)
        self.assertEqual(self.files(), {self.backup.name: BACKUP})

    def test_only_backup_survives_a_new_note_and_replay(self):
        self.backup.write_bytes(BACKUP)
        self.note()
        self.note()
        saved = json.loads(self.path.read_bytes())
        self.assertEqual(saved[:-1], OLD)
        self.assertEqual(saved[-1]["id"], "B")
        self.assertEqual(self.path.read_bytes(), self.backup.read_bytes())
        rows = [r for e in saved for r in e.get("rows", [])]
        self.assertEqual(sum(r["grams"] for r in rows), 28.25)
        self.assertAlmostEqual(sum(r["cost"] for r in rows), .7575)

    def test_empty_primary_supersedes_an_older_list(self):
        self.path.write_bytes(b"[]")
        self.backup.write_bytes(BACKUP)
        self.assertEqual(sp.hist_raw(), [])
        self.note()
        self.assertEqual([e["id"] for e in sp.hist_raw()], ["B"])
        self.assertEqual(self.path.read_bytes(), self.backup.read_bytes())

    def test_unknown_backup_blocks_publication_even_with_a_good_primary(self):
        for primary in (None, BACKUP):
            with self.subTest(primary_present=primary is not None):
                if primary is not None:
                    self.path.write_bytes(primary)
                self.backup.write_bytes(FUTURE)
                before = self.files()
                self.assertEqual(sp.hist_raw(), OLD if primary else [])
                with self.assertRaises(OSError):
                    self.note()
                self.assertEqual(self.files(), before)

    def test_origin_cleanup_also_protects_an_unknown_backup(self):
        self.path.write_bytes(b'[{"origin":"https://EXAMPLE.invalid/"}]')
        self.backup.write_bytes(FUTURE)
        before = self.files()
        with mock.patch.dict(sp._scrubbed, done=False):
            sp.scrub_origins()
            self.assertEqual(self.files(), before)
            self.assertFalse(sp._scrubbed["done"])

    def test_both_damaged_inputs_are_kept_verbatim(self):
        self.path.write_bytes(b"[{")
        self.backup.write_bytes(b"\xff")
        self.note()
        self.assertCountEqual([p.read_bytes() for p in self.root.glob("history.json*.bad")],
                              [b"[{", b"\xff"])
        self.assertEqual([e["id"] for e in sp.hist_raw()], ["B"])
        self.assertEqual(self.path.read_bytes(), self.backup.read_bytes())

    def test_identical_quarantine_still_needs_a_successful_sync(self):
        self.path.write_bytes(b"[")
        bad = self.root / "history.json.bad"
        with mock.patch.object(os, "fsync", side_effect=OSError("sync failed")):
            self.assertEqual(sp.hist_raw(), [])
            self.assertEqual(bad.read_bytes(), b"[")
            with sp._usage_lock, self.assertRaises(OSError):
                sp.hist_raw(strict=True)
            self.assertEqual(self.path.read_bytes(), b"[")
        self.assertEqual(sp.hist_raw(), [])
        self.assertEqual(self.files(), {bad.name: b"["})

    def test_unrepresentable_or_ambiguous_rows_must_not_be_rewritten(self):
        for field in (b'"mass":1e5000', b'"mass":1e-5000', b'"slot":2,"slot":3', b'"mass":NaN'):
            raw = b'[{"id":"future","extra":{' + field + b'}}]'
            for primary, mirror in ((raw, BACKUP), (BACKUP, raw)):
                with self.subTest(field=field, primary=primary == raw):
                    self.path.write_bytes(primary)
                    self.backup.write_bytes(mirror)
                    before = self.files()
                    with self.assertRaises(OSError):
                        self.note()
                    self.assertEqual(self.files(), before)

    def test_decoder_limit_is_not_corruption(self):
        digits = "1" * max(4500, sys.get_int_max_str_digits() + 1)
        large = ('{"future":' + digits + '}').encode()
        self.assertEqual(json.loads(large, parse_int=str), {"future": digits})
        for primary, backup in ((large, BACKUP), (b"[", large)):
            with self.subTest(large_primary=primary == large):
                self.path.write_bytes(primary)
                self.backup.write_bytes(backup)
                before = self.files()
                self.assertEqual(sp.hist_raw(), [])
                with self.assertRaises(OSError):
                    self.note()
                self.assertEqual(self.files(), before)
