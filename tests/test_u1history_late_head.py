"""A U1 print can outlive its first receipt in the 200-print exchange file."""
import json
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import SERVER, SPOOLS, digest, receipt

sp, _ = load()
FIRST = {"head": 0, "spool": 7, "grams": 15}
LATE = {"head": 1, "spool": 9, "grams": 20}


class LateHead(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = root / "u1control" / "prints.json"
        self.path.parent.mkdir()
        self.settings = {"book_usage": "ask", "spoolman_url": SERVER, "stats": {"cur": "eur"}}
        for name, value in (("HISTORY_FILE", root / "history.json"), ("USAGE_FILE", root / "usage.json"),
                            ("_orca_data_dir", lambda: root), ("get_settings", lambda: self.settings)):
            self.enterContext(mock.patch.object(sp, name, value))
        self.enterContext(mock.patch.dict(sp._peer, u1_prints=None))
        self.enterContext(mock.patch.dict(sp._spool_cache))
        for name in ("usage_save", "usage_book", "usage_undo", "spoolman_use", "spoolman_unuse",
                     "_spoolman_open", "load_spools"):
            blocked = self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
            self.addCleanup(blocked.assert_not_called)
        sp.current_origin()
        sp._spool_cache.update(url=SERVER, time=time.monotonic(), spools=SPOOLS)

    def publish(self, *records):
        self.path.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": records}))
        sp._peer["u1_prints"] = None  # Force a fresh read from disk, as after restart.
        with mock.patch.object(sp, "plate_spools", side_effect=AssertionError("inventory")):
            sp.note_u1_prints()
        self.assertFalse(sp.USAGE_FILE.exists())

    def test_lone_head_after_eviction_is_counted_once(self):
        sp._spool_cache["spools"] = []
        self.publish(receipt(slots=[FIRST]))
        others = [receipt(n, n * 100, slots=[dict(FIRST, grams=2)]) for n in range(2, 202)]
        sp._spool_cache["spools"] = [SPOOLS[0], dict(SPOOLS[1], price=60)]
        self.publish(*others)
        self.assertEqual(sp.stats_data("all")["grams"], 415)
        self.publish(*others[1:], receipt(slots=[LATE]))
        data = sp.stats_data("all")
        self.assertEqual((data["prints"], data["grams"], data["cost"]), (201, 435, 9.2))
        saved = sp.HISTORY_FILE.read_bytes()
        self.publish(receipt(slots=[LATE]))
        self.assertEqual(sp.HISTORY_FILE.read_bytes(), saved)
        self.assertEqual([(r["head"], r["cost"]) for r in sp.hist_raw()[0]["rows"]], [(0, None), (1, 1.2)])

    def test_equal_weights_are_distinct_only_on_distinct_heads(self):
        other = dict(FIRST, head=3)
        self.publish(receipt(slots=[FIRST]))
        sp._spool_cache["spools"] = [dict(SPOOLS[0], price=50)]
        self.publish(receipt(slots=[other]))
        self.assertEqual(len(sp.hist_raw()[0]["rows"]), 2)
        self.publish(receipt(slots=[other, FIRST]))
        self.publish(receipt(slots=[FIRST]))
        self.assertEqual([(r.get("head"), r["cost"]) for r in sp.hist_raw()[0]["rows"]], [(0, .3), (3, .75)])

    def test_moving_the_old_weight_to_another_head_cannot_hide_a_conflict(self):
        self.publish(receipt(slots=[FIRST]))
        saved = sp.hist_raw()
        for conflict in (dict(FIRST, grams=16), dict(FIRST, spool=9)):
            self.publish(receipt(slots=[conflict, dict(FIRST, head=2), LATE]))
            self.assertEqual(sp.hist_raw(), saved)

    def test_identity_must_match_even_for_a_superset(self):
        self.publish(receipt(slots=[FIRST]))
        saved = sp.hist_raw()
        for change in ({"job_key": "f" * 64}, {"finished_at": 161}, {"started_at": 99}):
            self.publish(receipt(slots=[FIRST, LATE], **change))
            self.assertEqual(sp.hist_raw(), saved)
        self.settings["spoolman_url"] = other = "https://other.example/shop"
        sp.current_origin()
        sp._spool_cache.update(url=other, time=time.monotonic(), spools=SPOOLS)
        self.publish(receipt(slots=[FIRST, LATE], server=digest(other)))
        self.assertEqual(sp.hist_raw(), saved)

    def test_ambiguous_receipt_does_not_win_by_file_order(self):
        a, b = receipt(slots=[FIRST]), receipt(slots=[LATE])
        for records in ((a, b), (b, a), (dict(a, slots=[]), b)):
            self.publish(*records, receipt(2, 300))
            self.assertEqual([e["receipt"] for e in sp.hist_raw()], [receipt(2)["id"]])

    def test_two_head_fields_do_not_make_a_second_confirmation(self):
        self.publish(receipt(slots=[FIRST]))
        saved = sp.hist_raw()
        doc = json.dumps({"schema": "u1control-prints", "version": 1, "prints": [receipt(slots=[FIRST, LATE])]})
        self.path.write_text(doc.replace('"head": 1', '"head": 0, "head": 1'))
        sp.note_u1_prints()
        self.assertEqual(sp.hist_raw(), saved)

    def test_ambiguous_history_cannot_be_overwritten_by_id(self):
        self.publish(receipt(slots=[FIRST]))
        [old] = sp.hist_raw()
        for collision in ({"id": old["id"]}, {"receipt": old["receipt"]}, dict(old, id="live")):
            saved = [old, collision]
            sp.HISTORY_FILE.write_text(json.dumps(saved))
            self.publish(receipt(slots=[FIRST, LATE]))
            self.assertEqual(sp.hist_raw(), saved)

    def test_invalid_saved_identity_cannot_fall_back_to_weight(self):
        self.publish(receipt(slots=[FIRST]))
        [old] = sp.hist_raw()
        for rows in ([dict(FIRST, head=False)], [FIRST, dict(LATE, head=0)], [FIRST, {"grams": 1}],
                     [FIRST, {"spool": 9, "grams": 20}]):
            saved = [dict(old, rows=rows)]
            sp.HISTORY_FILE.write_text(json.dumps(saved))
            self.publish(receipt(slots=[FIRST, LATE, dict(FIRST, head=2, grams=5)]))
            self.assertEqual(sp.hist_raw(), saved)

    def test_unidentified_rows_need_a_complete_unambiguous_receipt(self):
        self.publish(receipt(slots=[FIRST]))
        [old] = sp.hist_raw()
        old["rows"][0].pop("head", None)
        sp.HISTORY_FILE.write_text(json.dumps([old]))
        for slots in ([LATE], [FIRST, dict(FIRST, head=3)]):
            self.publish(receipt(slots=slots))
            self.assertEqual(sp.hist_raw(), [old])
        self.publish(receipt(slots=[LATE, FIRST]))
        self.assertEqual([(r["head"], r["grams"]) for r in sp.hist_raw()[0]["rows"]], [(0, 15), (1, 20)])

    def test_exact_republication_can_restore_heads_before_eviction(self):
        self.publish(receipt(slots=[FIRST]))
        [old] = sp.hist_raw()
        old["rows"][0].pop("head", None)
        sp.HISTORY_FILE.write_text(json.dumps([old]))
        self.publish(receipt(slots=[FIRST]))
        self.publish(receipt(slots=[LATE]))
        self.assertEqual([r.get("head") for r in sp.hist_raw()[0]["rows"]], [0, 1])
