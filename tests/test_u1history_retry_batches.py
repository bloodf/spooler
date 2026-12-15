"""Multiple U1 publications while the history writer is unavailable."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import SERVER, SPOOLS, digest, receipt

reader, _ = load()
writer, _ = load()
OTHER = "https://other.invalid/shop"
FIRST = {"head": 0, "spool": 7, "grams": 15}
SECOND = dict(FIRST, head=1)
THIRD = {"head": 2, "spool": 9, "grams": 20}


class RetryBatches(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = root / "u1control" / "prints.json"
        self.path.parent.mkdir()
        self.settings = {"book_usage": "ask", "spoolman_url": SERVER}
        for sp in (reader, writer):
            for name, value in (("HISTORY_FILE", root / "history.json"), ("USAGE_FILE", root / "usage.json"),
                                ("_orca_data_dir", lambda: root), ("get_settings", lambda: self.settings)):
                self.enterContext(mock.patch.object(sp, name, value))
            self.enterContext(mock.patch.dict(sp._peer, clear=True))
            self.enterContext(mock.patch.dict(sp._spool_cache))
            sp.current_origin()
            sp._spool_cache.update(url=SERVER, spools=SPOOLS)
            for name in ("usage_save", "usage_book", "usage_undo", "plate_spools", "load_spools",
                         "_spoolman_open", "spoolman_call", "spoolman_use", "spoolman_unuse"):
                guard = self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
                self.addCleanup(guard.assert_not_called)

    def publish(self, *records):
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": records}))
        tmp.replace(self.path)
        reader.note_u1_prints()
        self.assertFalse(reader.USAGE_FILE.exists())

    def check_ids(self, *numbers):
        raw = reader.hist_raw()
        self.assertCountEqual([e["receipt"] for e in raw], [receipt(n)["id"] for n in numbers])
        self.assertNotIn("u1_retry", reader._peer)
        backup = reader.HISTORY_FILE.with_name("history.json.bak")
        self.assertEqual(json.loads(backup.read_text()), raw)
        with mock.patch.object(reader._stats, "hist_note_many", side_effect=AssertionError("repeat write")):
            reader.note_u1_prints()

    def test_two_evicted_receipts_and_the_current_window(self):
        first = receipt()
        other = receipt(2, job_key=digest("another/one.gcode"))  # Same name and times.
        latest = receipt(3, 300)
        with writer._usage_lock:
            self.publish(first)
            self.publish(other)
            self.publish(latest)  # Neither earlier receipt is still in the file at unlock.
            self.assertFalse(reader.HISTORY_FILE.exists())
        reader.note_u1_prints()
        self.check_ids(1, 2, 3)
        self.assertEqual({e["receipt"]: e["u1_key"] for e in reader.hist_raw()},
                         {r["id"]: r["job_key"] for r in (first, other, latest)})

    def test_evicted_heads_keep_equal_weights_on_distinct_heads_only_once(self):
        self.publish(receipt(slots=[FIRST]))
        with writer._usage_lock:
            self.publish(receipt(slots=[SECOND]))
            self.publish(receipt(slots=[THIRD]))
            self.publish(receipt(slots=[SECOND]))
            self.publish()
        reader._spool_cache["spools"] = [dict(SPOOLS[0], price=50), SPOOLS[1]]
        reader.note_u1_prints()
        self.check_ids(1)
        [saved] = reader.hist_raw()
        self.assertCountEqual([(r["head"], r["grams"], r["cost"]) for r in saved["rows"]],
                              [(0, 15, .3), (1, 15, .75), (2, 20, .6)])

    def test_failed_replacement_preserves_the_retry_and_the_new_publication(self):
        with writer._usage_lock:
            self.publish(receipt())
            self.publish(receipt(2, 200))
        with mock.patch.object(reader._filament_profiles, "_replace", side_effect=OSError("busy")) as replace:
            self.publish(receipt(3, 300))
            replace.assert_called_once()
            self.assertFalse(reader.HISTORY_FILE.exists())
        self.publish(receipt(4, 400))
        self.check_ids(1, 2, 3, 4)

    def test_no_winner_for_conflicts_even_when_one_copy_reappears(self):
        with writer._usage_lock:
            self.publish(*(receipt(n, slots=[FIRST]) for n in range(1, 7)))
            self.publish(receipt(1, slots=[dict(FIRST, grams=16), SECOND]),
                         receipt(2, slots=[dict(FIRST, spool=9)]),
                         receipt(3, job_key="a" * 64, slots=[SECOND]),
                         receipt(4, started_at=99, slots=[SECOND]),
                         receipt(5, finished_at=161, slots=[SECOND]))
            self.publish(receipt(2, slots=[FIRST]))
        self.publish(receipt(1, slots=[FIRST]), receipt(7, 700))
        self.check_ids(6, 7)

    def test_recompute_matches_across_beats_with_the_latest_history(self):
        with writer._usage_lock:
            self.publish(receipt(1, 100))
            self.publish(receipt(2, 140))
            # Both finishes are equally close. Neither receipt owns this estimate.
            live = {"id": "live", "origin": SERVER, "u1_key": receipt()["job_key"], "printer_id": "desk",
                    "time": 180, "result": "finished", "rows": [{"spool": 7, "grams": 9}]}
            opaque = {"id": "u1-" + receipt(3)["id"], "future": True}
            writer.HISTORY_FILE.write_text(json.dumps([live, opaque]))
        self.publish(receipt(3, 300))
        raw = reader.hist_raw()
        self.assertIn(live, raw)
        self.assertIn(opaque, raw)
        self.assertCountEqual([e["receipt"] for e in raw if e.get("receipt")], [receipt(n)["id"] for n in (1, 2)])

    def test_off_drops_all_pending_heads(self):
        with writer._usage_lock:
            self.publish(receipt(slots=[FIRST]))
            self.publish(receipt(slots=[SECOND]))
            self.settings["book_usage"] = "off"
            reader.note_u1_prints()
            self.assertNotIn("u1_retry", reader._peer)
        self.settings["book_usage"] = "ask"
        self.publish(receipt(2, 200))
        self.check_ids(2)

    def test_switch_while_busy_starts_a_fresh_batch(self):
        with writer._usage_lock:
            self.publish(receipt())
            self.settings["spoolman_url"] = OTHER
            self.publish(receipt(2, 200, server=digest(OTHER)), receipt(9))
        self.publish(receipt(3, 300, server=digest(OTHER)))
        self.check_ids(2, 3)
        self.assertEqual({e["origin"] for e in reader.hist_raw()}, {OTHER})

    def test_same_address_after_switch_is_a_new_generation(self):
        with writer._usage_lock:
            self.publish(receipt())
            self.settings["spoolman_url"] = OTHER
            reader.current_origin()
            self.settings["spoolman_url"] = SERVER
            self.publish(receipt(2, 200))
        self.publish(receipt(3, 300))
        self.check_ids(2, 3)

    def test_origin_changed_on_lock_acquisition_cannot_write_the_old_batch(self):
        with writer._usage_lock:
            self.publish(receipt())
            self.publish(receipt(2, 200))
        acquire = reader._usage_lock.acquire

        def switch(blocking):
            self.assertFalse(blocking)
            self.settings["spoolman_url"] = OTHER
            return acquire(blocking=False)

        with mock.patch.object(reader._usage_lock, "acquire", switch):
            self.publish(receipt(3, 300))
        self.assertFalse(reader.HISTORY_FILE.exists())
        self.assertNotIn("u1_retry", reader._peer)

    def test_full_retry_window_does_not_truncate_the_current_publication(self):
        limit = reader._u1history.MAX_PRINTS
        with writer._usage_lock:
            for start in range(0, limit, 20):
                self.publish(*(receipt(n, n * 100) for n in range(start + 1, min(start + 20, limit) + 1)))
        self.publish(receipt(limit + 1, (limit + 1) * 100))
        self.check_ids(*range(1, limit + 2))

    def test_repeated_records_do_not_crowd_out_either_update(self):
        limit = reader._u1history.MAX_PRINTS
        repeated = [receipt(n, n * 100) for n in range(1, limit)]
        with writer._usage_lock:
            self.publish(*repeated, receipt(limit, limit * 100))
            self.publish(*repeated, receipt(limit + 1, (limit + 1) * 100))
            self.publish(*repeated)
            self.assertLessEqual(len(reader._peer["u1_retry"][1]), limit)
        reader.note_u1_prints()
        self.check_ids(*range(1, limit + 2))
