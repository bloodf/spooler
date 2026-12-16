"""U1 receipt identity, monotonic confirmation and retries in local history."""
import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import DEV, FILE, HOST, SERVER, SPOOLS, receipt, run

sp, _ = load()


class Reconciliation(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = root / "u1control" / "prints.json"
        self.path.parent.mkdir()
        settings = {"book_usage": "auto", "spool_source": "spoolman", "spoolman_url": SERVER}
        for name, value in (("HISTORY_FILE", root / "history.json"), ("USAGE_FILE", root / "usage.json"),
                            ("_local", {DEV: {"link": {"ip": HOST}}}), ("_orca_data_dir", lambda: root),
                            ("get_settings", lambda: settings), ("plate_spools", lambda url: SPOOLS),
                            ("stats_currency", lambda: "USD")):
            self.enterContext(mock.patch.object(sp, name, value))
        for name in ("usage_book", "usage_undo", "spoolman_call", "spoolman_use", "spoolman_unuse"):
            self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
        sp.current_origin()
        self.enterContext(mock.patch.dict(sp._spool_cache, url=SERVER, spools=SPOOLS))
        self.enterContext(mock.patch.dict(sp._peer, u1_prints=None))

    def publish(self, *records):
        doc = {"schema": "u1control-prints", "version": 1, "prints": records}
        self.path.write_text(json.dumps(doc), encoding="utf-8")
        sp.note_u1_prints()

    def live(self, n, start, end):
        job = dict(run()["job"], task_id=str(n))
        return sp.usage_finish(run(n, start, ended=end, job=job), DEV, fetch=False)

    def check_pair(self):
        entries = sp.hist_load()
        self.assertEqual([(e.get("receipt"), (e.get("job") or {}).get("task_id")) for e in entries],
                         [(receipt(1)["id"], "1"), (receipt(2)["id"], "2")])
        stats = sp.stats_data("all")
        self.assertEqual((stats["prints"], stats["grams"]), (2, 8.5))
        self.assertEqual(sp.usage_load()["prints"], [])

    def test_delayed_head_puts_the_older_receipt_last(self):
        self.live(2, None, 227)   # Spooler saw the finish only
        self.publish(receipt(2, 165), receipt(1))
        self.live(1, 100, 161)
        self.check_pair()

    def test_live_first_does_not_give_the_first_run_to_the_newer_receipt(self):
        self.live(1, 100, 166)   # the next job started at 165
        self.publish(receipt(1), receipt(2, 165))
        self.live(2, 165, 227)
        self.check_pair()

    def test_receipt_first_uses_the_closest_finish_across_the_boundary(self):
        self.publish(receipt(1), receipt(2, 165))
        self.live(1, 100, 166)
        self.live(2, 165, 227)
        self.check_pair()

    def test_late_finish_does_not_outweigh_the_matching_start(self):
        self.publish(receipt(1), receipt(2, 165, finished_at=190))
        self.live(1, 100, 176)
        self.live(2, 165, 191)
        self.check_pair()

    def test_touching_runs_do_not_overlap(self):
        self.publish(receipt())
        self.live(2, 160, 190)
        self.assertEqual(len(sp.hist_load()), 2)

    def test_equal_candidates_do_not_claim_a_legacy_run_by_list_order(self):
        self.live(1, None, 180)
        self.publish(receipt(1), receipt(2, 165, finished_at=200))
        self.assertEqual([e["id"] for e in sp.hist_load() if not e.get("receipt")], ["live-1"])

    def test_legacy_run_without_a_start_still_pairs_and_retries_once(self):
        self.publish(receipt())
        save = sp.usage_save

        def interrupted(data):
            if data.get("done"):
                raise OSError("after history")
            save(data)

        with mock.patch.object(sp, "usage_save", side_effect=interrupted):
            self.assertIs(self.live(1, None, 162), False)
        [first] = sp.hist_load()
        self.assertEqual(first["job"]["task_id"], "1")
        self.live(1, None, 420)   # the same run retried after the matching window
        self.assertEqual(sp.hist_load(), [first])
        self.assertEqual(sp.usage_load()["done"], ["live-1"])

    def test_a_missed_run_id_based_only_on_the_path_can_be_reused(self):
        self.publish(receipt())
        sp.usage_finish(run(start=None, ended=162), DEV, fetch=False)
        with sp._usage_lock:
            sp.usage_save({"done": []})   # the bounded recent list has rolled over
        sp.usage_finish(run(start=None, ended=420), DEV, fetch=False)
        self.assertEqual(len(sp.hist_load()), 2)

    def test_same_length_conflict_cannot_replace_unlabelled_confirmation(self):
        sp._spool_cache["spools"] = []
        self.publish(receipt())
        sp._spool_cache["spools"] = SPOOLS
        other = receipt()
        other["slots"][0]["grams"] = 8.5
        self.publish(other)
        self.assertEqual([r["grams"] for r in sp.hist_load()[0]["rows"]], [2.5, 1.75])

    def test_more_heads_must_still_include_both_identical_rows(self):
        slots = [dict(head=h, spool=7, grams=2.5) for h in (0, 1)]
        self.publish(receipt(slots=slots))
        before = sp.hist_load()
        self.publish(receipt(slots=[slots[0], dict(slots[1], grams=3), dict(head=2, spool=9, grams=4)]))
        self.assertEqual(sp.hist_load(), before)
        self.publish(receipt(slots=[dict(head=2, spool=9, grams=4), *slots]))
        self.assertEqual(sp.stats_data("all")["grams"], 9.0)

    def test_delayed_slot_on_same_spool_preserves_the_first_cost(self):
        first = dict(head=0, spool=7, grams=2.5)
        self.publish(receipt(slots=[first]))
        sp._spool_cache["spools"] = [dict(SPOOLS[0], price=50)]
        self.publish(receipt(slots=[first, dict(head=3, spool=7, grams=1.5)]))
        self.assertEqual([(r["grams"], r["cost"]) for r in sp.hist_load()[0]["rows"]],
                         [(2.5, 0.05), (1.5, 0.075)])

    def test_unique_weight_on_shared_spool_keeps_only_its_own_waste(self):
        item = dict(FILE[0], grams=2.5, ws=0.2, wp=0.1)
        sp.usage_finish(run(ended=161, file=[item]), DEV, fetch=False)
        self.publish(receipt(slots=[dict(head=h, spool=7, grams=g) for h, g in [(0, 2.5), (1, 1.5)]]))
        self.assertEqual([(r.get("ws"), r.get("wp")) for r in sp.hist_load()[0]["rows"]],
                         [(0.2, 0.1), (None, None)])

    def test_cache_gains_a_missing_spool_with_no_new_publication(self):
        sp._spool_cache["spools"] = SPOOLS[:1]
        self.publish(receipt())
        sp._spool_cache["spools"] = SPOOLS
        sp.note_u1_prints()
        self.assertEqual(sp.hist_load()[0]["rows"][1]["cost"], 0.0525)

    def test_fresh_prices_fill_gaps_for_known_ids_without_repricing_confirmed_rows(self):
        sp._spool_cache["spools"] = [dict(SPOOLS[0], price=None), SPOOLS[1]]
        self.publish(receipt())
        self.assertEqual([row["cost"] for row in sp.hist_load()[0]["rows"]], [None, 0.0525])
        sp._spool_cache.update(time=1000, spools=[SPOOLS[0], dict(SPOOLS[1], price=99)])
        sp.note_u1_prints()
        self.assertEqual([row["cost"] for row in sp.hist_load()[0]["rows"]], [0.05, 0.0525])

    def test_label_from_a_different_estimate_does_not_block_cost_recovery(self):
        self.live(1, 100, 161)
        sp._spool_cache["spools"] = []
        self.publish(receipt(slots=receipt()["slots"][:1]))
        self.assertIsNone(sp.hist_load()[0]["rows"][0]["cost"])
        sp._spool_cache["spools"] = SPOOLS
        sp.note_u1_prints()
        self.assertEqual(sp.hist_load()[0]["rows"][0]["cost"], 0.05)

    def test_unchanged_receipt_after_history_restore_preserves_other_records(self):
        self.live(1, 100, 161)
        saved = [{"future": 1}, *sp.hist_raw()]
        self.publish(receipt())
        with sp._usage_lock:
            sp._filament_profiles._write_json(sp.HISTORY_FILE, saved, keep=True)
        sp.note_u1_prints()
        self.assertIn(saved[0], sp.hist_raw())
        self.assertEqual([r["grams"] for r in sp.hist_load()[0]["rows"]], [2.5, 1.75])

    def test_generated_id_does_not_overwrite_another_servers_history(self):
        other = {"id": "u1-" + receipt()["id"], "origin": "https://other.example",
                 "time": 20, "rows": [{"spool": 7, "grams": 42}]}
        opaque = {"id": "u1-" + receipt(2)["id"], "future": True}
        with sp._usage_lock:
            sp._filament_profiles._write_json(sp.HISTORY_FILE, [other, opaque], keep=True)
        self.publish(receipt(), receipt(2, 300))
        self.assertIn(other, sp.hist_raw())
        self.assertIn(opaque, sp.hist_raw())

    def test_same_size_atomic_replacement_with_same_modification_time(self):
        self.publish(receipt())
        info = self.path.stat()
        new = self.path.with_suffix(".tmp")
        new.write_text(self.path.read_text().replace(receipt()["id"], receipt(2)["id"]))
        os.utime(new, ns=(info.st_atime_ns, info.st_mtime_ns))
        new.replace(self.path)
        sp.note_u1_prints()
        self.assertEqual(len(sp.hist_load()), 2)
