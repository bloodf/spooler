"""Historical credits follow the persisted deductions, including across two OrcaSlicer windows."""
import json
import tempfile
import threading
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

from plugin_loader import load

first, _ = load()
other, _ = load()
URL = "http://store.invalid"
SPOOLS = [{"id": sid, "initial_weight": 1000, "price": 20, "filament": {"name": str(sid)}} for sid in (7, 9)]
UNDO = {"type": "usage_undo", "run": "job", "spool": 7, "grams": 14.0}


class HistoricalCredit(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.writes = []
        settings = {"spool_source": "spoolman", "spoolman_url": URL, "stats": {"cur": "gbp"}}
        for window in (first, other):
            for patch in (mock.patch.object(window, "USAGE_FILE", root / "usage.json"),
                          mock.patch.object(window, "HISTORY_FILE", root / "history.json"),
                          mock.patch.object(window, "get_settings", return_value=settings),
                          mock.patch.object(window, "plate_spools", return_value=SPOOLS),
                          mock.patch.object(window, "spool_presets", return_value=[]),
                          mock.patch.object(window, "_spoolman_open", self.store)):
                self.enterContext(patch)

    def store(self, url, path, method="GET", body=None):
        if path == "info":
            return {"version": "0.27.1"}
        self.writes.append((url, method, path, body))
        return {}

    def book(self, *slots):
        rows = [{"slot": i, "spool": sid, "grams": grams, "state": "open"} for i, (sid, grams) in enumerate(slots, 1)]
        first.usage_save({"prints": [{"id": "job", "origin": URL, "time": 1000, "state": "pending", "rows": rows}]})
        self.assertEqual(first.usage_book("job", None), "")
        self.check_writes(*slots)
        self.writes.clear()

    def check_writes(self, *amounts):
        self.assertEqual(self.writes, [(URL, "PUT", f"spool/{sid}/use", {"use_weight": grams}) for sid, grams in amounts])

    def start_booking(self):
        rows = [{"slot": 1, "spool": 7, "grams": 10.0, "state": "open"},
                {"slot": 2, "spool": 9, "grams": 4.0, "state": "open"}]
        first.usage_save({"prints": [{"id": "job", "origin": URL, "time": 1000, "state": "pending", "rows": rows}]})

    def test_interrupted_deduction_in_stats_before_next_intent(self):
        self.start_booking()
        save = first.usage_save

        def stop_after_first_answer(data):
            save(data)
            if data["prints"][0]["rows"][0]["state"] == "booked":
                raise SystemExit

        with mock.patch.object(first, "usage_save", stop_after_first_answer), self.assertRaises(SystemExit):
            first.usage_book("job", None)
        self.check_writes((7, 10.0))
        self.assertEqual(other.stats_data("all")["grams"], 10.0)
        self.assertEqual(other.spool_detail(7)["cost"], 0.20)
        self.assertFalse(other.HISTORY_FILE.exists(), "the reader cannot repair the file itself")
        other.usage_book("job", None)
        self.assertEqual(other.stats_data("all")["grams"], 14.0)
        self.check_writes((7, 10.0), (9, 4.0))

    def test_failed_history_after_booking_preserves_weight_and_price(self):
        self.start_booking()
        with mock.patch.object(first, "hist_note", side_effect=OSError("history locked")):
            self.assertIn("history file", first.usage_book("job", None))
        self.check_writes((7, 10.0), (9, 4.0))
        self.assertEqual(other.stats_data("all")["grams"], 14.0)
        with mock.patch.object(other, "plate_spools", return_value=[]):
            other._store(lambda data: None)
            self.assertEqual(other.spool_detail(7)["cost"], 0.20)
            self.assertEqual(other.spool_detail(9)["cost"], 0.08)
        self.assertEqual(len(json.loads(other.HISTORY_FILE.read_text())), 1)
        self.check_writes((7, 10.0), (9, 4.0))

    def test_recovering_a_deduction_does_not_reprice_it_or_expose_private_fields(self):
        self.start_booking()
        save = first.usage_save

        def stop_after_first_answer(data):
            save(data)
            if data["prints"][0]["rows"][0]["state"] == "booked":
                raise SystemExit

        with mock.patch.object(first, "usage_save", stop_after_first_answer), self.assertRaises(SystemExit):
            first.usage_book("job", None)
        [entry] = other.usage_state()["prints"]
        self.assertNotIn("history_pending", entry)
        self.assertNotIn("booking_detail", entry["rows"][0])
        with mock.patch.object(other, "plate_spools", return_value=[dict(sp, price=40) for sp in SPOOLS]):
            other.usage_book("job", None)
        self.assertEqual(other.spool_detail(7)["cost"], 0.20)
        self.assertEqual(other.spool_detail(9)["cost"], 0.16)
        self.check_writes((7, 10.0), (9, 4.0))

    def test_interrupted_resolution_of_a_confirmed_deduction(self):
        self.start_booking()
        with mock.patch.object(first, "spoolman_use", side_effect=TimeoutError("unknown")):
            first.usage_book("job", None)
        save = other.usage_save

        def stop_after_check(data):
            save(data)
            raise SystemExit

        with mock.patch.object(other, "usage_save", stop_after_check), self.assertRaises(SystemExit):
            other.usage_resolve("job", 1, "applied")
        self.assertEqual(first.spool_detail(7)["grams"], 10.0)
        self.assertEqual(first.spool_detail(9)["grams"], 0)
        self.check_writes()

    def test_interrupted_before_next_intent_can_retry_from_the_remaining_preview(self):
        self.book((7, 10.0), (7, 4.0), (9, 4.0))
        save = first.usage_save

        def disk_full(data):
            if data["prints"][0]["rows"][1]["state"] == "sending":
                raise OSError("could not save second intent")
            save(data)

        with mock.patch.object(first, "usage_save", disk_full):
            self.assertEqual(first.usage_action(UNDO)["tone"], "error")
        self.check_writes((7, -10.0))
        [entry] = other.usage_state()["prints"]
        self.assertEqual([r["state"] for r in entry["rows"]], ["undone", "booked", "booked"])
        [preview] = other.spool_detail(7)["prints"]
        self.assertEqual((preview["grams"], preview["cost"], preview["undo"]), (4.0, 0.08, True))
        self.assertEqual(other.stats_data("all")["grams"], 8.0)
        self.assertTrue(other.usage_action(UNDO)["notice"])
        self.check_writes((7, -10.0))
        self.assertFalse(other.usage_action({**UNDO, "grams": preview["grams"]})["notice"])
        self.check_writes((7, -10.0), (7, -4.0))
        self.assertEqual(first.spool_detail(7)["prints"], [])
        self.assertEqual(first.spool_detail(9)["grams"], 4.0)

    def test_last_credit_survives_a_stop_before_the_print_summary_and_history(self):
        self.book((7, 10.0), (7, 4.0))
        save = first.usage_save

        def stop_after_last_answer(data):
            save(data)
            if all(r["state"] == "undone" for r in data["prints"][0]["rows"]):
                raise SystemExit

        with mock.patch.object(first, "usage_save", stop_after_last_answer), self.assertRaises(SystemExit):
            first.usage_action(UNDO)
        [entry] = other.usage_state()["prints"]
        self.assertEqual(entry["state"], "undone")
        self.assertEqual(other.spool_detail(7)["prints"], [])
        self.assertEqual(other.stats_data("all")["grams"], 0)
        other.usage_action(UNDO)
        self.check_writes((7, -10.0), (7, -4.0))

    def test_answer_not_saved_waits_for_confirmation_and_does_not_repeat_the_credit(self):
        self.book((7, 10.0), (7, 4.0), (9, 4.0))
        save = first.usage_save

        def lose_answer(data):
            if data["prints"][0]["rows"][1]["state"] == "undone":
                raise OSError("could not save second answer")
            save(data)

        with mock.patch.object(first, "usage_save", lose_answer):
            self.assertEqual(first.usage_action(UNDO)["tone"], "error")
        saved = json.loads(first.USAGE_FILE.read_text())["prints"][0]
        self.assertEqual(saved["rows"][1]["state"], "sending")
        [entry] = other.usage_state()["prints"]
        self.assertEqual(entry["state"], "unknown")
        self.assertEqual([r["state"] for r in entry["rows"]], ["undone", "unknown", "booked"])
        self.assertEqual(entry["rows"][1]["op"], "undo")
        self.assertTrue(entry["rows"][1]["error"])
        self.assertFalse(other.spool_detail(9)["prints"][0]["undo"])
        other.usage_action(UNDO)
        other.usage_action({"type": "usage_undo", "run": "job"})
        other.usage_action({"type": "usage_resolve", "run": "job", "slot": 2, "outcome": "applied"})
        first.usage_action(UNDO)
        self.check_writes((7, -10.0), (7, -4.0))
        self.assertEqual(other.spool_detail(7)["prints"], [])
        self.assertEqual(other.spool_detail(9)["grams"], 4.0)
        self.assertTrue(other.spool_detail(9)["prints"][0]["undo"])

    def test_windows_racing_the_same_confirmation_credit_both_equal_deductions_once(self):
        self.book((7, 7.0), (9, 7.0), (7, 7.0))
        ready = threading.Barrier(2, timeout=5)

        def confirm(window):
            def version(_minimum):
                ready.wait()  # both windows saw the same booking before either took the write lock
                return True

            with mock.patch.object(window, "spoolman_at_least", version):
                return window.usage_action(UNDO)

        with ThreadPoolExecutor(max_workers=2) as pool:
            replies = list(pool.map(confirm, (first, other)))
        self.assertCountEqual([bool(r["notice"]) for r in replies], [False, True])
        self.check_writes((7, -7.0), (7, -7.0))
        self.assertEqual(first.spool_detail(7)["prints"], [])
        self.assertEqual(other.spool_detail(9)["grams"], 7.0)
        other.usage_action({"type": "usage_undo", "run": "job"})
        first.usage_action({"type": "usage_undo", "run": "job"})
        self.check_writes((7, -7.0), (7, -7.0), (9, -7.0))

    def finish_repeated_slot(self):
        items = first.parse_slice(b'<config><plate><filament id="1" used_g="10"/>'
                                  b'<filament id="1" used_g="4"/></plate></config>')
        run = {"id": "job", "printer": "Desk", "name": "cube", "file": items, "pct": 100,
               "result": "finished", "trays": [{"key": 0, "spool_id": 7}]}
        first.usage_finish(run, fetch=False)

    def book_repeated_slot(self):
        self.finish_repeated_slot()
        self.assertFalse(first.usage_book("job", None))
        self.check_writes((7, 10.0), (7, 4.0))

    def test_repeated_slot_number_resolves_the_outstanding_credit_only(self):
        self.book_repeated_slot()

        def timeout(url, path, method="GET", body=None):
            if body == {"use_weight": -4.0}:
                raise TimeoutError("no reply")
            return self.store(url, path, method, body)

        with mock.patch.object(first, "_spoolman_open", timeout):
            [entry] = first.usage_action(UNDO)["prints"]
        self.assertEqual([(r["slot"], r["state"]) for r in entry["rows"]], [(1, "undone"), (1, "unknown")])
        self.check_writes((7, 10.0), (7, 4.0), (7, -10.0))
        [entry] = other.usage_action({"type": "usage_resolve", "run": "job", "slot": 1,
                                     "outcome": "not_applied"})["prints"]
        self.assertEqual([r["state"] for r in entry["rows"]], ["undone", "booked"])
        self.assertEqual(other.spool_detail(7)["grams"], 4.0)
        other.usage_action({**UNDO, "grams": 4.0})
        first.usage_action(UNDO)
        self.check_writes((7, 10.0), (7, 4.0), (7, -10.0), (7, -4.0))
        self.assertEqual(other.spool_detail(7)["prints"], [])

    def test_one_slot_cannot_have_two_indistinguishable_checks_outstanding(self):
        self.book_repeated_slot()

        def lost_reply(url, path, method="GET", body=None):
            reply = self.store(url, path, method, body)
            if method == "PUT":
                raise TimeoutError("applied, reply lost")
            return reply

        with mock.patch.object(first, "_spoolman_open", lost_reply):
            [entry] = first.usage_action(UNDO)["prints"]
        self.check_writes((7, 10.0), (7, 4.0), (7, -10.0))
        self.assertEqual([r["state"] for r in entry["rows"]], ["unknown", "booked"])
        other.usage_action({"type": "usage_resolve", "run": "job", "slot": 1, "outcome": "applied"})
        self.assertEqual(first.spool_detail(7)["grams"], 4.0)
        first.usage_action({**UNDO, "grams": 4.0})
        self.check_writes((7, 10.0), (7, 4.0), (7, -10.0), (7, -4.0))

    def test_repeated_slot_waits_for_a_deduction_to_be_checked_before_booking_more(self):
        self.finish_repeated_slot()
        with mock.patch.object(first, "spoolman_use", side_effect=TimeoutError("no reply")) as send:
            first.usage_book("job", None)
        self.assertEqual(send.call_args_list, [mock.call(7, 10.0)])
        [entry] = other.usage_state()["prints"]
        self.assertEqual([r["state"] for r in entry["rows"]], ["unknown", "open"])
        other.usage_action({"type": "usage_resolve", "run": "job", "slot": 1, "outcome": "not_applied"})
        first.usage_book("job", None)
        first.usage_book("job", None)
        other.usage_action(UNDO)
        self.check_writes((7, 10.0), (7, 4.0), (7, -10.0), (7, -4.0))

    def test_ambiguous_old_checks_cannot_be_resolved_against_the_wrong_spool(self):
        rows = [{"slot": 1, "spool": sid, "grams": 4.0, "op": "undo", "state": "unknown"} for sid in (7, 9)]
        first.usage_save({"prints": [{"id": "job", "origin": URL, "state": "unknown", "rows": rows}]})
        for outcome in ("applied", "not_applied"):
            result = other.usage_action({"type": "usage_resolve", "run": "job", "slot": 1, "outcome": outcome})
            self.assertEqual(result["prints"][0]["rows"], rows)
            self.assertTrue(result["notice"])
        first.usage_action({"type": "usage_undo", "run": "job"})
        self.check_writes()

    def test_failed_history_write_is_recovered_without_another_credit(self):
        self.book((7, 10.0), (7, 4.0), (9, 4.0))
        with mock.patch.object(first, "hist_note", side_effect=OSError("history locked")):
            result = first.usage_action(UNDO)
        self.assertIn("history file", result["notice"])
        self.assertEqual(result["tone"], "warn")
        self.check_writes((7, -10.0), (7, -4.0))
        before = other.HISTORY_FILE.read_bytes()
        self.assertEqual(other.spool_detail(7)["prints"], [])
        self.assertEqual(other.stats_data("all")["grams"], 4.0)
        self.assertEqual(other.HISTORY_FILE.read_bytes(), before, "pure reads must stay read-only")
        newer = [{"id": str(i), "state": "booked", "rows": []} for i in range(other.USAGE_PRINTS)]
        with mock.patch.object(other, "hist_note_many", side_effect=OSError("still locked")):
            other._store(lambda data: data.update(prints=other.keep_prints(newer + data["prints"])))
        self.assertEqual(other.spool_detail(7)["prints"], [], "aging out must not restore the old weight")
        other._store(lambda data: data.update(prints=other.keep_prints(data["prints"])))
        self.assertNotIn("job", [e["id"] for e in other.usage_load()["prints"]])
        [saved] = json.loads(other.HISTORY_FILE.read_text())
        self.assertEqual([(r["spool"], r["grams"], r["cost"]) for r in saved["rows"]], [(9, 4.0, 0.08)])
        first.usage_action(UNDO)
        self.check_writes((7, -10.0), (7, -4.0))

    def test_stop_after_not_applied_resolution_restores_only_the_uncredited_spool(self):
        self.book((7, 10.0), (9, 4.0))

        def no_reply_on_seven(url, path, method="GET", body=None):
            if path == "spool/7/use":
                raise TimeoutError("no reply")
            return self.store(url, path, method, body)

        with mock.patch.object(first, "_spoolman_open", no_reply_on_seven):
            [entry] = first.usage_action({"type": "usage_undo", "run": "job"})["prints"]
        self.assertEqual([r["state"] for r in entry["rows"]], ["unknown", "undone"])
        self.check_writes((9, -4.0))
        save = other.usage_save

        def stop_after_check(data):
            save(data)
            raise SystemExit

        with mock.patch.object(other, "usage_save", stop_after_check), self.assertRaises(SystemExit):
            other.usage_action({"type": "usage_resolve", "run": "job", "slot": 1, "outcome": "not_applied"})
        self.assertEqual(first.spool_detail(9)["prints"], [])
        detail = first.spool_detail(7)
        self.assertEqual(detail["grams"], 10.0)
        self.assertTrue(detail["prints"][0]["undo"])
        first.usage_action({**UNDO, "grams": 10.0})
        other.usage_action({"type": "usage_undo", "run": "job"})
        self.check_writes((9, -4.0), (7, -10.0))
