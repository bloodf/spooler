"""The first FINISH after a restart need not be the time the U1 actually finished."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import DEV, FILE, HOST, SERVER, SPOOLS, digest, receipt, run

sp, _ = load()
PATH = run()["job"]["file"]


class LateCompletion(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = root / "u1control" / "prints.json"
        self.path.parent.mkdir()
        settings = {"book_usage": "auto", "spool_source": "spoolman", "spoolman_url": SERVER}
        for name, value in (("HISTORY_FILE", root / "history.json"), ("USAGE_FILE", root / "usage.json"),
                            ("_orca_data_dir", lambda: root), ("get_settings", lambda: settings),
                            ("_local", {DEV: {"link": {"ip": HOST, "kind": "moonraker"}}}),
                            ("plate_spools", lambda url: SPOOLS), ("stats_currency", lambda: "USD"),
                            ("spawn", lambda fn, *args: fn(*args)), ("_try_fetch", lambda *args: FILE)):
            self.enterContext(mock.patch.object(sp, name, value))
        self.enterContext(mock.patch.dict(sp._live, printers={}))
        self.enterContext(mock.patch.dict(sp._peer, clear=True))
        sp.current_origin()
        self.enterContext(mock.patch.dict(sp._spool_cache, url=SERVER, spools=SPOOLS))
        for name in ("usage_book", "usage_undo", "_send_row", "spoolman_call", "_spoolman_open",
                     "spoolman_use", "spoolman_unuse"):
            guard = self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
            self.addCleanup(guard.assert_not_called)

    def poll(self, at, status, progress=1):
        job = sp.moon_progress({"print_stats": {"state": status, "filename": PATH},
                                "virtual_sdcard": {"progress": progress}})
        job["ams"] = {"ams": [{"id": 0, "tray": [{"id": 0, "spool_id": 7}]}]}
        with mock.patch.object(sp.time, "time", return_value=at):
            sp.live_apply(DEV, "Desk", {"print": job}, link=DEV, full=True)

    def interrupt(self, start=103):
        self.poll(start, "printing", .01)
        self.poll(start + 54, "printing", .93)
        sp._live["printers"].clear()
        saved = sp.usage_load()["active"][DEV]
        self.assertEqual(saved["pct"], 93)
        return saved["id"]

    def publish(self, *records):
        usage = sp.USAGE_FILE.read_bytes()
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": records}))
        tmp.replace(self.path)
        sp.note_u1_prints()
        self.assertEqual(sp.USAGE_FILE.read_bytes(), usage)

    def check(self, run_id, observed):
        history = sp.hist_load()
        self.assertEqual(len(history), 1)
        entry = history[0]
        self.assertEqual((entry["receipt"], entry["start"], entry["time"]), (receipt()["id"], 100, 160))
        self.assertEqual(entry["job"].get("u1_run_id", entry["id"]), run_id)
        self.assertEqual(entry["job"]["observed_end"], observed)
        self.assertEqual([r["grams"] for r in entry["rows"]], [2.5, 1.75])
        usage = sp.usage_load()
        self.assertEqual((usage["active"], usage["done"], usage["prints"]), ({}, [run_id], []))
        before = sp.HISTORY_FILE.read_bytes()
        self.poll(observed + 15, "complete")
        self.publish(receipt())
        self.assertEqual(sp.HISTORY_FILE.read_bytes(), before)
        self.assertEqual(sp.HISTORY_FILE.with_suffix(".json.bak").read_bytes(), before)

    def test_receipt_first_at_the_boundary(self):
        run_id = self.interrupt()
        self.publish(receipt())
        self.poll(280, "complete")
        self.check(run_id, 280)

    def test_late_receipt_replaces_the_saved_estimate_after_another_restart(self):
        run_id = self.interrupt()
        self.poll(700, "complete")
        self.assertEqual(sp.hist_load()[0]["rows"][0]["grams"], 9)
        sp._live["printers"].clear()
        sp._peer.clear()
        self.publish(receipt())
        self.check(run_id, 700)

    def test_before_the_boundary(self):
        run_id = self.interrupt()
        self.poll(279, "complete")
        self.publish(receipt())
        self.check(run_id, 279)

    def test_a_nearer_reprint_must_not_take_the_interrupted_run(self):
        first = self.interrupt()
        self.publish(receipt(2, 640))
        self.poll(700, "complete")
        self.publish(receipt(2, 640), receipt())
        one, two = sp.hist_load()
        self.assertEqual((one["id"], one["receipt"]), (first, receipt()["id"]))
        self.assertNotIn("printer_id", two)

    def test_two_reprints_of_the_same_file_keep_their_own_receipts(self):
        ids = []
        for start in (103, 281):
            ids.append(self.interrupt(start))
            self.poll(start + 177, "complete")
        self.publish(receipt(2, 278), receipt())
        self.assertEqual([(e["id"], e.get("receipt")) for e in sp.hist_load()],
                         [(ids[0], receipt()["id"]), (ids[1], receipt(2)["id"])])

    def test_two_receipts_covering_the_same_observations_do_not_compete_by_distance(self):
        self.interrupt()
        self.publish(receipt(), receipt(2, 95, finished_at=165))
        self.poll(700, "complete")
        self.assertEqual(len(sp.hist_load()), 3)
        self.assertFalse(any(e.get("printer_id") and e.get("receipt") for e in sp.hist_load()))

    def test_two_claims_on_one_receipt_are_ambiguous_even_at_different_distances(self):
        self.interrupt()
        self.poll(700, "complete")
        [live] = sp.hist_raw()
        other = dict(live, id="other", time=701, job=dict(live["job"], observed_end=701))
        sp.HISTORY_FILE.write_text(json.dumps([live, other]))
        self.publish(receipt())
        self.assertEqual(len(sp.hist_load()), 3)
        self.assertEqual(sum("receipt" not in e for e in sp.hist_load()), 2)

    def test_a_start_alone_does_not_extend_the_window_for_old_estimates(self):
        sp.usage_finish(run(start=103, ended=280), DEV, fetch=False)
        self.publish(receipt())
        self.assertEqual(len(sp.hist_load()), 2)

    def test_the_last_active_report_cannot_touch_or_follow_the_receipt_end(self):
        self.interrupt()
        self.poll(700, "complete")
        self.publish(receipt(finished_at=157))
        self.assertEqual(len(sp.hist_load()), 2)

    def test_a_receipt_that_only_covers_the_last_sample_cannot_claim_the_start(self):
        self.interrupt()
        self.poll(700, "complete")
        self.publish(receipt(start=110))
        self.assertEqual(len(sp.hist_load()), 2)

    def test_the_terminal_report_must_still_be_from_the_same_printer(self):
        self.interrupt()
        sp._local[DEV]["link"]["ip"] = HOST + "/other"
        self.poll(700, "complete")
        self.publish(receipt())
        self.assertEqual(len(sp.hist_load()), 2)

    def test_the_printer_address_and_full_path_matter_even_with_identical_names(self):
        self.interrupt()
        self.poll(700, "complete")
        self.publish(receipt(job_key=digest(HOST + "\0other/one.gcode")),
                     receipt(2, job_key=digest("http://other.example:7125\0parts/one.gcode")))
        self.assertEqual(len(sp.hist_load()), 3)

    def test_other_server_cannot_claim_the_estimate(self):
        self.interrupt()
        self.poll(700, "complete")
        other = "https://store.example/other"
        sp.get_settings()["spoolman_url"] = other
        sp.current_origin()
        self.publish(receipt(server=digest(other)))
        self.assertEqual(len(sp.hist_load()), 2)

    def test_a_cancelled_run_is_never_the_receipt(self):
        self.interrupt()
        self.poll(700, "cancelled", .93)
        self.publish(receipt())
        self.assertCountEqual([e["result"] for e in sp.hist_load()], ["finished", "cancelled"])

    def test_uninterrupted_completion_keeps_the_normal_window(self):
        self.poll(103, "printing", .01)
        self.poll(157, "printing", .93)
        self.poll(280, "complete")
        self.publish(receipt())
        self.assertEqual(len(sp.hist_load()), 2)

    def test_the_first_saved_running_report_can_identify_a_short_print(self):
        self.poll(103, "printing", .01)
        sp._live["printers"].clear()
        run_id = sp.usage_load()["active"][DEV]["id"]
        self.poll(700, "complete")
        self.publish(receipt())
        self.check(run_id, 700)

    def test_a_progress_delta_cannot_move_the_saved_running_sample(self):
        run_id = self.interrupt()
        self.poll(157, "printing", .93)
        with mock.patch.object(sp.time, "time", return_value=400):
            sp.live_apply(DEV, "Desk", {"print": {"mc_percent": 99}}, link=DEV)
        sp._live["printers"].clear()
        self.poll(700, "complete")
        self.publish(receipt())
        self.check(run_id, 700)

    def test_running_again_after_the_receipt_end_vetoes_a_match_even_at_the_same_percent(self):
        self.interrupt()
        self.poll(400, "printing", .93)
        sp._live["printers"].clear()
        self.poll(700, "complete")
        self.publish(receipt())
        self.assertEqual(len(sp.hist_load()), 2)

    def test_a_receipt_ahead_of_the_monitor_gets_no_longer_window(self):
        self.interrupt()
        self.poll(700, "complete")
        self.publish(receipt(finished_at=820))
        self.assertEqual(len(sp.hist_load()), 2)

    def test_a_small_clock_difference_in_the_other_direction_still_pairs(self):
        self.interrupt()
        self.poll(700, "complete")
        self.publish(receipt(finished_at=701))
        self.assertEqual(len(sp.hist_load()), 1)

    def test_an_interrupted_done_write_can_retry_the_same_receipt(self):
        run_id = self.interrupt(start=303)
        self.publish(receipt(start=100, finished_at=360))
        save = sp.usage_save

        def stop(data):
            if data["done"]:
                raise SystemExit("after pairing")
            save(data)

        with mock.patch.object(sp, "usage_save", side_effect=stop), self.assertRaises(SystemExit):
            self.poll(900, "complete")
        before = sp.HISTORY_FILE.read_bytes()
        sp._live["printers"].clear()
        self.poll(1800, "complete")
        self.assertEqual(sp.HISTORY_FILE.read_bytes(), before)
        self.assertEqual(sp.usage_load()["done"], [run_id])
        self.assertEqual(len(sp.hist_load()), 1)
