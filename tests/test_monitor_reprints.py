"""History-only completions, including late workers and jobs without a printer task ID."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import DEV, FILE, HOST, SERVER, SPOOLS, receipt, run

sp, _ = load()
OTHER = "https://store.example:9443/shop"
PATH = run()["job"]["file"]
JOB = sp.job_ident({"subtask_name": "one", "gcode_file": PATH})


class MonitorReprints(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = root / "u1control" / "prints.json"
        self.path.parent.mkdir()
        self.settings = {"book_usage": "auto", "spool_source": "spoolman", "spoolman_url": SERVER}
        self.state = {"name": "Desk", "link": DEV, "ext": {}, "units": {0: {0: {"spool_id": 7}}}}
        for key, value in (("HISTORY_FILE", root / "history.json"), ("USAGE_FILE", root / "usage.json"),
                           ("_orca_data_dir", lambda: root), ("get_settings", lambda: self.settings),
                           ("_local", {DEV: {"link": {"ip": HOST, "kind": "moonraker"}}}),
                           ("plate_spools", lambda url: SPOOLS), ("stats_currency", lambda: "USD")):
            self.enterContext(mock.patch.object(sp, key, value))
        self.enterContext(mock.patch.dict(sp._live, printers={DEV: self.state}))
        self.enterContext(mock.patch.dict(sp._peer, u1_prints=None))
        self.fetch = self.enterContext(mock.patch.object(sp, "_try_fetch", return_value=FILE))
        self.book = sp.usage_book
        for name in ("usage_book", "usage_undo", "spoolman_use", "spoolman_unuse", "spoolman_call", "_spoolman_open"):
            guard = self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
            self.addCleanup(guard.assert_not_called)

    def publish(self, *records):
        doc = {"schema": "u1control-prints", "version": 1, "prints": records}
        self.path.write_text(json.dumps(doc), encoding="utf-8")
        sp.note_u1_prints()

    def totals(self, count, grams):
        stats = sp.stats_data("all")
        local = sp.hist_here(sp.hist_load())
        self.assertEqual(sum(r["grams"] for e in local for r in e["rows"]), grams, local)
        self.assertEqual((stats["prints"], stats["grams"]), (count, round(grams, 1)), local)
        self.assertEqual(sp.usage_load()["prints"], [])

    def live(self, n, start, end, **more):
        self.assertIsNot(sp.usage_finish(run(n, start, ended=end, **more), DEV, fetch=False), False)

    def missed(self, when, **ids):
        info = {"job": {**JOB, **ids}, "printer": "Desk", "record": True, "pct": 100, "result": "finished"}
        with mock.patch.object(sp.time, "time", return_value=when):
            sp._missed(DEV, info)

    def test_reversed_estimates_then_reversed_receipts(self):
        self.live(2, 165, 191, file=[dict(FILE[0], grams=6)])
        self.live(1, 100, 161)
        self.totals(2, 15)
        self.publish(receipt(2, 165, finished_at=190), receipt())
        self.totals(2, 8.5)
        self.assertEqual([(e["id"], e["receipt"]) for e in sp.hist_load()],
                         [("live-1", receipt()["id"]), ("live-2", receipt(2)["id"])])

    def observe(self, status, at, progress=0.01, used=None):
        stats = {"state": status, "filename": PATH, **({} if used is None else {"filament_used": used})}
        job = sp.moon_progress({"print_stats": stats, "virtual_sdcard": {"progress": progress}})
        job["ams"] = {"ams": [{"id": 0, "tray": [{"id": 0, "spool_id": 7}]}]}
        with mock.patch.object(sp.time, "time", return_value=at):
            sp.live_apply(DEV, "Desk", {"print": job}, link=DEV, full=True)

    def test_delayed_worker_uses_observed_end(self):
        # Save both active runs through usage_event. Hold only the asynchronous work.
        with mock.patch.object(sp, "spawn") as spawn:
            self.observe("printing", 100)
            self.observe("complete", 161, 1)
            self.observe("printing", 165)
            self.observe("complete", 191, 1)
        first, second = [c.args[2] for c in spawn.call_args_list if c.args[0] == sp._end]
        with mock.patch.object(sp.time, "time", return_value=500):
            sp._end(DEV, second)
            sp._end(DEV, first)
        self.assertEqual([(e["start"], e["time"]) for e in sp.hist_load()], [(100, 161), (165, 191)])
        self.assertEqual(sp.usage_load()["active"], {})
        self.totals(2, 18)

    def test_progress_reset_before_the_cancel_worker_runs(self):
        with mock.patch.object(sp, "spawn") as spawn:
            self.observe("printing", 100)
            self.observe("printing", 150, .5)
            self.observe("printing", 161)
            self.observe("complete", 191, 1)
        ends = [c.args[2] for c in spawn.call_args_list if c.args[0] == sp._end]
        for event in reversed(ends):
            sp._end(DEV, event)
        self.assertEqual([(e["result"], e["time"]) for e in sp.hist_load()], [("cancelled", 161), ("finished", 191)])
        self.totals(2, 13.5)

    def test_cancelled_klipper_print_books_the_millimetres_extruded(self):
        """A Moonraker poll's filament_used reaches the run, so a cancelled print books what Klipper extruded
        against the file's total (SPL-061), not its position in the file."""
        self.fetch.return_value = [dict(FILE[0], total_mm=1000.0)]
        with mock.patch.object(sp, "spawn") as spawn:
            self.observe("printing", 100, used=10.0)
            self.observe("printing", 150, .5, used=250.0)
            self.assertEqual(self.state["run"]["used_mm"], 250.0)
            self.observe("cancelled", 161, .5, used=250.0)
        [event] = [c.args[2] for c in spawn.call_args_list if c.args[0] == sp._end]
        self.assertEqual((event["result"], event["used_mm"]), ("cancelled", 250.0))
        sp._end(DEV, event)
        self.totals(1, 2.25)   # 9 g x 250/1000 mm, not 9 g x 50 %

    def test_done_before_active_cleanup_cannot_claim_a_new_start(self):
        stale = run(pct=1, job=sp.job_ident({"subtask_name": "ONE", "gcode_file": PATH}))
        sp.usage_save({"active": {DEV: stale}, "done": [stale["id"]]})
        with mock.patch.object(sp, "spawn") as spawn:
            self.observe("printing", 9000)
            self.observe("complete", 9060, 1)
        [event] = [c for c in spawn.call_args_list if c.args[0] == sp._end]
        sp._end(*event.args[1:])
        self.totals(1, 9)
        self.assertEqual(sp.hist_load()[0]["start"], 9000)

    def test_generated_run_ids_do_not_hide_another_server_in_the_same_second(self):
        for server in (SERVER, OTHER):
            self.settings["spoolman_url"] = server
            with mock.patch.object(sp, "spawn") as spawn:
                self.observe("printing", 100)
                self.observe("complete", 161, 1)
            [event] = [c for c in spawn.call_args_list if c.args[0] == sp._end]
            sp._end(*event.args[1:])
            self.totals(1, 9)
        self.assertCountEqual([e["origin"] for e in sp.hist_load()], [SERVER, OTHER])

    def test_touching_runs_and_coincident_notifications(self):
        self.live(2, 160, 190)
        self.live(1, 100, 160)
        self.live(3, 190, 250)
        self.live(4, 191, 251)
        self.live(5, 600, 600)
        self.live(6, 600, 600)
        self.assertEqual([e["id"] for e in sp.hist_load()], ["live-1", "live-2", "live-3", "live-5"])

    def test_resolved_servers_separate_and_equivalent_addresses_match(self):
        self.live(1, 100, 161)
        self.settings["spoolman_url"] = "https://STORE.example:443/shop/"
        self.live(2, 101, 162, origin=None)
        self.settings["spoolman_url"] = OTHER
        self.live(3, 100, 161, origin=None, file=[dict(FILE[0], grams=6)])
        self.totals(1, 6)
        self.settings["spoolman_url"] = SERVER
        self.publish(receipt())
        self.totals(1, 4.25)
        self.assertEqual([e["origin"] for e in sp.hist_load()], [SERVER, OTHER])

    def test_same_filename_while_first_missed_receipt_still_done(self):
        self.publish(receipt())
        self.missed(161)
        [first] = sp.usage_load()["done"]
        self.missed(162)
        self.totals(1, 4.25)
        self.missed(9000)
        self.missed(9001)
        self.totals(2, 13.25)
        self.assertIn(first, sp.usage_load()["done"])
        self.publish(receipt(2, 8940), receipt())
        self.totals(2, 8.5)

    def test_real_missed_event_requires_a_changed_last_job(self):
        self.missed(161)
        self.state["job"] = {"gcode_state": "FINISH", "subtask_name": "one", "gcode_file": PATH, "mc_percent": 100}
        with mock.patch.object(sp.time, "time", return_value=9000):
            self.assertEqual(sp.usage_track(DEV, self.state, True), [])
            self.state.update(fresh=True, last={"name": "other", "file": "other.gcode"})
            [(kind, printer, info)] = sp.usage_track(DEV, self.state, True)
        self.assertEqual(kind, "missed")
        with mock.patch.object(sp.time, "time", return_value=9600):
            sp._missed(printer, info)
        self.assertEqual([e["time"] for e in sp.hist_load()], [161, 9000])

    def test_weak_ids_across_a_time_boundary_and_done_rollover(self):
        self.missed(119, task_id="0")
        self.missed(121, task_id="0")
        self.totals(1, 9)
        sp.usage_save({"done": [str(i) for i in range(sp.USAGE_DONE)]})
        self.missed(239, task_id="0")
        self.missed(240, task_id="0")
        self.totals(2, 18)
        self.assertEqual(len(sp.usage_load()["done"]), sp.USAGE_DONE)

    def test_real_printer_ids_still_suppress_delayed_replays(self):
        for i, key in enumerate(sp.JOB_KEYS, 1):
            self.missed(1000 * i, **{key: str(i)})
            self.missed(9000, **{key: str(i)})
            self.totals(i, i * 9)
        self.assertEqual(self.fetch.call_count, len(sp.JOB_KEYS))
        sp.usage_save({"done": [f"{DEV}-42onegcodesPartsONEgcode"]})
        self.missed(12000, task_id="42")
        self.assertEqual(self.fetch.call_count, len(sp.JOB_KEYS))

    def test_duplicate_missed_reports_cannot_evict_real_done_markers(self):
        sp.usage_save({"done": ["previous-booking"]})
        self.missed(160)
        markers = sp.usage_load()["done"]
        self.missed(161)
        self.missed(162)
        self.assertEqual(sp.usage_load()["done"], markers)
        self.totals(1, 9)

    def test_old_path_id_and_history_remain_intact(self):
        legacy = f"{DEV}-onegcodesPartsONEgcode"
        self.live(1, None, 161, id=legacy, job=JOB)
        [prior] = sp.hist_raw()
        self.missed(162)
        self.totals(1, 9)
        self.missed(9000)
        self.totals(2, 18)
        self.assertEqual(sp.hist_raw()[0], prior)
        self.assertIn(legacy, sp.usage_load()["done"])

    def test_legacy_task_id_survives_done_rollover(self):
        legacy = f"{DEV}-42onegcodesPartsONEgcode"
        self.live(1, None, 161, id=legacy, job=dict(JOB, task_id="42"))
        sp.usage_save({"done": []})
        self.missed(9000, task_id="42")
        self.totals(1, 9)
        self.missed(9001, task_id="43")
        self.totals(2, 18)

    def test_legacy_done_marker_with_a_known_owner_stays_local(self):
        legacy = f"{DEV}-42onegcodesPartsONEgcode"
        self.live(1, None, 161, id=legacy, job=dict(JOB, task_id="42"))
        self.settings["spoolman_url"] = OTHER
        self.missed(161, task_id="42")
        self.totals(1, 9)
        self.settings["spoolman_url"] = SERVER
        self.missed(9000, task_id="42")
        self.totals(1, 9)
        self.fetch.assert_called_once()

    def test_missed_and_live_windows_agree_on_one_completion(self):
        self.live(1, 100, 161)
        self.missed(163)
        self.missed(600)
        self.live(2, 530, 601)
        self.totals(2, 18)
        self.assertEqual([e["time"] for e in sp.hist_load()], [161, 600])

    def test_failed_done_write_retries_same_missed_receipt(self):
        self.publish(receipt())
        save = sp.usage_save
        failures = []

        def interrupt(data):
            if data.get("done") and not failures:
                failures.append(data["done"][0])
                raise OSError("interrupted after saving history")
            save(data)

        with mock.patch.object(sp, "usage_save", side_effect=interrupt), mock.patch.object(sp.time, "sleep"):
            self.missed(161)
        self.assertEqual(len(failures), 1)
        self.assertEqual(sp.usage_load()["done"], failures)
        self.assertEqual(sp.usage_load()["last"][DEV], JOB)
        self.fetch.assert_called_once()
        self.totals(1, 4.25)

    def test_a_delayed_receipt_match_keeps_the_observed_time_for_replays(self):
        self.publish(receipt())
        self.missed(279)   # observed 119 seconds after the receipt's finish
        self.missed(281)   # a second window, two seconds after the first
        self.totals(1, 4.25)
        self.assertEqual(sp.hist_load()[0]["time"], 160)

    def test_interrupted_missed_receipt_stays_history_only_on_restart(self):
        self.publish(receipt())
        sp.usage_save({"last": {DEV: {"name": "other", "file": "other.gcode"}}})
        save = sp.usage_save

        def interrupt(data):
            if data["done"]:
                raise SystemExit("lost worker")
            save(data)

        with mock.patch.object(sp, "usage_save", side_effect=interrupt), self.assertRaises(SystemExit):
            self.missed(161)
        self.assertEqual(sp.usage_load()["done"], [])
        self.state.update(book_ok=True, job={"gcode_state": "FINISH", "subtask_name": "one", "gcode_file": PATH})
        with mock.patch.object(sp.time, "time", return_value=9000):
            [(kind, printer, saved)] = sp.usage_track(DEV, self.state, True)
            self.assertEqual(kind, "end")
            self.assertTrue(saved["record"])
            sp._end(printer, saved)
        self.fetch.assert_called_once()
        self.assertEqual(sp.usage_load()["done"], [sp.hist_load()[0]["job"]["u1_run_id"]])
        self.assertEqual(sp.usage_load()["active"], {})
        self.totals(1, 4.25)

    def test_failed_history_write_preserves_the_observed_end_for_restart(self):
        sp.usage_save({"active": {DEV: run(file=None)}})
        with mock.patch.object(sp, "hist_note", side_effect=OSError("interrupted history")):
            self.assertIs(sp.usage_finish(run(ended=161), DEV, fetch=False), False)
        self.assertEqual(sp.usage_load()["done"], [])
        self.publish(receipt())
        self.state["job"] = {"gcode_state": "FINISH", "subtask_name": "one", "gcode_file": PATH}
        with mock.patch.object(sp.time, "time", return_value=9000):
            [(kind, printer, saved)] = sp.usage_track(DEV, self.state, True)
            self.assertEqual(kind, "end")
            sp._end(printer, saved)
        self.fetch.assert_not_called()
        self.totals(1, 4.25)
        self.assertEqual(sp.usage_load()["done"], ["live-1"])
        self.assertEqual(sp.usage_load()["active"], {})

    def test_missed_booking_stays_late_and_requires_manual_action(self):
        info = {"job": JOB, "printer": "X1", "pct": 100, "result": "finished", "record": False}
        sp._missed("p1", info)
        sp._missed("p1", info)
        self.fetch.assert_called_once()
        [pending] = sp.usage_load()["prints"]
        self.assertEqual((pending["id"], pending["state"], pending["late"]), ("p1-onegcodesPartsONEgcode", "pending", True))
        self.assertEqual(sp.hist_load(), [])

    def test_removal_preserves_an_interrupted_history_write(self):
        sp.usage_save({"active": {DEV: run(file=None)}})
        with mock.patch.object(sp, "hist_note", side_effect=OSError("interrupted history")):
            self.assertIs(sp.usage_finish(run(ended=161), DEV, fetch=False), False)
        sp.usage_orphan(DEV, "Desk", False)
        self.fetch.assert_not_called()
        self.totals(1, 9)
        self.assertEqual(sp.usage_load()["active"], {})

    def test_a_booking_twin_cannot_trigger_a_second_debit(self):
        with mock.patch.object(sp, "usage_book", self.book), mock.patch.object(sp, "spoolman_use") as debit:
            for n, server in enumerate((SERVER, OTHER), 1):
                self.settings["spoolman_url"] = server
                job = run(n, 100 + n, record=False, printer_id="p1", origin=server)
                sp.usage_finish(job, "p1", fetch=False)
            debit.assert_called_once_with(7, 9.0)
        self.assertEqual([e["id"] for e in sp.usage_load()["prints"]], ["live-1"])
