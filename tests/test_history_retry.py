"""U1 print history never makes another inventory request, even across retries and restarts."""
import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, _ = load()
SERVER = "https://store.example/shop"
HOST = "http://printer.example:7125"
DEV = "auto-printer-example-7125"
FILE = [{"n": 1, "grams": 9.0, "preset": "", "material": "PLA", "colour": "FF0000"}]
SPOOLS = [{"id": 7, "initial_weight": 1000, "price": 20, "filament": {"name": "Red", "material": "PLA"}},
          {"id": 9, "initial_weight": 1000, "price": 30, "filament": {"name": "Blue", "material": "PLA"}}]


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def receipt(number=1, start=100, **more):
    return {"id": f"{number:032x}", "server": digest(SERVER), "job_key": digest(HOST + "\0parts/one.gcode"),
            "started_at": start, "finished_at": start + 60, "printer": "Desk", "file": "one.gcode",
            "slots": [{"head": 0, "spool": 7, "grams": 2.5}, {"head": 1, "spool": 9, "grams": 1.75}], **more}


def run(number=1, start=100, **more):
    return {"id": f"live-{number}", "printer": "Desk", "printer_id": DEV, "result": "finished", "pct": 100,
            "file": FILE, "trays": [{"key": 0, "spool_id": 7}], "record": True, "start": start, "name": "one",
            "job": {"name": "one", "file": "gcodes/Parts/ONE.gcode"}, "origin": SERVER, **more}


class History(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.path = self.root / "u1control" / "prints.json"
        self.path.parent.mkdir()
        self.settings = {"spool_source": "spoolman", "spoolman_url": SERVER, "book_usage": "ask"}
        self.local = {DEV: {"link": {"ip": HOST, "kind": "moonraker"}}}
        for p in (mock.patch.object(sp, "_orca_data_dir", return_value=self.root),
                  mock.patch.object(sp, "HISTORY_FILE", self.root / "history.json"),
                  mock.patch.object(sp, "USAGE_FILE", self.root / "usage.json"),
                  mock.patch.object(sp, "get_settings", return_value=self.settings),
                  mock.patch.object(sp, "_local", self.local),
                  mock.patch.object(sp, "plate_spools", return_value=SPOOLS),
                  mock.patch.dict(sp._peer, {"u1_prints": None}),
                  mock.patch.dict(sp._spool_cache, {"url": SERVER, "spools": SPOOLS}),
                  mock.patch.object(sp, "usage_book", side_effect=AssertionError("history must not book")),
                  mock.patch.object(sp, "spoolman_use", side_effect=AssertionError("no second debit"))):
            p.start()
            self.addCleanup(p.stop)
        sp.current_origin()
        sp._spool_cache.update(url=SERVER, spools=SPOOLS)

    def write(self, *records):
        self.path.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": records}))
        sp._peer["u1_prints"] = None  # also exercise a restart
        sp.note_u1_prints()

    def check(self, count=1):
        hist = sp.hist_load()
        self.assertEqual(len(hist), count, hist)
        for entry in hist:
            self.assertEqual([(r["spool"], r["grams"]) for r in entry["rows"]], [(7, 2.5), (9, 1.75)])
        self.assertEqual(sp.usage_load()["prints"], [])
        return hist

    def live(self, number=1, start=100, **more):
        with mock.patch.object(sp._rfid.time, "time", return_value=start + 62):
            sp._end(DEV, run(number, start, **more))

    def test_history_only_keeps_toolhead_hundredths_before_a_receipt_arrives(self):
        spools = [dict(SPOOLS[0], price=21), dict(SPOOLS[1], price=40)]
        trays = [{"key": 0}, {"key": 1, "spool_id": 7, "tray_color": "00B543", "tray_type": "PETG"},
                 {"key": 2, "spool_id": 9, "tray_color": "DB172D", "tray_type": "PETG"}, {"key": 3}]
        meta = {"filament_weight": [0, 31.10, 4.79, 0], "filament_weight_total": 35.89,
                "filament_colour": ["FFFFFF", "00B543", "DB172D", "2545DC"], "filament_type": ["PETG"] * 4}
        with mock.patch.object(sp, "plate_spools", return_value=spools):
            self.live(file=sp._netprinters.moon_items(meta), trays=trays)
        [entry] = sp.hist_load()
        self.assertEqual([(r["spool"], r["grams"], r["cost"]) for r in entry["rows"]],
                         [(7, 31.1, 0.6531), (9, 4.79, 0.1916)])
        self.assertEqual(round(sum(r["cost"] for r in entry["rows"]), 2), 0.84)
        self.assertEqual(sp.usage_load()["prints"], [])

    def test_history_only_keeps_small_measurable_amounts(self):
        self.live(file=[dict(FILE[0], grams=0.04)])
        [entry] = sp.hist_load()
        self.assertEqual(entry["rows"][0]["grams"], 0.04)
        self.assertEqual(entry["rows"][0]["cost"], 0.0008)

    def test_spool_list_outage_is_retried_without_marking_done(self):
        with mock.patch.object(sp, "plate_spools", side_effect=[None, SPOOLS]), mock.patch.object(sp._rfid.time, "sleep") as wait:
            self.live()
        wait.assert_called_once()
        self.assertEqual(sp.usage_load()["done"], ["live-1"])
        self.assertEqual(sp.hist_load()[0]["rows"][0]["grams"], 9.0)

    def test_disk_error_does_not_mark_the_print_done(self):
        with mock.patch.object(sp, "hist_note", side_effect=OSError("busy")):
            self.assertIs(sp.usage_finish(run(), DEV), False)
        self.assertEqual(sp.usage_load()["done"], [])
        sp.usage_finish(run(), DEV)
        sp.usage_finish(run(), DEV)
        self.assertEqual(len(sp.hist_load()), 1)

    def test_retry_after_the_history_write_cannot_replace_a_confirmed_receipt(self):
        original = sp.usage_save

        def interrupted(data):
            if data.get("done"):
                raise OSError("busy")
            original(data)

        with mock.patch.object(sp, "usage_save", side_effect=interrupted), mock.patch.object(sp, "END_TRIES", 1):
            self.live()
        self.assertEqual(sp.usage_load()["done"], [])
        self.write(receipt())
        self.live()
        self.check()
        self.assertEqual(sp.usage_load()["done"], ["live-1"])

    def test_job_identity_is_saved_before_a_monitor_disconnects(self):
        state = {"name": "Desk", "link": DEV, "units": {}, "ext": {}, "idle_seen": True,
                 "job": {"gcode_state": "RUNNING", "mc_percent": 1, "gcode_file": "gcodes/Parts/ONE.gcode"}}
        with mock.patch.object(sp._rfid.time, "time", return_value=100):
            [saved] = [data for event, _, data in sp.usage_track(DEV, state, True) if event == "start"]
        self.local.clear()
        self.live(u1_key=saved["u1_key"])
        self.write(receipt())
        self.check()

    def test_no_file_never_uses_the_last_slice_and_a_receipt_can_arrive_later(self):
        with mock.patch.object(sp, "_try_fetch", return_value=None):
            self.live(file=None, plan=FILE)
        self.assertEqual(sp.hist_load(), [])
        self.write(receipt())
        self.write(receipt())
        self.assertEqual(self.check()[0]["rows"][0]["cost"], 0.05)

    def test_same_print_when_the_live_observation_arrives_first(self):
        self.live()
        self.write(receipt())
        self.write(receipt())
        self.check()

    def test_receipt_first_and_an_immediate_reprint_with_the_same_name(self):
        self.write(receipt())
        self.live()
        self.live(2, 165)
        self.write(receipt(), receipt(2, 165))
        self.write(receipt(), receipt(2, 165))
        self.check(2)

    def test_a_receipt_does_not_need_another_inventory_read_to_finish_a_run(self):
        self.write(receipt())
        sp.usage_save({"active": {DEV: run()}})
        with mock.patch.object(sp, "plate_spools", return_value=None), mock.patch.object(sp._rfid.time, "sleep") as wait:
            self.live()
        wait.assert_not_called()
        self.assertEqual(sp.usage_load()["done"], ["live-1"])
        self.assertEqual(sp.usage_load()["active"], {})
        self.check()

    def test_a_confirmed_weight_keeps_the_corresponding_waste_split_in_both_orders(self):
        item = [dict(FILE[0], grams=2.5, ws=0.3, wp=0.1)]
        self.live(file=item)
        self.write(receipt(), receipt(2, 300))
        self.live(2, 300, file=item)
        for e in self.check(2):
            first, second = e["rows"]
            self.assertEqual((first.get("ws"), first.get("wp")), (0.3, 0.1))
            self.assertNotIn("ws", second)
            self.assertNotIn("wp", second)

    def test_a_different_estimate_does_not_lend_waste_or_cost_to_the_confirmed_weight(self):
        self.live(file=[dict(FILE[0], grams=9.0, ws=6.3, wp=1.5)])
        sp._spool_cache["url"] = ""
        self.write(receipt())
        [e] = self.check()
        first = e["rows"][0]
        self.assertNotIn("ws", first)
        self.assertIsNone(first.get("cost"))

    def test_a_second_head_arriving_after_retry_replaces_the_first_receipt(self):
        self.write(receipt(slots=receipt()["slots"][:1]))
        self.assertEqual(len(sp.hist_load()[0]["rows"]), 1)
        self.write(receipt())
        self.check()

    def test_other_port_directory_and_server_do_not_coalesce(self):
        self.live()
        self.write(receipt(job_key=digest("http://printer.example:7126\0parts/one.gcode")),
                   receipt(2, job_key=digest(HOST + "\0another/one.gcode")),
                   receipt(3, server=digest("https://other.example/shop")))
        self.assertEqual(len(sp.hist_load()), 3)
        self.assertEqual(len(sp.hist_here(sp.hist_load())), 3)

    def test_off_unrelated_server_bad_shape_and_unsupported_version(self):
        self.settings["book_usage"] = "off"
        self.write(receipt())
        self.assertEqual(sp.hist_load(), [])
        self.settings["book_usage"] = "auto"
        self.write(None, receipt(server=digest("https://other.example")), receipt(id=""),
                   receipt(started_at=True), receipt(slots=[{"head": 1, "spool": True, "grams": 1}]),
                   receipt(slots=receipt()["slots"] * 2), receipt(slots=[{"head": 2, "spool": 3, "grams": float("inf")}]))
        self.assertEqual(sp.hist_load(), [])
        self.path.write_text(json.dumps({"schema": "u1control-prints", "version": 2, "prints": [receipt()]}))
        sp.note_u1_prints()
        self.assertEqual(sp.hist_load(), [])

    def test_a_failed_import_or_an_unavailable_cache_can_recover(self):
        sp._spool_cache["url"] = ""
        with mock.patch.object(sp._stats, "hist_note_many", side_effect=OSError("busy")):
            self.write(receipt())
        self.assertEqual(sp.hist_load(), [])
        sp.note_u1_prints()
        self.assertIsNone(self.check()[0]["rows"][0]["cost"])
        sp._spool_cache.update(url=SERVER, spools=SPOOLS)
        sp.note_u1_prints()
        self.assertEqual(self.check()[0]["rows"][0]["cost"], 0.05)
