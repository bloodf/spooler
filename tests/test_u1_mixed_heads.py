"""A single file weight cannot account for multiple U1 heads seen feeding a print."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import DEV, HOST, SERVER, receipt, run

sp, _ = load()
COLOURS = ["F7F7F7", "00B543", "DB172D", "2545DC"]
SPOOLS = [{"id": sid, "initial_weight": 1000, "price": price,
           "filament": {"material": "PETG", "color_hex": COLOURS[key]}}
          for key, sid, price in ((1, 73, 21), (2, 19, 40))]


def items(weights):
    return sp.moon_items({"filament_weight": weights, "filament_weight_total": sum(weights),
                          "filament_colour": COLOURS, "filament_type": ["PETG"] * 4})


class MixedHeads(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        settings = {"book_usage": "auto", "spool_source": "spoolman", "spoolman_url": SERVER}
        for name, value in (("HISTORY_FILE", self.root / "history.json"),
                            ("USAGE_FILE", self.root / "usage.json"), ("_orca_data_dir", lambda: self.root),
                            ("get_settings", lambda: settings), ("plate_spools", lambda url: SPOOLS),
                            ("_local", {DEV: {"link": {"ip": HOST, "kind": "moonraker"}}}),
                            ("_moon_found", {DEV: {"u1": True}})):
            self.enterContext(mock.patch.object(sp, name, value))
        for name in ("usage_book", "usage_undo", "spoolman_call", "spoolman_use", "spoolman_unuse"):
            self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
        _, self.generation = sp.current_origin()
        self.enterContext(mock.patch.dict(sp._spool_cache, url=SERVER, time=1, spools=SPOOLS))
        self.enterContext(mock.patch.dict(sp._peer, u1_prints=None))
        trays = [dict(key=i, tray_color=c, tray_type="PETG") for i, c in enumerate(COLOURS)]
        trays[1]["spool_id"], trays[2]["spool_id"] = 73, 19
        self.job = run(ended=162, trays=trays, file=items([0, 0, 27.5, 0]))
        self.job["u1_key"] = sp.job_key(DEV, self.job["job"])
        self.item, = self.job["file"]

    def track(self, *samples):
        for head, layer in samples:
            prog = {"gcode_state": "RUNNING", "tray_now": str(head), "layer_num": layer}
            sp._note_tray(DEV, {"run": self.job, "prog": prog})

    def test_mixed_layers_wait_for_the_split_receipt(self):
        self.track((2, 0), (1, 1), (2, 1), (1, 2), (2, 2), (1, 3), (2, 3))
        self.assertEqual(self.job["used"], [1, 2])
        self.assertEqual((self.item["n"], self.item["grams"]), (3, 27.5))
        for tray in self.job["trays"]:
            tray.pop("spool_id", None)
        self.job["u1_heads"] = {"run": self.job["id"], "generation": self.generation,
                                "printer": DEV, "ids": {"2": 19}}
        sp.usage_finish(self.job, DEV, fetch=False)
        self.assertEqual(sp.hist_load(), [])
        record = receipt(slots=[{"head": 1, "spool": 73, "grams": 10},
                                {"head": 2, "spool": 19, "grams": 17.5}])
        path = self.root / "u1control" / "prints.json"
        path.parent.mkdir()
        path.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": [record]}))
        sp.note_u1_prints()
        entry, = sp.hist_load()
        self.assertEqual(entry["receipt"], record["id"])
        self.assertEqual([(r["head"], r["spool"], r["grams"], r["cost"]) for r in entry["rows"]],
                         [(1, 73, 10, 0.21), (2, 19, 17.5, 0.70)])
        self.assertEqual(sp.stats_data("all")["cost"], 0.91)
        self.assertEqual(sp.usage_load()["prints"], [])

    def test_initial_ids_cannot_assign_the_total_by_colour_or_position(self):
        self.track((2, 1), (1, 2))
        self.assertEqual(sp._run_fit(self.job, self.item, 1), (None, 1))
        self.assertEqual(sp._run_fit(self.job, dict(self.item, material="ABS"), 1), (None, 0))

    def test_tied_heads_still_count_as_two_matches(self):
        self.track((1, 1), (2, 2))
        self.job["trays"][1]["tray_color"] = COLOURS[2]
        self.assertEqual(sp._run_fit(self.job, self.item, 1), (None, 2))

    def test_separate_weights_keep_both_heads(self):
        self.track((1, 1), (2, 1))
        self.job["file"] = items([0, 31.10, 4.79, 0])
        sp.usage_finish(self.job, DEV, fetch=False)
        entry, = sp.hist_load()
        self.assertEqual([(r["spool"], r["grams"]) for r in entry["rows"]], [(73, 31.1), (19, 4.79)])

    def test_missing_layers_and_a_switch_before_printing_are_not_mixed_use(self):
        self.track((1, None), (2, None))
        self.assertEqual(sp.run_tray(self.job, self.item, 1)["spool_id"], 19)
        self.track((1, 0), (2, 1), (2, 2))
        self.assertEqual(self.job["used"], [2])
        self.assertEqual(sp.run_tray(self.job, self.item, 1)["spool_id"], 19)

    def test_an_external_spare_is_not_a_second_head(self):
        self.job["trays"].append(dict(key=254, spare=True, tray_type="PLA"))
        self.track((2, 1), (254, 2))
        self.assertEqual(sp.run_tray(self.job, self.item, 1)["spool_id"], 19)

    def test_other_printers_and_bookings_keep_the_unique_match(self):
        self.track((1, 1), (2, 2))
        for job in (dict(self.job, printer_id="auto-other"), dict(self.job, record=False)):
            self.assertEqual(sp.run_tray(job, self.item, 1)["spool_id"], 19)
