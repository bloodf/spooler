"""Plate stock warnings with the slicer's footer and an in-memory spool source."""

import json
import unittest
from types import SimpleNamespace
from unittest import mock

from plugin_loader import load

sp, orca = load()
RED_BLUE_RED = "FF0000;0000FF;FF0000"


def spool(sid, grams, colour="FF0000", vendor="QA"):
    return {"id": sid, "remaining_weight": grams, "initial_weight": 1000, "price": 30,
            "filament": {"id": 11, "name": "PLA", "material": "PLA", "color_hex": colour,
                         "vendor": {"name": vendor}}}


def context(colours="FF0000;FF0000;FF0000", ams=False, vendors="Generic;Generic;Generic"):
    config = {"filament_colour": colours, "filament_vendor": vendors,
              "filament_type": "PLA;PLA;PLA", "filament_settings_id": "PLA;PLA;PLA",
              "printer_model": "Bambu Lab" if ams else "QA"}
    return SimpleNamespace(config_value=config.get, step=orca.slicing.Step.psGCodePostProcess,
                           gcode_path="fake.gcode")


class PlateStockTest(unittest.TestCase):
    def check(self, usage, spools, margin=10, **settings):
        grams = sp.parse_usage(["; filament used [g] = " + usage])
        slots = sp.plate_slots(context(**settings), grams)
        with (mock.patch.object(sp, "spool_key", return_value="offline"),
              mock.patch.object(sp, "plate_spools", return_value=spools),
              mock.patch.object(sp, "loaded_spool_ids", return_value=set()),
              mock.patch.object(sp, "stats_currency", return_value="EUR")):
            notice, results = sp.check_plate(slots, margin)
        rows = sp.plate_rows(results)
        json.dumps(rows, allow_nan=False)
        return notice, results, rows

    def test_plate_lookup_never_prepares_spoolman_fields(self):
        url = "https://stock.invalid"
        stock = [spool(31, 8)]
        with (mock.patch.dict(sp._spool_cache, url="", time=0, spools=[]),
              mock.patch.object(sp, "current_origin", return_value=(url, 4)),
              mock.patch.object(sp, "get_spools", return_value={"ok": True, "spools": stock}) as get,
              mock.patch.object(sp, "ensure_fields") as fields):
            self.assertEqual(sp.plate_spools(url), stock)
            get.assert_called_once_with(url)
            fields.assert_not_called()
            # The regular list/setup path must still prepare the editable fields.
            self.assertTrue(sp.load_spools()["ok"])
            fields.assert_called_once_with()

    def test_exact_margin_and_one_milligram_below(self):
        for have, status in ((110, "ok"), (109.999, "barely"), (99.999, "short")):
            with self.subTest(have=have):
                notice, (result,), (row,) = self.check("100", [spool(101, have)])
                self.assertEqual((result["status"], result["padded"]), (status, 110))
                if have == 109.999:
                    self.assertIn("109.999 g", notice[1])
                    self.assertIn("109.999 g", row["detail"])
        _, (result,), _ = self.check("0.1, 0.2", [spool(101, 0.33)], ams=True)
        self.assertEqual((result["status"], result["padded"]), ("ok", 0.33))

    def test_one_candidate_cannot_cover_two_slots_on_its_own(self):
        notice, results, rows = self.check("60, 50", [spool(101, 90)])
        self.assertEqual([r["status"] for r in results], ["mixed", "mixed"])
        self.assertEqual([r["need"] for r in results], [60, 50])
        self.assertEqual([r["cost"] for r in results], [1.8, 1.5])
        self.assertEqual(notice[0], "warning")
        self.assertIn("may be loaded", notice[1])
        self.assertEqual(notice[1].count("110.0 g"), 1)
        self.assertIn("90.0 g", notice[1])
        self.assertNotIn("fullest", notice[1])
        for row in rows:
            self.assertEqual(row["ids"], [101])
            self.assertIn("110.0 g", row["detail"])
            self.assertIn("90.0 g", row["detail"])
            self.assertNotIn("pooled", row["meta"])

    def test_shared_margin_is_inclusive_and_respects_zero_percent(self):
        for have, margin, status in ((121, 10, "ok"), (120.999, 10, "barely"), (110, 0, "ok")):
            with self.subTest(have=have, margin=margin):
                _, results, _ = self.check("60, 50", [spool(101, have)], margin)
                self.assertEqual([r["status"] for r in results], [status, status])

    def test_ams_and_alternatives_keep_their_own_rules(self):
        _, (group,), _ = self.check("60, 50", [spool(101, 90)], ams=True)
        self.assertEqual((group["status"], group["slots"], group["pool"]), ("short", [1, 2], 2))
        spools = [spool(101, 90), spool(303, 90, vendor="Other")]
        _, results, _ = self.check("60, 50", spools, vendors="QA;Generic")
        self.assertEqual([(r["ids"], r["status"]) for r in results],
                         [([101], "ok"), ([101, 303], "ok")])
        _, results, _ = self.check("60, 50", spools, vendors="QA;Other")
        self.assertEqual([r["status"] for r in results], ["ok", "ok"])
        _, results, _ = self.check("120, 0", spools, ams=True)
        self.assertEqual([(r["pool"], r["status"]) for r in results], [(2, "ok")])

    def test_decimal_stock_comparison_keeps_the_original_pricing_input(self):
        candidate = dict(spool(101, 100), price=11)
        _, (group,), _ = self.check("0.01, 0.14", [candidate], ams=True)
        self.assertEqual(group["cost"], sp._cost(candidate, sum([0.01, 0.14])))

    def test_missing_mass_stays_unchecked_even_beside_a_stock_warning(self):
        for have, valid in ((90, "mixed"), (130, "ok")):
            with self.subTest(have=have):
                stock = [spool(101, have), spool(202, 200, "0000FF")]
                notice, results, rows = self.check("60, , 50", stock, colours=RED_BLUE_RED)
                self.assertEqual([(r["slots"], r["need"], r["status"]) for r in results],
                                 [([1], 60, valid), ([2], None, "unknown"), ([3], 50, valid)])
                self.assertEqual([r["ids"] for r in rows], [[101], [], [101]])
                self.assertEqual(rows[1]["headline"], "Not checked")
                self.assertIn("? g", rows[1]["detail"])
                self.assertEqual(notice[0], "warning")
                self.assertIn("Slot 2", notice[1])
                self.assertNotIn("quantity OK", notice[1])
                self.assertNotIn("no spool found", notice[1])

    def test_missing_is_not_a_zero_or_an_ams_refill(self):
        self.assertEqual(sp.parse_usage(["; filament used [g] = , 0, bad, 1.5, "]),
                         [None, 0, None, 1.5, None])
        stock = [spool(sid, 50) for sid in (101, 102, 103)]
        _, results, _ = self.check("120, , 0", stock, ams=True)
        self.assertEqual([(r["slots"], r["status"]) for r in results],
                         [([1], "short"), ([2], "unknown")])
        self.assertEqual(results[0]["pool"], 2)

    def test_slice_consumers_get_numeric_grams_and_the_original_slot_numbers(self):
        ctx = context(RED_BLUE_RED)
        with (mock.patch.object(sp, "read_tail", return_value=["; filament used [g] = 60, , 50"]),
              mock.patch.object(sp, "plate_settings", return_value=(True, 10)),
              mock.patch.object(sp, "slice_dest", return_value=("", "")),
              mock.patch.object(sp, "usage_plan") as plan, mock.patch.object(sp, "slice_fill_ctx"),
              mock.patch.object(sp.threading, "Thread") as thread):
            self.assertEqual(sp.SpoolerFilamentCheck().execute(ctx)[0], "success")
        slots = plan.call_args.args[0]
        used = [(s["n"], s["grams"]) for s in slots if s["grams"] > 0]
        self.assertEqual(used, [(1, 60), (3, 50)])
        self.assertEqual(slots[2]["colour"], "FF0000")
        thread.return_value.start.assert_called_once_with()


if __name__ == "__main__":
    unittest.main()
