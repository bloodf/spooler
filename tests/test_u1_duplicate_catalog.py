"""An ambiguous U1 head must not supply an estimate, even with a warm catalogue."""
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import DEV, SERVER, run
from test_u1_late_catalogue import ITEM, spool

sp, _ = load()
RUBI = spool()
GRANADA = dict(RUBI, price=60, location="", filament=dict(RUBI["filament"], name="PETG Granada"))


def head(stock, sid=19, tag=""):
    config = {"filament_exist": [0, 0, 1, 0], "filament_spool_id": [0, 0, sid, 0],
              "filament_type": ["", "", "PETG", ""],
              "filament_color_rgba": ["", "", "DB172DFF", ""]}
    return sp.head_tray(2, config, {"info": [{}, {}, {"CARD_UID": tag}]}, stock)


class DuplicateCatalogue(unittest.TestCase):
    def estimate(self, tray, stock):
        job = run(record=True, file=[ITEM], trays=[dict(tray, key=2)], used=[2])
        with (tempfile.TemporaryDirectory() as tmp,
              mock.patch.object(sp, "USAGE_FILE", Path(tmp) / "usage.json"),
              mock.patch.object(sp, "HISTORY_FILE", Path(tmp) / "history.json"),
              mock.patch.object(sp, "get_settings", return_value={"spoolman_url": SERVER}),
              mock.patch.object(sp, "plate_spools", return_value=sp.active_spools(stock))):
            self.assertIsNot(sp.usage_finish(job, DEV), False)
            self.assertEqual(sp.usage_load()["prints"], [])
            self.assertEqual(sp.usage_load()["done"], [job["id"]])
            return [(r["spool"], r["grams"], r["cost"], r["label"])
                    for entry in sp.hist_load() for r in entry["rows"]]

    def test_duplicate_at_start_never_prices_by_order(self):
        for price in (40, 60):
            other = dict(GRANADA, price=price)
            for stock in ([RUBI, other], [other, RUBI]):
                with self.subTest(price=price, first=stock[0]["filament"]["name"]):
                    tray = head(stock)
                    self.assertEqual(self.estimate(tray, stock), [])
                    self.assertEqual(tray, head([]))

    def test_text_alias_cannot_fall_through_to_another_spool_at_the_location(self):
        stock = [RUBI, dict(GRANADA, id="19"), dict(spool(91), last_used="2026-12-01")]
        for sid in (19, "19"):
            tray = head(stock, sid)
            self.assertEqual(tray, head([]))
            self.assertEqual(self.estimate(tray, [RUBI]), [])

    def test_numeric_ids_that_share_a_history_key(self):
        other = dict(GRANADA, id=19.0)
        for stock in ([RUBI, other], [other, RUBI]):
            with self.subTest(first=stock[0]["filament"]["name"]):
                self.assertEqual(self.estimate(head(stock), stock), [])

    def test_a_tag_cannot_recover_the_duplicate_at_finish(self):
        stock = [dict(RUBI, extra={"tag": "A1B2C3D4"}), GRANADA]
        tray = head(stock, tag="A1B2C3D4")
        self.assertEqual(self.estimate(tray, stock), [])
        self.assertEqual(sp.tray_identity(tray), {})

    def test_location_or_colour_cannot_identify_a_duplicated_spool(self):
        for location in ("Desk U1 T3", ""):
            stock = [dict(row, location=location) for row in (RUBI, GRANADA)]
            with self.subTest(location=location):
                self.assertEqual(head(stock, sid=0), head([]))

    def test_duplicate_appearing_at_finish_cannot_replace_the_displayed_price(self):
        tray = head([RUBI])
        for sid in (19, "19", 19.0):
            other = dict(GRANADA, id=sid)
            for stock in ([RUBI, other], [other, RUBI]):
                with self.subTest(sid=repr(sid), first=stock[0]["filament"]["name"]):
                    self.assertEqual(self.estimate(tray, stock), [])

    def test_unrelated_duplicates_do_not_discard_known_consumption(self):
        other = dict(GRANADA, id=73)
        self.assertEqual(self.estimate(head([RUBI]), [other, RUBI, other]),
                         [(19, 27.5, 1.1, "PETG Rubi")])

    def test_archived_copy_does_not_hide_the_active_spool(self):
        old = dict(GRANADA, archived=True)
        for stock in ([old, RUBI], [RUBI, old]):
            tray = head(stock, sid="19")
            self.assertEqual(tray, head([RUBI]))
            self.assertEqual(self.estimate(tray, stock), [(19, 27.5, 1.1, "PETG Rubi")])
        self.assertEqual(head([old]), head([]))
