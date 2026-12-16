"""An ambiguous U1 head must not supply an estimate, even with a warm catalogue."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import DEV, HOST, SERVER, receipt, run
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


class ConfirmedReceipt(unittest.TestCase):
    def check_price(self, stock):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        settings = {"book_usage": "auto", "spool_source": "spoolman", "spoolman_url": SERVER}
        for name, value in (("HISTORY_FILE", root / "history.json"), ("USAGE_FILE", root / "usage.json"),
                            ("_orca_data_dir", lambda: root), ("get_settings", lambda: settings),
                            ("_local", {DEV: {"link": {"ip": HOST, "kind": "moonraker"}}}),
                            ("plate_spools", lambda url: stock)):
            self.enterContext(mock.patch.object(sp, name, value))
        for name in ("usage_book", "usage_undo", "spoolman_call", "spoolman_use", "spoolman_unuse"):
            self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
        sp.current_origin()
        self.enterContext(mock.patch.dict(sp._spool_cache, url=SERVER, time=1, spools=stock))
        self.enterContext(mock.patch.dict(sp._peer, u1_prints=None))
        tray = head(stock)
        self.assertIsNone(tray.get("spool_id"))
        job = run(record=True, file=[ITEM], trays=[dict(tray, key=2)], used=[2], ended=162)
        job["u1_key"] = sp.job_key(DEV, job["job"])
        sp.usage_finish(job, DEV, fetch=False)
        self.assertEqual(sp.hist_load(), [])

        record = receipt(slots=[{"head": 2, "spool": 19, "grams": 27.5}])
        path = root / "u1control" / "prints.json"
        path.parent.mkdir()
        path.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": [record]}))
        for timestamp, rows, label, cost in [(1, stock, "", None), (2, [RUBI], "PETG Rubi", 1.1),
                                             (3, [GRANADA], "PETG Rubi", 1.1)]:
            sp._spool_cache.update(spools=rows, time=timestamp)
            sp.note_u1_prints()
            entry, = sp.hist_load()
            self.assertEqual(entry["receipt"], record["id"])
            row, = entry["rows"]
            self.assertEqual((row["head"], row["spool"], row["grams"]), (2, 19, 27.5))
            self.assertEqual((row["label"], row["cost"]), (label, cost))
            self.assertEqual(sp.usage_load()["prints"], [])

    def test_alias_conflict_clears_without_hiding_the_unrelated_spool(self):
        stock = [RUBI, dict(GRANADA, id=19.0), spool(73), dict(spool(73), archived=True),
                 {"id": [73]}, {"id": {"id": 19}}, None]
        self.assertEqual(sp._history_spools(stock), ({73: spool(73)}, {19}))

    def test_rubi_first(self):
        self.check_price([RUBI, GRANADA])

    def test_granada_first(self):
        self.check_price([GRANADA, RUBI])

    def test_same_price_different_labels(self):
        self.check_price([RUBI, dict(GRANADA, price=40)])

    def test_text_id_conflicts_with_numeric_id(self):
        self.check_price([RUBI, dict(GRANADA, id="19")])
