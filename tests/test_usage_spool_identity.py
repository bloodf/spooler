"""A catalogue that repeats a spool id must not decide a booking, its label or its cost by the order of the spools."""
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, _ = load()
REAL_PLATE_SPOOLS = sp.plate_spools   # setUp replaces it with the stand-in catalogue
NOT_FINISHED = "Spooler could not finish that. Check the spool in Spoolman."
SERVER = "https://stock.invalid"
ITEMS = [{"n": 1, "grams": 12.34, "preset": "", "material": "PLA", "colour": "FF0000"}]


def spool(sid, name, price, **more):
    return {"id": sid, "price": price, "initial_weight": 1000, "remaining_weight": 800, "location": "",
            "filament": {"name": name, "material": "PLA", "color_hex": "FF0000", "vendor": {"name": "V"}}, **more}


ALPHA, BETA = spool(19, "Alpha", 20), spool(19, "Beta", 60)
OTHER = spool(7, "Other", 30)


def row(slot, spool=None, grams=5.0, **more):
    return {"slot": slot, "state": "open", "spool": spool, "grams": grams, "label": "", "error": "", **more}


class Identity(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.settings = {"spoolman_url": SERVER, "spool_source": "spoolman", "book_usage": "auto"}
        self.catalogue = []
        self.uses = []
        for key, value in (("USAGE_FILE", root / "usage.json"), ("HISTORY_FILE", root / "history.json"),
                           ("get_settings", lambda: self.settings), ("plate_spools", lambda url: self.catalogue)):
            self.enterContext(mock.patch.object(sp, key, value))
        self.enterContext(mock.patch.object(sp, "usage_mode", lambda: self.settings["book_usage"]))
        self.enterContext(mock.patch.object(sp._printers, "printers_cfg", return_value=[]))
        self.enterContext(mock.patch.object(sp, "spoolman_use", lambda spool, grams: self.uses.append((spool, grams))))
        sp.current_origin()

    def finish(self, tray_id=19, **tray):
        """A print that ended with a job file, one slot, its tray naming spool tray_id."""
        tray = {"key": 0, "tray_type": "PLA", "tray_color": "FF0000FF", "spool_id": tray_id, **tray}
        job = sp._ended({"id": "r1", "name": "cube", "file": ITEMS, "trays": [tray], "used": [0]}, "Desk", "finished", 100)
        sp.usage_finish(job, "", fetch=False)

    def reset(self):
        self.uses.clear()
        sp.usage_save({"prints": [], "active": {}, "last": {}, "done": []})
        sp.HISTORY_FILE.unlink(missing_ok=True)

    def seed(self, *rows):
        sp.usage_save({"prints": [{"id": "p1", "state": "pending", "origin": sp.origin_tag(SERVER), "time": 1.0,
                                   "name": "cube", "rows": list(rows)}], "active": {}, "last": {}, "done": []})

    def rows(self):
        return [(r["slot"], r["spool"], r["state"], r["label"]) for e in sp.usage_load()["prints"] for r in e["rows"]]

    def history(self):
        return [[(r["spool"], r["grams"], r["label"], r["cost"]) for r in e["rows"]] for e in sp.hist_load()]

    def test_automatic_booking_never_names_one_of_two_spools(self):
        for sid in (19, "19", 19.0):
            for first in (0, 1):
                stock = [ALPHA, dict(BETA, id=sid)]
                self.catalogue = stock[::-1] if first else stock
                with self.subTest(alias=repr(sid), first=self.catalogue[0]["filament"]["name"]):
                    self.reset()
                    self.finish()
                    self.assertEqual(self.uses, [])
                    self.assertEqual(self.rows(), [(1, None, "open", "")])
                    self.assertEqual(self.history(), [])

    def test_a_manual_pick_of_a_repeated_id_books_nothing_and_the_next_clean_read_books_it(self):
        for stock in ([ALPHA, BETA], [BETA, ALPHA]):
            with self.subTest(first=stock[0]["filament"]["name"]):
                self.catalogue = stock
                self.seed(row(1))
                notice = sp.usage_book("p1", [{"slot": 1, "spool": 19, "grams": 5}])
                self.assertEqual(notice, sp.tr(NOT_FINISHED))
                self.assertEqual((self.uses, self.rows(), self.history()), ([], [(1, None, "open", "")], []))
                self.catalogue = [ALPHA]   # the next read is whole: the same click now books that spool
                self.assertEqual(sp.usage_book("p1", [{"slot": 1, "spool": 19, "grams": 5}]), "")
                self.assertEqual(self.uses, [(19, 5.0)])
                self.assertEqual(self.history(), [[(19, 5.0, "V Alpha", 0.1)]])
                self.reset()

    def test_a_tray_matched_only_when_the_catalogue_came_back_cannot_pick_a_repeat(self):
        self.seed(row(1, tray={"spool_id": 19}))
        for stock in ([ALPHA, BETA], [BETA, ALPHA]):
            self.catalogue = stock
            self.assertEqual(sp.usage_book("p1", None), sp.tr(NOT_FINISHED))
            self.assertEqual((self.uses, self.rows()), ([], [(1, None, "open", "")]))
        self.catalogue = [ALPHA]
        self.assertEqual(sp.usage_book("p1", None), "")
        self.assertEqual((self.uses, self.history()), ([(19, 5.0)], [[(19, 5.0, "V Alpha", 0.1)]]))

    def test_a_recorded_id_without_a_catalogue_is_not_a_repeat(self):
        self.seed(row(1, 19, label="V Alpha"))
        self.catalogue = None
        self.assertEqual(sp.usage_book("p1", None), "")
        self.assertEqual((self.uses, self.rows()), ([(19, 5.0)], [(1, 19, "booked", "V Alpha")]))

    def test_each_slot_is_judged_alone_and_zero_grams_still_confirm(self):
        self.catalogue = [ALPHA, BETA, OTHER]
        self.seed(row(1, 19), row(2, 7), row(3, 19, grams=0.04), row(4))
        notice = sp.usage_book("p1", [{"slot": 4, "spool": 19, "grams": 2}])
        self.assertEqual(notice, f"{sp.tr(NOT_FINISHED)} {sp.tr(NOT_FINISHED)}")   # slots 1 and 4
        self.assertEqual(self.uses, [(7, 5.0)])
        self.assertEqual([r[:3] for r in self.rows()], [(1, 19, "open"), (2, 7, "booked"), (3, 19, "booked"), (4, None, "open")])
        self.assertEqual(self.history(), [[(7, 5.0, "V Other", 0.15)]])

    def test_an_archived_copy_is_no_repeat_and_never_the_label(self):
        old = dict(BETA, archived=True)
        for stock in ([old, ALPHA], [ALPHA, old]):
            with self.subTest(first=stock[0]["filament"]["name"]):
                self.catalogue = None
                with (mock.patch.object(sp._sources, "load_spools", return_value={"ok": True, "spools": stock}),
                      mock.patch.object(sp, "plate_spools", REAL_PLATE_SPOOLS),
                      mock.patch.dict(sp._spool_cache, url="", time=0.0, spools=[])):
                    self.finish()
                    self.assertEqual(self.uses, [(19, 12.3)])
                    self.assertEqual(self.history()[-1], [(19, 12.3, "V Alpha", 0.246)])
                self.reset()

    def test_other_repeats_and_float_equivalent_single_ids_do_not_block(self):
        self.catalogue = [OTHER, ALPHA, OTHER]
        self.seed(row(1, 19))
        self.assertEqual(sp.usage_book("p1", None), "")
        self.assertEqual(self.uses, [(19, 5.0)])
        self.reset()
        self.catalogue = [spool(19.0, "Alpha", 20)]
        self.seed(row(1))
        self.assertEqual(sp.usage_book("p1", [{"slot": 1, "spool": 19, "grams": 5}]), "")
        self.assertEqual(self.uses, [(19, 5.0)])


if __name__ == "__main__":
    unittest.main()
