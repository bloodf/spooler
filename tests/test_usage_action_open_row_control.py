"""Control (no product change expected): a pick edited on the page loses its valid choice and arrives as
{slot: 1, grams: null} next to another row with a positive weight. Slot 1 keeps its saved tray.spool_id and stays
open with nothing sent; slot 2 is booked once. Driven through stats.usage_action, the page's own entry point."""
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, _ = load()
SERVER = "https://stock.invalid"


def spool(sid, name, price):
    return {"id": sid, "price": price, "initial_weight": 1000, "remaining_weight": 800, "location": "",
            "filament": {"name": name, "material": "PLA", "color_hex": "FF0000", "vendor": {"name": "V"}}}


class OpenRowControl(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.settings = {"spoolman_url": SERVER, "spool_source": "spoolman", "book_usage": "ask"}
        self.catalogue = [spool(19, "Alpha", 20), spool(7, "Other", 30)]
        self.uses = []
        for key, value in (("USAGE_FILE", root / "usage.json"), ("HISTORY_FILE", root / "history.json"),
                           ("get_settings", lambda: self.settings), ("plate_spools", lambda url: self.catalogue),
                           ("spoolman_use", lambda sid, grams: self.uses.append((sid, grams)))):
            self.enterContext(mock.patch.object(sp, key, value))
        self.enterContext(mock.patch.object(sp._printers, "printers_cfg", return_value=[]))
        sp.current_origin()
        rows = [{"slot": 1, "state": "open", "spool": None, "grams": 5.0, "label": "", "error": "", "tray": {"spool_id": 19}},
                {"slot": 2, "state": "open", "spool": 7, "grams": 4.0, "label": "", "error": ""}]
        sp.usage_save({"prints": [{"id": "p1", "state": "pending", "origin": sp.origin_tag(SERVER), "time": 1.0,
                                   "name": "cube", "rows": rows}], "active": {}, "last": {}, "done": []})

    def check(self, pick):
        result = sp.usage_action({"type": "usage_book", "run": "p1", "rows": [pick, {"slot": 2, "spool": 7, "grams": 6}]})
        rows = {r["slot"]: r for e in result["prints"] for r in e["rows"]}
        self.assertEqual((rows[1]["state"], rows[1]["spool"], rows[1]["grams"]), ("open", None, 5.0))
        self.assertEqual((rows[2]["state"], rows[2]["spool"], rows[2]["grams"]), ("booked", 7, 6.0))
        self.assertEqual(self.uses, [(7, 6.0)])
        again = sp.usage_action({"type": "usage_book", "run": "p1", "rows": [pick]})   # a repeated click
        self.assertEqual(self.uses, [(7, 6.0)], "the booked row is not sent twice")
        self.assertEqual({r["slot"]: r["state"] for e in again["prints"] for r in e["rows"]}, {1: "open", 2: "booked"})
        self.assertEqual([[(r["spool"], r["grams"]) for r in e["rows"]] for e in sp.hist_load()], [[(7, 6.0)]])

    def test_a_null_weight_beside_a_positive_row_leaves_it_open_and_books_the_other_once(self):
        self.check({"slot": 1, "grams": None})

    def test_the_same_with_the_lost_spool_choice_sent_as_null(self):
        self.check({"slot": 1, "spool": None, "grams": None})


if __name__ == "__main__":
    unittest.main()
