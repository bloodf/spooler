"""Spools > Update weight > Grams used (action "use") with a cached catalogue that repeats a spool id.

The card writes through _spool_write -> _rfid.spoolman_use (Spoolman's PUT) -> _note_use (the spool's history, which
Stats reads). Two active rows for one id must not decide the cost, the confirmation text or the history by their order,
and a spool that changes or repeats while the PUT is in flight must not change what was booked."""
import copy
import tempfile
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, _ = load()
NOT_FINISHED = "Spooler could not finish that. Check the spool in Spoolman."
SERVER = "https://stock.invalid"


def spool(sid, name, price, **more):
    return {"id": sid, "price": price, "initial_weight": 1000, "remaining_weight": 800, "location": "",
            "filament": {"name": name, "material": "PLA", "color_hex": "FF0000", "vendor": {"name": "V"}}, **more}


ALPHA, BETA = spool(19, "Alpha", 20), spool(19, "Beta", 60)
OTHER = spool(7, "Other", 30)
USE = {"action": "use", "id": 19, "grams": 50}


class CardUse(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.settings = {"spoolman_url": SERVER, "spool_source": "spoolman"}
        self.calls = []       # every request that would reach Spoolman: (method, path, body)
        self.during = None    # runs while a PUT is in flight, before Spoolman answers
        self.answer = None
        for key, value in (("USAGE_FILE", root / "usage.json"), ("HISTORY_FILE", root / "history.json"),
                           ("get_settings", lambda: self.settings)):
            self.enterContext(mock.patch.object(sp, key, value))
        self.enterContext(mock.patch.object(sp._sources, "_spoolman_open", self.spoolman))
        self.enterContext(mock.patch.dict(sp._spool_cache, {"url": "", "time": 0.0, "spools": []}))
        sp.current_origin()   # pins the source of the settings; a move would drop the cache

    def spoolman(self, base, path, method="GET", body=None):
        self.calls.append((method, path, body))
        if method == "PUT" and self.during:
            self.during()
        if isinstance(self.answer, Exception):
            raise self.answer
        return {}

    def cache(self, *spools, url=SERVER):
        sp._spool_cache.update(url=url, time=1e9, spools=list(spools))

    def use(self, **more):
        return sp.spool_action({**USE, **more})

    def puts(self):
        return [c for c in self.calls if c[0] == "PUT"]

    def reset(self):
        """A clean history: the file and its last good copy."""
        for path in (sp.HISTORY_FILE, sp.HISTORY_FILE.with_name(sp.HISTORY_FILE.name + ".bak")):
            path.unlink(missing_ok=True)

    def history(self):
        return [[(r["spool"], r["grams"], r["label"], r["cost"]) for r in e["rows"]] for e in sp.hist_load()]

    # --- reachable: the card has no check of its own, the cache is read as it stands -------------------------------

    def test_a_repeated_id_in_the_cache_books_nothing_in_either_order(self):
        for stock in ([ALPHA, BETA], [BETA, ALPHA]):
            with self.subTest(first=stock[0]["filament"]["name"]):
                self.calls.clear()
                self.cache(*stock)
                result = self.use()
                self.assertEqual(result, {"ok": False, "text": sp.tr(NOT_FINISHED)})
                self.assertEqual(self.calls, [], "no PUT and no new read of Spoolman")
                self.assertEqual(self.history(), [])
                self.assertEqual(sp._spool_cache["spools"], list(stock), "the cache is left as it was")

    def test_the_same_id_written_another_way_is_the_same_spool(self):
        for alias in ("19", 19.0):
            with self.subTest(alias=repr(alias)):
                self.calls.clear()
                self.cache(ALPHA, dict(BETA, id=alias))
                self.assertEqual(self.use(), {"ok": False, "text": sp.tr(NOT_FINISHED)})
                self.assertEqual((self.calls, self.history()), ([], []))

    def test_the_refusal_is_the_same_whatever_the_amount_and_asks_nothing_of_the_list(self):
        self.cache(BETA, ALPHA)
        for grams in ("12,5", 0.5, 1500):
            self.assertEqual(self.use(grams=grams)["text"], sp.tr(NOT_FINISHED))
        self.assertEqual(self.calls, [])

    # --- the clean case keeps booking, naming and pricing the one spool ---------------------------------------------

    def test_one_spool_is_booked_named_and_priced_once(self):
        self.cache(OTHER, ALPHA)
        result = self.use()
        self.assertEqual(result, {"ok": True, "text": "Used 50.0 g of spool V Alpha."})
        self.assertEqual(self.calls, [("PUT", "spool/19/use", {"use_weight": 50.0})])
        self.assertEqual(self.history(), [[(19, 50.0, "V Alpha", 1.0)]])
        entry = sp.hist_load()[0]
        self.assertEqual(entry["origin"], sp.origin_tag(SERVER))

    def test_a_repeat_of_another_id_or_an_archived_copy_does_not_stop_this_spool(self):
        self.cache(ALPHA, OTHER, dict(OTHER, filament=dict(OTHER["filament"], name="Twin")))
        self.assertTrue(self.use()["ok"])
        self.assertEqual(self.history(), [[(19, 50.0, "V Alpha", 1.0)]])
        for stock in ([dict(BETA, archived=True), ALPHA], [ALPHA, dict(BETA, archived=True)]):
            self.calls.clear()
            self.reset()
            self.cache(*stock)
            self.assertEqual(self.use()["text"], "Used 50.0 g of spool V Alpha.")
            self.assertEqual(self.history(), [[(19, 50.0, "V Alpha", 1.0)]])
            self.assertEqual(len(self.puts()), 1)

    def test_a_missing_catalogue_still_books_grams_without_a_name_or_cost(self):
        for stock in ([], None, [OTHER]):
            with self.subTest(stock=stock):
                self.calls.clear()
                self.reset()
                sp._spool_cache.update(url=SERVER, time=1e9, spools=stock)
                result = self.use()
                self.assertEqual(result, {"ok": True, "text": "Used 50.0 g of spool (no name)."})
                self.assertEqual(len(self.puts()), 1)
                self.assertEqual(self.history(), [[(19, 50.0, "", None)]])

    def test_an_archived_only_spool_is_not_in_the_catalogue(self):
        self.cache(dict(ALPHA, archived=True))
        self.assertEqual(self.use()["text"], "Used 50.0 g of spool (no name).")
        self.assertEqual(self.history(), [[(19, 50.0, "", None)]])

    def test_a_stale_page_is_still_refused_before_anything(self):
        self.cache(ALPHA)
        gen = sp.current_origin()[1]
        result = self.use(origin=gen + 1)
        self.assertFalse(result["ok"])
        self.assertEqual((self.calls, self.history()), ([], []))

    def test_a_failed_put_leaves_no_history(self):
        self.cache(ALPHA)
        self.answer = urllib.error.URLError(ConnectionRefusedError())
        result = self.use()
        self.assertFalse(result["ok"])
        self.assertNotIn("before you try again", result["text"])
        self.answer = urllib.error.URLError(TimeoutError("timed out"))
        lost = self.use()
        self.assertIn("Check the spool in Spoolman before you try again", lost["text"])
        self.assertEqual(self.history(), [])

    def test_the_other_actions_do_not_look_at_a_repeat(self):
        self.cache(ALPHA, BETA)
        for data, call in (({"action": "weigh", "id": 19, "grams": 700}, ("PUT", "spool/19/measure", {"weight": 700.0})),
                           ({"action": "remaining", "id": 19, "grams": 300}, ("PATCH", "spool/19", {"remaining_weight": 300.0})),
                           ({"action": "comment", "id": 19, "comment": "x"}, ("PATCH", "spool/19", {"comment": "x"})),
                           ({"action": "archive", "id": 19}, ("PATCH", "spool/19", {"archived": True}))):
            with self.subTest(action=data["action"]):
                self.calls.clear()
                self.assertTrue(sp.spool_action(data)["ok"])
                self.assertEqual(self.calls, [call])

    # --- the spool changes or repeats while the PUT is in flight ----------------------------------------------------

    def settle(self, result, text="Used 50.0 g of spool V Alpha.", cost=1.0):
        """Booked once, named and priced as the one valid spool the click started with, however the cache moved."""
        self.assertEqual(result, {"ok": True, "text": text})
        self.assertEqual(len(self.puts()), 1, self.calls)
        self.assertEqual([c for c in self.calls if c[0] != "PUT"], [], "no new read of Spoolman")
        self.assertEqual(self.history(), [[(19, 50.0, "V Alpha", cost)]])

    def test_a_list_read_that_repeats_the_id_during_the_put_changes_nothing(self):
        self.cache(ALPHA)
        for late in ([BETA, ALPHA], [ALPHA, BETA]):
            with self.subTest(first=late[0]["filament"]["name"]):
                self.calls.clear()
                self.reset()
                self.cache(ALPHA)
                self.during = lambda: self.cache(*late)
                self.settle(self.use())

    def test_a_list_read_that_swaps_the_record_during_the_put_changes_nothing(self):
        self.cache(ALPHA)
        self.during = lambda: self.cache(BETA)   # same id, other name and price
        self.settle(self.use())

    def test_a_record_edited_in_place_during_the_put_changes_nothing(self):
        mine = copy.deepcopy(ALPHA)
        self.cache(mine)

        def edit():
            mine["price"] = 60
            mine["filament"]["name"] = "Beta"
        self.during = edit
        self.settle(self.use())

    def test_a_record_that_leaves_the_cache_during_the_put_is_still_the_one_booked(self):
        self.cache(ALPHA)
        self.during = lambda: self.cache(OTHER)
        self.settle(self.use())

    def test_a_catalogue_that_appears_during_the_put_is_not_the_one_the_click_started_with(self):
        self.cache(OTHER)   # spool 19 unknown at the start: grams only, whatever arrives next
        self.during = lambda: self.cache(BETA, ALPHA)
        result = self.use()
        self.assertEqual(result, {"ok": True, "text": "Used 50.0 g of spool (no name)."})
        self.assertEqual(len(self.puts()), 1)
        self.assertEqual(self.history(), [[(19, 50.0, "", None)]])

    def test_a_spool_not_in_the_catalogue_is_named_without_a_second_read_of_the_cache(self):
        self.cache(OTHER)
        with mock.patch.object(sp._rfid, "spool_word", wraps=sp._rfid.spool_word) as word:
            self.assertEqual(self.use()["text"], "Used 50.0 g of spool (no name).")
        self.assertEqual(word.call_count, 1)
        self.assertIsNotNone(word.call_args.args[1], "an empty record, so spool_word does not read the cache again")

    def test_a_history_file_that_cannot_be_written_is_said_and_not_booked_again(self):
        self.cache(ALPHA)
        self.during = lambda: self.cache(BETA, ALPHA)
        with mock.patch.object(sp._stats, "hist_note", side_effect=OSError("disk")):
            result = self.use()
        self.assertTrue(result["ok"])
        self.assertIn(sp.tr("Spoolman has the change, but Spooler could not update its history file."), result["text"])
        self.assertEqual(len(self.puts()), 1)

    # --- _note_use on its own: a repeat in the cache never prices a row --------------------------------------------

    def test_note_use_alone_never_prices_from_a_repeat(self):
        for stock in ([ALPHA, BETA], [BETA, ALPHA]):
            with self.subTest(first=stock[0]["filament"]["name"]):
                self.reset()
                self.cache(*stock)
                self.assertEqual(sp._note_use(19, 50.0), "")
                self.assertEqual(self.history(), [[(19, 50.0, "", None)]])
        self.reset()
        self.cache(OTHER, ALPHA)
        sp._note_use(19, 50.0)
        self.assertEqual(self.history(), [[(19, 50.0, "V Alpha", 1.0)]])


if __name__ == "__main__":
    unittest.main()
