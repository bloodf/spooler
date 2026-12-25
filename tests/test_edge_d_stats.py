"""Lane d: stats edges: zero and negative durations, a clock set back, prices and weights of zero, the
history file unreadable, the year start, and the usage actions' failure notices."""

import json
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()

DAY = 86400


class Base(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.settings = {"stats": {"on": True, "cur": "gbp"}, "spoolman_url": "", "low_stock_grams": 100}
        for name, value in (("HISTORY_FILE", Path(self.dir.name) / "history.json"),
                            ("get_settings", lambda: self.settings)):
            patcher = mock.patch.object(sp, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def save(self, entries):
        sp.HISTORY_FILE.write_text(json.dumps(entries), encoding="utf-8")


class Rates(unittest.TestCase):
    def test_empty_and_future_history_never_divide_by_zero(self):
        now = 1_800_000_000.0
        self.assertEqual(sp.weekly_rates([], now), {})
        # a clock set back: an entry "from the future" still counts over at least one week
        future = [{"time": now + 3 * DAY, "rows": [{"spool": 1, "grams": 70.0}]}]
        self.assertEqual(sp.weekly_rates(future, now), {1: 70.0})
        same = [{"time": now, "rows": [{"spool": 1, "grams": 10.0}]}]
        self.assertEqual(sp.weekly_rates(same, now), {1: 10.0})

    def test_old_history_uses_four_weeks(self):
        now = 1_800_000_000.0
        hist = [{"time": now - 100 * DAY, "rows": [{"spool": 1, "grams": 999.0}]},
                {"time": now - DAY, "rows": [{"spool": 1, "grams": 40.0}]}]
        self.assertEqual(sp.weekly_rates(hist, now), {1: 10.0})

    def test_cost_zero_or_missing_weight(self):
        self.assertIsNone(sp._cost({"price": 20, "initial_weight": 0}, 10))
        self.assertIsNone(sp._cost({"price": 20, "filament": {"weight": -5}}, 10))
        self.assertIsNone(sp._cost({"price": "20", "filament": {"weight": 1000}}, 10))
        self.assertEqual(sp._cost({"filament": {"price": 20, "weight": 1000}}, 10), 0.2)

    def test_year_start_is_local_midnight_on_january_first(self):
        now = time.mktime((2026, 7, 15, 12, 0, 0, 0, 0, -1))
        start = time.localtime(sp.period_start("year", now))
        self.assertEqual((start.tm_year, start.tm_mon, start.tm_mday, start.tm_hour), (2026, 1, 1, 0))
        self.assertEqual(sp.period_start("all", now), 0.0)
        self.assertEqual(sp.period_start("bogus", now), now - 30 * DAY)


class History(Base):
    def test_unreadable_file(self):
        sp.HISTORY_FILE.mkdir()
        self.assertEqual(sp.hist_load(), [])

    def test_corrupt_file_kept_aside(self):
        sp.HISTORY_FILE.write_text("[{", encoding="utf-8")
        self.assertEqual(sp.hist_load(), [])
        self.assertTrue(sp.HISTORY_FILE.with_name("history.json.bad").exists())

    def test_not_a_list_and_odd_rows(self):
        sp.HISTORY_FILE.write_text("{}", encoding="utf-8")
        self.assertEqual(sp.hist_load(), [])
        self.save(["x", {"rows": "x"}, {"time": 5, "rows": [{"spool": 1, "grams": "2"}, {"grams": 3},
                                                            {"spool": 2, "grams": 1, "ws": 0.1}]}])
        hist = sp.hist_load()
        self.assertEqual(len(hist), 1)
        self.assertEqual(hist[0]["rows"], [{"label": "", "colour": "", "spool": 2, "grams": 1}])

    def test_note_unbooked_rows_of_a_new_print_writes_nothing(self):
        sp.hist_note({"id": "x", "rows": [{"spool": 1, "grams": 0, "state": "booked"},
                                          {"spool": 2, "grams": 5, "state": "open"}]}, {})
        self.assertFalse(sp.HISTORY_FILE.exists())

    def test_booking_keeps_entries_the_stats_filter_hides(self):
        """SPL-028: a booking writes back the history as read, not the Stats tab's cleaned view."""
        odd = [{"id": "a", "rows": [{"spool": 1, "grams": "12.5"}]},
               {"id": "b", "time": "2026-01-01", "rows": [{"spool": 2, "grams": 3.0, "ws": 0.1}]},
               {"id": "c", "note": "no rows"}]
        self.save(odd)
        sp.hist_note({"id": "new", "time": 5, "rows": [{"spool": 3, "grams": 2.0, "state": "booked"}]}, {})
        hist = json.loads(sp.HISTORY_FILE.read_text(encoding="utf-8"))
        self.assertEqual([e for e in hist if e["id"] != "new"], odd)
        self.assertEqual([e["id"] for e in sp.hist_load()], ["a", "b", "new"])

    def test_note_drops_a_print_undone(self):
        self.save([{"id": "x", "time": 1, "rows": [{"spool": 1, "grams": 5}]}])
        sp.hist_note({"id": "x", "rows": [{"spool": 1, "grams": 5, "state": "undone"}]}, {})
        self.assertEqual(sp.hist_load(), [])


class Currency(Base):
    def test_unreadable_currency_is_eur_and_cached(self):
        with mock.patch.dict(sp._cur, {"url": "", "code": "", "time": 0.0}), \
                mock.patch.object(sp, "_spoolman_open", side_effect=OSError("down")) as read:
            self.assertEqual(sp.spoolman_currency("http://a"), "EUR")
            self.assertEqual(sp.spoolman_currency("http://a"), "EUR")
        self.assertEqual(read.call_count, 1)

    def test_a_failed_read_is_retried_after_one_interval_and_keeps_the_last_good_code(self):
        """SPL-031"""
        clock = [1000.0]
        with mock.patch.dict(sp._cur, {"url": "", "code": "", "time": 0.0}), \
                mock.patch.object(sp._stats.time, "monotonic", lambda: clock[0]):
            with mock.patch.object(sp, "_spoolman_open", return_value={"value": '"USD"'}):
                self.assertEqual(sp.spoolman_currency("http://a"), "USD")
            clock[0] += sp.CACHE_SECS * 5 + 1
            with mock.patch.object(sp, "_spoolman_open", side_effect=OSError("down")):
                self.assertEqual(sp.spoolman_currency("http://a"), "USD", "the last good code, not EUR")
            clock[0] += sp.CACHE_SECS + 1
            with mock.patch.object(sp, "_spoolman_open", return_value={"value": '"BRL"'}) as read:
                self.assertEqual(sp.spoolman_currency("http://a"), "BRL")
            read.assert_called_once()

    def test_json_quoted_currency(self):
        with mock.patch.dict(sp._cur, {"url": "", "code": "", "time": 0.0}), \
                mock.patch.object(sp, "_spoolman_open", return_value={"value": '"usd"'}):
            self.assertEqual(sp.spoolman_currency("http://b"), "USD")

    def test_stats_currency(self):
        self.settings = {"stats": {"cur": "spoolman"}, "spoolman_url": ""}
        self.assertEqual(sp.stats_currency(), "EUR")

    def test_cached_currency_is_empty_until_a_good_read_of_that_address(self):
        """#233: Edit spool and Settings showed EUR before Spoolman's SEK was read."""
        self.settings = {"stats": {"cur": "spoolman"}, "spoolman_url": "http://a/"}
        with mock.patch.dict(sp._cur, {"url": "", "code": "", "time": 0.0, "ok": True, "good": None}):
            self.assertEqual(sp.cached_currency(), "", "cold cache")
            with mock.patch.object(sp, "_spoolman_open", side_effect=OSError("down")):
                sp.spoolman_currency("http://a")
            self.assertEqual(sp._cur["code"], "EUR")
            self.assertEqual(sp.cached_currency(), "", "an error with no good read before is not EUR")
            sp._cur["time"] = float("-inf")   # expired, whatever the machine's uptime (monotonic() starts near 0 on a fresh CI runner)
            with mock.patch.object(sp, "_spoolman_open", return_value={"value": '"SEK"'}):
                sp.spoolman_currency("http://a")
            self.assertEqual(sp.cached_currency(), "SEK")
            self.assertEqual(sp.cached_currency("http://a"), "SEK")
            self.assertEqual(sp.cached_currency("http://b"), "", "another server's currency")
            self.settings["spoolman_url"] = ""
            self.assertEqual(sp.cached_currency(), "", "no address")

    def test_resolved_currency(self):
        self.settings = {"stats": {"cur": "spoolman"}, "spoolman_url": "http://a"}
        with mock.patch.dict(sp._cur, {"url": "", "code": "", "time": 0.0, "ok": True, "good": None}):
            with mock.patch.object(sp, "_spoolman_open", side_effect=OSError("down")):
                self.assertEqual(sp.resolved_currency(), "", "cold cache and setting/currency failing")
            sp._cur["time"] = float("-inf")   # expired, whatever the machine's uptime (monotonic() starts near 0 on a fresh CI runner)
            with mock.patch.object(sp, "_spoolman_open", return_value={"value": '"SEK"'}):
                self.assertEqual(sp.resolved_currency(), "SEK")
            self.settings["stats"] = {"cur": "usd"}
            with mock.patch.object(sp, "_spoolman_open") as read:
                self.assertEqual(sp.resolved_currency(), "USD", "Settings overrides Spoolman")
            read.assert_not_called()
        self.settings = {"stats": {"cur": "spoolman"}, "spoolman_url": ""}
        self.assertEqual(sp.resolved_currency(), "")

    def test_settings_boot_currency(self):
        self.settings = {"stats": {"cur": "spoolman"}, "spoolman_url": "http://a"}
        with mock.patch.dict(sp._cur, {"url": "", "code": "", "time": 0.0, "ok": True, "good": None}):
            self.assertEqual(sp.settings_boot("http://a", 100)["cur_code"], "", "cold cache: never a made-up EUR")
            with mock.patch.object(sp, "_spoolman_open", return_value={"value": '"SEK"'}):
                sp.spoolman_currency("http://a")
            self.assertEqual(sp.settings_boot("http://a", 100)["cur_code"], "SEK")
            self.assertEqual(sp.settings_boot("http://b", 100)["cur_code"], "")

    def test_editor_data_carries_the_price_currency(self):
        with mock.patch.object(sp, "spoolman_call", return_value=None):
            for cfg, answer, code in (({"cur": "spoolman"}, {"value": '"SEK"'}, "SEK"), ({"cur": "usd"}, None, "USD"),
                                      ({"cur": "spoolman"}, OSError("down"), "")):
                self.settings = {"stats": cfg, "spoolman_url": "http://a"}
                with mock.patch.dict(sp._cur, {"url": "", "code": "", "time": 0.0, "ok": True, "good": None}), \
                        mock.patch.object(sp, "_spoolman_open", **({"side_effect": answer} if isinstance(answer, Exception)
                                                                   else {"return_value": answer})):
                    self.assertEqual(sp.editor_data(None)["cur_code"], code)


class StatsData(Base):
    def test_shelf_with_zero_weights_and_no_price(self):
        self.settings["spoolman_url"] = "http://pi"
        now = time.time()
        self.save([{"id": "a", "time": now - DAY, "name": "x", "printer": "", "result": "failed",
                    "rows": [{"spool": 1, "grams": 70.0, "cost": 1.0, "ws": 0.0, "wp": 0.0}]}])
        spools = [{"id": 1, "remaining_weight": 50, "initial_weight": 0, "filament": {"material": ""}},
                  {"id": 2, "remaining_weight": "x"}, {"id": 3, "remaining_weight": 10, "archived": True},
                  {"id": 4, "remaining_weight": 500, "price": 10, "initial_weight": 1000, "filament": {"material": "PLA"}}]
        with mock.patch.object(sp, "plate_spools", return_value=spools), mock.patch.object(sp, "spoolman_currency", return_value="EUR"):
            data = sp.stats_data("30")
        self.assertEqual(data["shelf"]["unpriced"], 1)
        self.assertEqual(data["shelf"]["value"], 5.0)
        self.assertEqual(data["soon"][0]["pct"], None)
        self.assertEqual(data["worst"], [])           # 0 g of waste is not "most wasteful"
        self.assertEqual(data["failed"], {"prints": 1, "g": 70.0, "cost": 1.0})
        self.assertEqual(data["waste"]["prints"], 1)

    def test_waste_rows_without_cost(self):
        self.save([{"id": "a", "time": time.time(), "name": "x", "printer": "", "result": "",
                    "rows": [{"spool": 1, "grams": 10.0, "ws": 0.5, "wp": 0.1}]}])
        data = sp.stats_data("30")
        self.assertEqual((data["waste"]["support"], data["waste"]["cost"]), (5.0, 0.0))
        self.assertEqual(data["worst"][0]["kind"], "support")

    def test_spool_detail_rate_and_weeks(self):
        self.settings.update(spoolman_url="http://pi", stats={"cur": "spoolman"})
        self.save([{"id": "a", "time": time.time() - DAY, "name": "x", "printer": "", "result": "",
                    "rows": [{"spool": 1, "grams": 20.0, "cost": 0.5}]}])
        with mock.patch.object(sp, "plate_spools", return_value=[{"id": 1, "remaining_weight": 100}]), \
                mock.patch.object(sp, "spoolman_currency", return_value="CHF"), \
                mock.patch.object(sp, "spool_presets", return_value=[{"name": "P", "where": 1}]):
            data = sp.spool_detail("1", send={"Q"})
        self.assertEqual((data["rate"], data["weeks"], data["cost"], data["sign"]), (20.0, 5.0, 0.5, "CHF "))
        self.assertEqual(data["presets"], [{"name": "P", "send": False}])
        self.assertEqual(sp.spool_detail("x")["prints"], [])


class Export(Base):
    def test_unwritable_folder(self):
        (Path(self.dir.name) / "exports").write_text("a file in the way", encoding="utf-8")
        with mock.patch.object(sp, "DATA_DIR", Path(self.dir.name)):
            result = sp.export_history("all")
        self.assertFalse(result["ok"])

    def test_calibration_rows_have_no_waste_and_formulas_are_quoted(self):
        self.save([{"id": "a", "time": time.time(), "name": "=HYPERLINK(1)", "printer": "", "result": "", "pct": 50,
                    "rows": [{"spool": 1, "grams": 10.0, "ws": 0.5, "wp": 0.1, "cost": 1}]},
                   {"id": "b", "time": time.time(), "name": "Flow rate test", "printer": "", "result": "",
                    "rows": [{"spool": 1, "grams": 10.0, "ws": 0.5, "wp": 0.1}]}])
        with mock.patch.object(sp, "DATA_DIR", Path(self.dir.name)), mock.patch.object(sp, "open_url"):
            result = sp.export_history("all")
        text = Path(result["path"]).read_text(encoding="utf-8-sig").splitlines()
        self.assertIn("'=HYPERLINK(1)", text[1])
        self.assertTrue(text[1].endswith(",5.0,1.0,"))
        self.assertTrue(text[2].endswith(",,,yes"))


class Actions(Base):
    def test_usage_mode_saved_and_bad_mode_is_ask(self):
        saved = []
        with mock.patch.object(sp, "update_settings", saved.append), mock.patch.object(sp, "_local_sync"), \
                mock.patch.object(sp, "usage_state", return_value={}):
            sp.usage_action({"type": "usage_mode", "mode": "weird"})
        self.assertEqual(saved, [{"book_usage": "ask"}])

    def test_booking_state_unwritable_and_not_sent(self):
        with mock.patch.object(sp, "usage_state", return_value={}), mock.patch.object(sp, "stale_list", return_value=False):
            with mock.patch.object(sp, "usage_undo", side_effect=OSError("disk full")):
                self.assertIn("could not save", sp.usage_action({"type": "usage_undo", "run": "r"})["notice"])
            with mock.patch.object(sp, "usage_book", side_effect=sp.NotSent("not sent")):
                self.assertEqual(sp.usage_action({"type": "usage_book", "run": "r"})["notice"], "not sent")

    def test_any_failure_still_answers_the_page(self):
        """SPL-029: an error of any other type is logged and answered with a notice."""
        with mock.patch.object(sp, "usage_state", return_value={}), \
                mock.patch.object(sp, "usage_undo", side_effect=AttributeError("'str' object has no attribute 'get'")), \
                self.assertLogs(sp.log, "ERROR"):
            out = sp.usage_action({"type": "usage_undo", "run": "r"})
        self.assertEqual((out["notice"], out["tone"]), (sp.tr("Spooler could not finish that. Check the spool in Spoolman."), "error"))

    def test_odd_prints_and_rows_in_usage_json_are_left_out(self):
        with mock.patch.object(sp._netprinters, "USAGE_FILE", Path(self.dir.name) / "usage.json"):
            sp._netprinters.USAGE_FILE.write_text(json.dumps({"prints": [
                "oops", None, {"id": 5, "state": "pending", "rows": []}, {"id": "x", "rows": "no"},
                {"id": "r", "state": "pending", "rows": ["bad", {"slot": 1}, {"slot": 2, "state": "open", "grams": 3}]}]}))
            prints = sp.usage_load()["prints"]
        # Not a print: left out. A print with no usable id, state or rows still counts (pending before 0.30).
        self.assertEqual([(e["id"], e["state"], e["rows"]) for e in prints],
                         [("kept-2", "pending", []), ("x", "pending", []),
                          ("r", "pending", [{"slot": 2, "state": "open", "grams": 3}])])

    def test_a_lone_surrogate_is_written_escaped_and_no_temp_file_is_left(self):
        path = Path(self.dir.name) / "usage.json"
        sp._write_json(path, {"prints": [{"name": "\ud83d"}]}, keep=True)
        self.assertEqual(json.loads(path.read_text(encoding="utf-8")), {"prints": [{"name": "\ud83d"}]})
        self.assertEqual(sorted(p.name for p in Path(self.dir.name).iterdir()), ["usage.json", "usage.json.bak"])

    def test_resolve_bad_outcome_and_missing_row(self):
        self.assertEqual(sp.usage_resolve("r", 1, "maybe"), "")
        with mock.patch.object(sp, "usage_load", return_value={"prints": [{"id": "r", "rows": [{"slot": 2, "state": "unknown"}]}]}):
            self.assertEqual(sp.usage_resolve("r", 1, "applied"), "")
            self.assertEqual(sp.usage_resolve("other", 1, "applied"), "")


if __name__ == "__main__":
    unittest.main()
