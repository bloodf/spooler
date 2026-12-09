"""Lane d: suspected bugs in core, stats, editor, spoolman_sync and live_updates, each pinned by a test."""

import json
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()


class TempSettings(unittest.TestCase):
    """SETTINGS_FILE in a temporary folder, the old-location file absent."""

    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        folder = Path(self.dir.name)
        for name, value in (("SETTINGS_FILE", folder / "spooler_settings.json"), ("OLD_SETTINGS", folder / "old.json")):
            patcher = mock.patch.object(sp, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        sp._denied_reads.clear()

    def write(self, text: str, encoding: str = "utf-8"):
        sp.SETTINGS_FILE.write_text(text, encoding=encoding)


class DryingInfinity(unittest.TestCase):
    def test_infinite_days_are_capped_not_a_crash(self):
        # json.loads takes Infinity and 1e999; the page may send "inf" as text.
        table = sp.parse_drying(json.loads('{"PLA": Infinity, "PETG": 1e999, "TPU": "inf", "PA": -Infinity}'))
        self.assertEqual(table, {"PLA": sp.DRYING_MAX_DAYS, "PETG": sp.DRYING_MAX_DAYS, "TPU": sp.DRYING_MAX_DAYS, "PA": 0})

    def test_nan_days_are_zero(self):
        self.assertEqual(sp.parse_drying({"PLA": "nan"}), {"PLA": 0})


class LowStockHugeInt(TempSettings):
    def test_hand_edited_huge_low_stock_grams(self):
        self.write('{"low_stock_grams": 1' + "0" * 400 + "}")   # an int too large for a float
        self.assertEqual(sp.parse_low(sp.get_settings()["low_stock_grams"]), sp.LOW_DEFAULT)


class SettingsBom(TempSettings):
    def test_settings_saved_with_a_bom_still_read(self):
        # Windows editors (Notepad before 1903, PowerShell 5's Out-File) write UTF-8 with a BOM.
        self.write(json.dumps({"spoolman_url": "http://pi:7912", "low_stock_grams": 250}), encoding="utf-8-sig")
        settings = sp.get_settings()
        self.assertEqual((settings["spoolman_url"], settings["low_stock_grams"]), ("http://pi:7912", 250))
        self.assertTrue(sp.SETTINGS_FILE.exists(), "the file must not be moved aside as unreadable")


class HandEditedHistory(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        for name, value in (("HISTORY_FILE", Path(self.dir.name) / "history.json"),
                            ("get_settings", lambda: {"stats": {"on": True, "cur": "gbp"}, "spoolman_url": "",
                                                      "low_stock_grams": 100})):
            patcher = mock.patch.object(sp, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)

    def save(self, entries):
        sp.HISTORY_FILE.write_text(json.dumps(entries), encoding="utf-8")

    def test_entry_without_name_printer_result_or_time(self):
        self.save([{"rows": [{"spool": 1, "grams": 12.5}]}])
        data = sp.stats_data("all")
        self.assertEqual((data["grams"], data["prints"]), (12.5, 1))
        self.assertEqual(data["history"][0]["name"], "")

    def test_entry_with_text_time(self):
        now = time.time()
        self.save([{"id": "a", "time": "2026-11-01", "name": "x", "printer": "", "result": "", "rows": [{"spool": 1, "grams": 3}]},
                   {"id": "b", "time": now, "name": "y", "printer": "", "result": "", "rows": [{"spool": 2, "grams": 4}]}])
        data = sp.stats_data("30")
        self.assertEqual(data["grams"], 4)
        self.assertEqual(sp.stats_data("all")["grams"], 7)
        sp.hist_note({"id": "c", "time": now, "rows": [{"spool": 3, "grams": 1.0, "state": "booked"}]}, {})
        self.assertEqual(len(sp.hist_load()), 3)

    def test_export_with_odd_times(self):
        self.save([{"id": "a", "time": float("1e300"), "rows": [{"spool": 1, "grams": 3}]},
                   {"id": "b", "time": True, "rows": [{"spool": 1, "grams": 3}]}])
        with mock.patch.object(sp, "DATA_DIR", Path(self.dir.name)), mock.patch.object(sp, "open_url", lambda url, **_: None):
            result = sp.export_history("all")
        self.assertTrue(result["ok"], result)


class HugeNumbers(unittest.TestCase):
    def test_action_grams_huge_int(self):
        self.assertIsNone(sp._action_grams(10 ** 400))

    def test_form_value_huge_int(self):
        self.assertIs(sp._form_value(("pos", 0, 10000), 10 ** 400), sp._BAD)


class SkippedCalibrationCorrupt(TempSettings):
    def test_offer_with_skipped_not_a_dict(self):
        key = sorted(sp.CALIBRATION_KEYS)[0]
        self.write(json.dumps({"calibration_skipped": ["oops"]}))
        with mock.patch.object(sp, "push_notice", lambda *a: None), mock.patch.object(sp, "send_plate_message", lambda m: None):
            sp.offer_calibration("PLA", {key: ("0.03", "0.02")})
        self.assertEqual([a["name"] for a in sp.calibration_asks()], ["PLA"])

    def test_skip_with_skipped_not_a_dict(self):
        key = sorted(sp.CALIBRATION_KEYS)[0]
        self.write(json.dumps({"calibration_skipped": "oops",
                               "calibration_asks": {"PLA": {key: ["0.03", "0.02"]}}}))
        posted = []
        sp.answer_calibration({"type": "calibration_skip", "name": "PLA"}, posted.append)
        self.assertEqual(sp.get_settings()["calibration_skipped"], {"PLA": {key: "0.03"}})
        self.assertEqual(posted, [{"type": "calibration", "asks": []}])


class WsUrlMalformed(unittest.TestCase):
    def test_bad_ipv6_address_is_unusable_not_a_crash(self):
        self.assertEqual(sp.ws_url("http://[::1"), "")
        self.assertEqual(sp.ws_url("http://pi:notaport"), "")


if __name__ == "__main__":
    unittest.main()
