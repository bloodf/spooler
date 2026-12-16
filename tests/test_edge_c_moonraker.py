"""Edge cases for Moonraker answers: huge or odd numbers, wrong shapes, missing objects."""
import io
import json
import unittest
import urllib.error
from unittest import mock

from plugin_loader import load

sp, orca = load()
mr = sp._moonraker


class Resp:
    def __init__(self, body):
        self.body = body

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False

    def read(self, n=-1):
        return self.body if n is None or n < 0 else self.body[:n]


class ProgressTest(unittest.TestCase):
    def status(self, took, progress=0.5, state="printing"):
        return {"print_stats": {"state": state, "filename": "a.gcode", "print_duration": took},
                "virtual_sdcard": {"progress": progress}}

    def test_layer_evidence_requires_a_valid_current_layer(self):
        def progress(info):
            return mr.moon_progress({"print_stats": {"state": "printing", "info": info}})

        for layer in (0, 1, 5):
            report = progress({"current_layer": layer, "total_layer": 5})
            self.assertEqual((report["layer_num"], report["total_layer_num"]), (layer, 5))
        for info in (None, [], "1", {}, {"total_layer": 3}, {"current_layer": 6, "total_layer": 5}):
            self.assertNotIn("layer_num", progress(info))
        self.assertNotIn("total_layer_num", progress({"total_layer": True}))
        self.assertEqual(progress({"current_layer": 2})["layer_num"], 2)

    def test_huge_or_odd_durations_never_raise(self):
        # A poll that raises shows the printer as unreachable: an odd number must only drop the time left.
        for took in (1e308, float("inf"), float("nan"), -5, True, "100"):
            out = mr.moon_progress(self.status(took, progress=0.02))
            self.assertEqual(out["mc_percent"], 2, took)
            self.assertIsInstance(out.get("mc_remaining_time", 0), int, took)

    def test_parsed_infinity(self):
        status = json.loads('{"print_stats": {"state": "printing", "print_duration": Infinity}, "virtual_sdcard": {"progress": 0.5}}')
        self.assertNotIn("mc_remaining_time", mr.moon_progress(status))

    def test_odd_progress_and_state(self):
        for frac in (1.5, -0.1, "0.5", None, True):
            self.assertEqual(mr.moon_progress(self.status(10, progress=frac))["mc_percent"], 0, frac)
        self.assertEqual(mr.moon_progress({"print_stats": {"state": None}})["gcode_state"], "IDLE")
        self.assertEqual(mr.moon_progress({"print_stats": []}), {})
        self.assertEqual(mr.moon_progress(self.status(100, progress=0.5))["mc_remaining_time"], 2)


class MoonGetTest(unittest.TestCase):
    def test_shapes(self):
        for body, want in ((b'{"result": {"a": "\xc3\xbc"}}', {"a": "ü"}), (b'{"result": [1]}', {}), (b"[]", {}),
                           (b"null", {})):
            with mock.patch.object(sp, "lan_urlopen", return_value=Resp(body)):
                self.assertEqual(mr._moon_get("http://h", "/x"), want)
        for body in (b"<html>", b"\xff"):
            with mock.patch.object(sp, "lan_urlopen", return_value=Resp(body)), self.assertRaises(ValueError):
                mr._moon_get("http://h", "/x")

    def test_an_answer_past_the_cap_raises(self):
        """SPL-055"""
        with mock.patch.object(sp, "lan_urlopen", return_value=Resp(b'{"result": "' + b"x" * mr.MOON_MAX + b'"}')), \
                self.assertRaises(ValueError):
            mr._moon_get("http://h", "/x")

    def test_spoolman_owns(self):
        for exc, want in ((urllib.error.HTTPError("u", 404, "", {}, io.BytesIO()), False),
                          (urllib.error.HTTPError("u", 503, "", {}, io.BytesIO()), None),
                          (TimeoutError(), None), (ValueError(), None)):
            with mock.patch.object(mr, "_moon_get", side_effect=exc):
                self.assertIs(mr.moon_spoolman_owns("http://h"), want, exc)

    def test_is_moonraker(self):
        with mock.patch.object(mr, "_moon_get", side_effect=ValueError()):
            self.assertFalse(mr.is_moonraker("http://h"))
        with mock.patch.object(mr, "_moon_get", side_effect=urllib.error.URLError("down")), \
             self.assertRaises(urllib.error.URLError):
            mr.is_moonraker("http://h")


class ShapesTest(unittest.TestCase):
    def test_card_uid(self):
        self.assertEqual(mr._card_uid({"CARD_UID": [4, 300, "x", -1]}), "042CFF")
        self.assertEqual(mr._card_uid({"CARD_UID": "none"}), "")
        self.assertEqual(mr._card_uid("x"), "")

    def test_spool_by_id(self):
        spools = [{"id": 5}, {"id": 6, "archived": True}]
        self.assertIsNone(mr._spool_by_id(True, spools))
        self.assertIsNone(mr._spool_by_id(6, spools))
        self.assertEqual(mr._spool_by_id("5", spools), {"id": 5})

    def test_lanes_and_mmu_bounds(self):
        units = mr.lane_units({"a": {"lane": 10 ** 9}, "b": "x", "c": {"lane": "1", "material": ""}}, [], "")
        self.assertEqual(len(units), 1)
        mmu = {"num_gates": 10 ** 9, "gate_status": [1], "gate_material": ["PLA"]}
        self.assertEqual(sum(len(u["tray"]) for u in mr.mmu_units(mmu, [], "")), mr.LANE_MAX)
        self.assertFalse(mr.mmu_present({"num_gates": "x"}))

    def test_tool_count_ignores_odd_temperatures(self):
        status = {"extruder": {"temperature": float("nan")}, "extruder1": {"temperature": True},
                  "extruder2": {"temperature": 25}}
        self.assertEqual(mr.moon_tool_count(status), 1)

    def test_refresh_without_snapshot(self):
        with mock.patch.object(sp._filament_profiles, "profile_snapshot", return_value=None), \
             mock.patch.object(sp._capabilities, "auto_keep_check") as check:
            self.assertIsNone(mr.refresh_snapshot())
        check.assert_not_called()

    def test_printer_names_odd(self):
        self.assertEqual(mr.printer_names({"printer_names": {"h": "  " + "n" * 50, "x": 5, "y": " "}}), {"h": "n" * 40})
        self.assertEqual(mr.printer_names({"printer_names": []}), {})
        self.assertEqual(mr.removed_hosts({"printer_removed": ["a", 1]}), {"a"})


if __name__ == "__main__":
    unittest.main()
