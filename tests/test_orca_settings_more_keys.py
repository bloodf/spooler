"""GitHub #202: more orca_settings keys (outer wall slow-down, overhang fan threshold, fan cooling layer time,
minimal chamber temperature), filament start/end G-code behind an opt-in, and keys Spooler skips said on screen."""

import json
import unittest
from unittest import mock

from fake_bundle import U1
from plugin_loader import load

sp, orca = load()

U1_04 = "Generic PETG @U1 0.4 nozzle"


def filament(field, fid=7, name="PETG Black"):
    return {"id": fid, "name": name, "material": "PETG", "vendor": {"name": "SUNLU"}, "color_hex": "111111",
            "extra": {"orca_settings": json.dumps(json.dumps(field))}}


class Base(unittest.TestCase):
    def setUp(self):
        self.notices = []
        sp._ignored_keys.clear()
        p = mock.patch.object(sp, "push_notice", lambda kind, text: self.notices.append((kind, text)) or True)
        p.start()
        self.addCleanup(p.stop)


class PlainKeysTest(Base):
    def test_new_keys_are_applied(self):
        f = filament({"*": {"dont_slow_down_outer_wall": 1, "overhang_fan_threshold": "50%",
                            "fan_cooling_layer_time": 30, "chamber_minimal_temperature": "40"}})
        self.assertEqual(sp.orca_settings(f, U1), {"dont_slow_down_outer_wall": ["1"], "overhang_fan_threshold": ["50%"],
                                                   "fan_cooling_layer_time": ["30"], "chamber_minimal_temperature": ["40"]})
        self.assertEqual(self.notices, [])

    def test_bool_forms_normalised(self):
        for raw, want in ((True, "1"), (False, "0"), ("true", "1"), ("False", "0"), ("1", "1"), (0, "0")):
            out = sp.orca_settings(filament({"dont_slow_down_outer_wall": raw}), U1)
            self.assertEqual(out, {"dont_slow_down_outer_wall": [want]}, raw)

    def test_cooling_switches_applied(self):
        keys = ("activate_chamber_temp_control", "enable_overhang_bridge_fan", "slow_down_for_layer_cooling")
        f = filament({"Snapmaker U1": {"activate_chamber_temp_control": 1, "enable_overhang_bridge_fan": "true",
                                       "slow_down_for_layer_cooling": False}})
        self.assertEqual(sp.orca_settings(f, U1), {"activate_chamber_temp_control": ["1"],
                                                   "enable_overhang_bridge_fan": ["1"], "slow_down_for_layer_cooling": ["0"]})
        preset = sp.profile_preset(f, "x", U1_04, U1)
        self.assertEqual(sp.preset_problem(preset), "")
        for key in keys:
            self.assertEqual(sp.orca_settings(filament({key: "yes"}), U1), {}, key)

    def test_bad_bool_skipped(self):
        for raw in (2, "yes", "0.5", None, [1, 2, "x"]):
            self.assertEqual(sp.orca_settings(filament({"dont_slow_down_outer_wall": raw}), U1), {}, raw)

    def test_enum_strict(self):
        for raw in ("25%", " 95% "):
            self.assertEqual(sp.orca_settings(filament({"overhang_fan_threshold": raw}), U1),
                             {"overhang_fan_threshold": [raw.strip()]})
        for raw in ("30%", "50", 50, "", "nil", True):
            self.assertEqual(sp.orca_settings(filament({"overhang_fan_threshold": raw}), U1), {}, raw)

    def test_numbers_bounded(self):
        self.assertEqual(sp.orca_settings(filament({"fan_cooling_layer_time": 12.5}), U1), {"fan_cooling_layer_time": ["12.5"]})
        for raw in (-1, 1001, "abc", "nan", "inf", "10%"):
            self.assertEqual(sp.orca_settings(filament({"fan_cooling_layer_time": raw}), U1), {}, raw)
        for raw in (40.5, -5, 1501, "4e1x", "nan"):
            self.assertEqual(sp.orca_settings(filament({"chamber_minimal_temperature": raw}), U1), {}, raw)
        self.assertEqual(sp.orca_settings(filament({"chamber_minimal_temperature": "45"}), U1), {"chamber_minimal_temperature": ["45"]})

    def test_per_nozzle_section_wins(self):
        f = filament({"*": {"overhang_fan_threshold": "50%"}, "0.4 nozzle": {"overhang_fan_threshold": "25%"},
                      "0.6 nozzle": {"overhang_fan_threshold": "10%"}})
        self.assertEqual(sp.orca_settings(f, "Snapmaker U1 (0.4 nozzle)"), {"overhang_fan_threshold": ["25%"]})

    def test_preset_passes_check_and_spreads_per_variant(self):
        f = filament({"dont_slow_down_outer_wall": True, "overhang_fan_threshold": "50%", "chamber_minimal_temperature": 40})
        preset = sp.profile_preset(f, "x", U1_04, U1)
        self.assertEqual(sp.preset_problem(preset), "")
        flat = sp.flat_preset(preset, {"overhang_fan_threshold": "95%,95%", "dont_slow_down_outer_wall": "0,0"}, (7, U1))
        self.assertEqual(flat["overhang_fan_threshold"], ["50%", "50%"])
        self.assertEqual(flat["dont_slow_down_outer_wall"], ["1", "1"])
        self.assertEqual(sp.preset_problem(flat), "")

    def test_bad_value_said_on_screen_once(self):
        f = filament({"overhang_fan_threshold": "33%"})
        sp.orca_settings(f, U1)
        sp.orca_settings(f, U1)
        self.assertEqual(len(self.notices), 1)
        self.assertIn("overhang_fan_threshold", self.notices[0][1])


class SkippedKeysVisibleTest(Base):
    def test_unknown_key_said_on_screen_once_per_filament(self):
        f = filament({"machine_start_gcode": "G28", "filament_flow_ratio": "0.98"})
        with self.assertLogs(sp.log, "WARNING"):
            self.assertEqual(sp.orca_settings(f, U1), {"filament_flow_ratio": ["0.98"]})
            sp.orca_settings(f, U1)
        self.assertEqual(len(self.notices), 1)
        kind, text = self.notices[0]
        self.assertEqual(kind, "warning")
        self.assertIn("machine_start_gcode", text)
        self.assertIn("PETG Black", text)
        sp.orca_settings(filament({"machine_start_gcode": "G28"}, fid=8, name="Other"), U1)
        self.assertEqual(len(self.notices), 2)


class GcodeTest(Base):
    def test_off_by_default(self):
        self.assertFalse(sp.parse_presets(None)["gcode"])
        self.assertTrue(sp.parse_presets({"gcode": True})["gcode"])
        f = filament({"filament_start_gcode": "SET_PA_NONLINEAR OFFSET=0.11", "filament_start_gcode_mode": "replace"})
        self.assertEqual(sp.orca_settings(f, U1), {})
        self.assertEqual(len(self.notices), 1)
        self.assertIn("Settings > Presets", self.notices[0][1])

    def test_on_applies_and_appends_to_parent(self):
        f = filament({"*": {"filament_start_gcode": "SET_PA_NONLINEAR OFFSET=0.11 VELOCITY=1.5 TIME_OFFSET=0",
                            "filament_end_gcode": ["M400", "SET_RETRACTION RETRACT_LENGTH=0.5"]}})
        parent = {"filament_start_gcode": '"; filament start gcode\\n"', "filament_end_gcode": '" "'}
        preset = sp.profile_preset(f, "x", U1_04, U1, parent_config=parent, gcode=True)
        self.assertEqual(preset["filament_start_gcode"],
                         ["; filament start gcode\nSET_PA_NONLINEAR OFFSET=0.11 VELOCITY=1.5 TIME_OFFSET=0"])
        self.assertEqual(preset["filament_end_gcode"], ["M400\nSET_RETRACTION RETRACT_LENGTH=0.5"])
        self.assertEqual(sp.preset_problem(preset), "")
        flat = sp.flat_preset(preset, {**parent, "nozzle_temperature": "240,240"}, (7, U1))
        self.assertEqual(len(flat["filament_start_gcode"]), 1)   # text: never spread per nozzle variant
        self.assertEqual(sp.preset_problem(flat), "")
        self.assertTrue(any("G-code" in text and "PETG Black" in text for _k, text in self.notices))

    def test_replace_mode_and_per_printer_section(self):
        f = filament({"*": {"filament_start_gcode": "M900 K0.02"},
                      "U1": {"filament_start_gcode": "M900 K0.04", "filament_start_gcode_mode": "replace"}})
        parent = {"filament_start_gcode": '"VENDOR LINE"'}
        preset = sp.profile_preset(f, "x", U1_04, U1, parent_config=parent, gcode=True)
        self.assertEqual(preset["filament_start_gcode"], ["M900 K0.04"])

    def test_untrusted_text_cleaned_or_refused(self):
        f = filament({"filament_start_gcode": "M900 K0.02\r\nG4 P0\x00\x07‮;x\t1"})
        out = sp.orca_settings(f, U1, {}, gcode=True)   # a parent read, with no G-code of its own
        self.assertEqual(out["filament_start_gcode"], ["M900 K0.02\nG4 P0;x\t1"])
        for raw in ("x" * (sp.GCODE_MAX + 1), 42, {"a": 1}, ["ok", 3], "  \n ", "\x00\x01"):
            self.assertEqual(sp.orca_settings(filament({"filament_start_gcode": raw}, fid=9), U1, gcode=True), {}, raw)
        self.assertEqual(sp.orca_settings(filament({"filament_start_gcode": "M1", "filament_start_gcode_mode": "prepend"}, fid=10),
                                          U1, gcode=True), {})

    def test_gcode_never_sent_back_to_spoolman(self):
        self.assertFalse(sp.GCODE_KEYS & sp.ORCA_SETTINGS_KEYS)

    def test_build_preset_follows_setting(self):
        f = filament({"filament_start_gcode": "M900 K0.02"})
        snap = {"parents": [{"name": U1_04, "type": "PETG", "vendor": "Generic", "printers": [U1]}],
                "configs": {U1_04: {"filament_start_gcode": '" "'}}}
        with mock.patch.object(sp, "choose_parent", return_value=(U1_04, "", None)):
            off = sp.build_preset(f, "x", (7, U1), snap, sp.parse_presets(None), [], {})
            on = sp.build_preset(f, "x", (7, U1), snap, sp.parse_presets({"gcode": True}), [], {})
        self.assertEqual(off["filament_start_gcode"], '" "')
        self.assertEqual(on["filament_start_gcode"], ["M900 K0.02"])


if __name__ == "__main__":
    unittest.main()
