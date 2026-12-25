"""The rest of OrcaSlicer's filament Setting Overrides > Retraction (filament_extruder_override_keys) in
orca_settings, "nil" clearing each of them, and Send to Spoolman writing them back."""

import json
import unittest
from unittest import mock

from fake_bundle import U1, Preset
from plugin_loader import load
from test_preset_link import chosen_bundle
from test_profiles import filament as spool_filament
from test_profiles import spool
from test_spool_presets import OFF

sp, orca = load()

U1_04 = "Generic PETG @U1 0.4 nozzle"
NEW = {  # key: a value OrcaSlicer takes, as Spoolman may hold it
    "filament_z_hop_types": "Spiral Lift", "filament_retract_lift_above": "0.3", "filament_retract_lift_below": 200,
    "filament_retract_lift_enforce": "Top Only", "filament_retract_restart_extra": "0.05",
    "filament_retraction_minimum_travel": 1.5, "filament_retract_when_changing_layer": True, "filament_wipe": "1",
    "filament_wipe_distance": "1.5", "filament_retract_before_wipe": "70%", "filament_retract_after_wipe": "30%",
    "filament_long_retractions_when_cut": "false", "filament_retraction_distances_when_cut": "18",
    "filament_retract_length_toolchange": "10", "filament_retract_restart_extra_toolchange": "0",
}
WANT = {
    "filament_z_hop_types": ["Spiral Lift"], "filament_retract_lift_above": ["0.3"], "filament_retract_lift_below": ["200"],
    "filament_retract_lift_enforce": ["Top Only"], "filament_retract_restart_extra": ["0.05"],
    "filament_retraction_minimum_travel": ["1.5"], "filament_retract_when_changing_layer": ["1"], "filament_wipe": ["1"],
    "filament_wipe_distance": ["1.5"], "filament_retract_before_wipe": ["70%"], "filament_retract_after_wipe": ["30%"],
    "filament_long_retractions_when_cut": ["0"], "filament_retraction_distances_when_cut": ["18"],
    "filament_retract_length_toolchange": ["10"], "filament_retract_restart_extra_toolchange": ["0"],
}
ENUMS = ("filament_z_hop_types", "filament_retract_lift_enforce")
BOOLS = ("filament_retract_when_changing_layer", "filament_wipe", "filament_long_retractions_when_cut")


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


class KeysTest(Base):
    def test_the_fifteen_keys_are_known_and_nullable(self):
        self.assertEqual(len(NEW), 15)
        self.assertLessEqual(set(NEW), sp.ORCA_SETTINGS_KEYS)
        self.assertLessEqual(set(NEW), sp._filament_profiles.NULLABLE_KEYS)
        self.assertLessEqual(set(BOOLS), sp._filament_profiles.BOOL_KEYS)
        self.assertLessEqual(set(ENUMS), set(sp._filament_profiles.ENUM_KEYS))
        self.assertFalse(set(NEW) & sp._filament_profiles.TEXT_KEYS, "comma separated like numbers, never quoted text")

    def test_applied_and_preset_passes(self):
        f = filament({"*": NEW})
        self.assertEqual(sp.orca_settings(f, U1), WANT)
        self.assertEqual(self.notices, [])
        preset = sp.profile_preset(f, "x", U1_04, U1)
        self.assertEqual(sp.preset_problem(preset), "")
        for key, value in WANT.items():
            self.assertEqual(preset[key], value, key)

    def test_flat_preset_spreads_each_nozzle_variant(self):
        f = filament({"filament_z_hop_types": "Spiral Lift", "filament_wipe": "1", "filament_retract_lift_enforce": "nil",
                      "filament_wipe_distance": "nil"})
        preset = sp.profile_preset(f, "x", U1_04, U1)
        parent = {"filament_z_hop_types": "Normal Lift,Auto Lift", "filament_wipe": "0,nil",
                  "filament_retract_lift_enforce": "Top Only,Top Only", "filament_wipe_distance": "1,2",
                  "filament_retract_after_wipe": "nil,nil"}
        flat = sp.flat_preset(preset, parent, (7, U1))
        self.assertEqual(flat["filament_z_hop_types"], ["Spiral Lift", "Spiral Lift"])
        self.assertEqual(flat["filament_wipe"], ["1", "1"])
        self.assertEqual(flat["filament_retract_lift_enforce"], ["nil", "nil"])
        self.assertEqual(flat["filament_wipe_distance"], ["nil", "nil"])
        self.assertEqual(flat["filament_retract_after_wipe"], "nil,nil", "the parent's own text stays as it is")
        self.assertEqual(sp.preset_problem(flat), "")

    def test_variants_per_nozzle(self):
        out = sp.orca_settings(filament({"filament_z_hop_types": ["Slope Lift", "nil"], "filament_wipe": [True, "nil"]}), U1)
        self.assertEqual(out, {"filament_z_hop_types": ["Slope Lift", "nil"], "filament_wipe": ["1", "nil"]})


class NilTest(Base):
    def test_nil_clears_every_new_key(self):
        f = filament(dict.fromkeys(NEW, "nil"))
        self.assertEqual(sp.orca_settings(f, U1), {key: ["nil"] for key in NEW})
        self.assertEqual(self.notices, [])
        self.assertEqual(sp.preset_problem(sp.profile_preset(f, "x", U1_04, U1)), "")

    def test_nil_still_refused_elsewhere(self):
        for key in ("overhang_fan_threshold", "dont_slow_down_outer_wall", "activate_chamber_temp_control",
                    "enable_pressure_advance", "fan_cooling_layer_time", "nozzle_temperature"):
            self.assertEqual(sp.orca_settings(filament({key: "nil"}, fid=hash(key)), U1), {}, key)
            self.assertNotEqual(sp.preset_problem({key: ["nil"]}), "", key)
        self.assertEqual(len(self.notices), 6)

    def test_only_the_exact_word(self):
        for raw in ("NIL", " nil", "null", None):
            self.assertEqual(sp.orca_settings(filament({"filament_wipe": raw}, fid=str(raw)), U1), {}, raw)
            self.assertEqual(sp.orca_settings(filament({"filament_z_hop_types": raw}, fid=f"z{raw}"), U1), {}, raw)


class BadValueTest(Base):
    def test_enum_values_strict(self):
        for raw in ("Spiral", "spiral lift", "50", 50, True, "", "Auto Lift,Spiral Lift", ["Spiral Lift", "x"]):
            self.assertEqual(sp.orca_settings(filament({"filament_z_hop_types": raw}), U1), {}, raw)
        for raw in ("Top", "All", 1, False):
            self.assertEqual(sp.orca_settings(filament({"filament_retract_lift_enforce": raw}), U1), {}, raw)
        self.assertEqual(sp.orca_settings(filament({"filament_retract_lift_enforce": " Top and Bottom "}), U1),
                         {"filament_retract_lift_enforce": ["Top and Bottom"]})

    def test_bool_values_strict(self):
        for key in BOOLS:
            for raw in (2, "yes", "0.5", "on"):
                self.assertEqual(sp.orca_settings(filament({key: raw}), U1), {}, (key, raw))

    def test_number_values_strict(self):
        for raw in ("0,95", "abc", "nan", True, "1e3"):
            self.assertEqual(sp.orca_settings(filament({"filament_wipe_distance": raw}), U1), {}, raw)

    def test_bad_value_said_once(self):
        f = filament({"filament_z_hop_types": "Spiral"})
        sp.orca_settings(f, U1)
        sp.orca_settings(f, U1)
        self.assertEqual(len(self.notices), 1)
        self.assertIn("filament_z_hop_types", self.notices[0][1])

    def test_preset_problem_checks_enum_values(self):
        self.assertEqual(sp.preset_problem({"filament_z_hop_types": ["Spiral Lift", "nil"]}), "")
        self.assertEqual(sp.preset_problem({"filament_retract_lift_enforce": ["All Surfaces"]}), "")
        for bad in (["Spiral"], ["50"], ["1"], ["Spiral Lift", "x"], ["NIL"]):
            self.assertIn("not an allowed value", sp.preset_problem({"filament_z_hop_types": bad}), bad)
        self.assertIn("not an allowed value", sp.preset_problem({"overhang_fan_threshold": ["nil"]}))
        self.assertIn("not an allowed value", sp.preset_problem({"overhang_fan_threshold": ["30%"]}))
        self.assertIn("not a number", sp.preset_problem({"filament_wipe": ["yes"]}))
        self.assertEqual(sp.preset_problem({"filament_wipe": ["nil", "1"], "filament_retract_before_wipe": ["nil"]}), "")


class ItemsTest(unittest.TestCase):
    def test_read_back_comma_separated(self):
        self.assertEqual(sp.orca_items("Spiral Lift,nil", "filament_z_hop_types"), ["Spiral Lift", "nil"])
        self.assertEqual(sp._spoolman_sync._orca_text(["Top Only", "Top Only"], "filament_retract_lift_enforce"),
                         "Top Only,Top Only")
        self.assertTrue(sp._spoolman_sync._same(["Spiral Lift"], ["Spiral Lift", "Spiral Lift"]))
        self.assertFalse(sp._spoolman_sync._same(["Spiral Lift"], ["Normal Lift"]))
        self.assertTrue(sp._spoolman_sync._same(["1.5"], ["1.50"]))

    def test_units(self):
        units = sp._spoolman_sync.CALIBRATION_UNITS
        self.assertEqual(units["filament_wipe_distance"], "mm")
        self.assertEqual(units["filament_retract_before_wipe"], "%")
        self.assertNotIn("filament_z_hop_types", units)


class SendBackTest(unittest.TestCase):
    """Send to Spoolman writes the new keys into the printer's section, and Spooler reads them back the same."""

    def setUp(self):
        self.calls = []
        self.filament = {"id": 7, "name": "X", "material": "PLA", "extra": {"orca_settings": json.dumps(json.dumps(
            {"*": {"filament_flow_ratio": "0.98"}}))}}
        for name, value in (("spoolman_call", self.call), ("load_spools_synced", lambda snapshot: {"ok": True})):
            p = mock.patch.object(sp, name, value)
            p.start()
            self.addCleanup(p.stop)
        p = mock.patch.dict(sp._profiles, names={(7, U1): "X @Snapmaker U1"})
        p.start()
        self.addCleanup(p.stop)

    def call(self, method, path, body=None):
        self.calls.append((method, path, body))
        if (method, path) == ("GET", "filament/7"):
            return self.filament
        if (method, path) == ("GET", "info"):
            return {"version": "0.21.0"}
        if (method, path) == ("PATCH", "filament/7"):
            self.filament = {**self.filament, "extra": {**self.filament["extra"], **body["extra"]}}
        return [{"key": "orca_settings", "field_type": "text"}] if (method, path) == ("GET", "field/filament") else {}

    def section(self):
        return json.loads(json.loads(self.filament["extra"]["orca_settings"]))[U1]

    def test_round_trip_and_clear(self):
        sp.send_changes("X @Snapmaker U1", {"filament_z_hop_types": ("Spiral Lift,Spiral Lift", "Normal Lift,Normal Lift"),
                                            "filament_wipe": ("1,1", "0,0"), "filament_wipe_distance": ("1.5", "1")},
                        {"snapshot": True})
        self.assertEqual(self.section(), {"filament_z_hop_types": ["Spiral Lift", "Spiral Lift"],
                                          "filament_wipe": ["1", "1"], "filament_wipe_distance": "1.5"})
        self.assertEqual(sp.orca_settings(self.filament, U1), {
            "filament_flow_ratio": ["0.98"], "filament_z_hop_types": ["Spiral Lift", "Spiral Lift"],
            "filament_wipe": ["1", "1"], "filament_wipe_distance": ["1.5"]})
        sp.send_changes("X @Snapmaker U1", {"filament_z_hop_types": ("nil,nil", "Spiral Lift,Spiral Lift"),
                                            "filament_wipe": ("nil", "1"), "filament_wipe_distance": ("nil", "1.5")},
                        {"snapshot": True})
        self.assertEqual(self.section(), {"filament_z_hop_types": ["nil", "nil"], "filament_wipe": "nil",
                                          "filament_wipe_distance": "nil"})
        settings = sp.orca_settings(self.filament, U1)
        self.assertEqual(settings["filament_z_hop_types"], ["nil", "nil"])
        self.assertEqual(settings["filament_wipe"], ["nil"])
        self.assertEqual(sp.preset_problem(sp.profile_preset(self.filament, "x", U1_04, U1)), "")


class ChosenTest(unittest.TestCase):
    """A Spooler preset's unsaved edits to the new keys are what Send to Spoolman picks up."""

    def setUp(self):
        self.pla = spool_filament(1, "Preto", "PLA", vendor="3D Procer")
        patches = [mock.patch.dict(sp._spool_cache, spools=[spool(1, self.pla)]),
                   mock.patch.dict(sp._profiles, names={(1, U1): "Preto @Snapmaker U1"}),
                   mock.patch.dict(sp._ui_snap, {"selected": U1}),
                   mock.patch.object(sp, "presets_settings", lambda: OFF)]
        for patch in patches:
            patch.start()
            self.addCleanup(patch.stop)
        self.addCleanup(setattr, sp.orca.host, "preset_bundle", None)

    def test_unsaved_edits(self):
        name = "_local/spooler/Preto @Snapmaker U1"
        saved = Preset(name, {"filament_z_hop_types": "Normal Lift", "filament_wipe": "0", "filament_wipe_distance": "nil"})
        edited = Preset(name, {"filament_z_hop_types": "Spiral Lift", "filament_wipe": "1", "filament_wipe_distance": "1.5"})
        sp.orca.host.preset_bundle = lambda: chosen_bundle(edited, saved)
        self.assertEqual(sp.chosen_changes({"spool": 1, "preset": name}), ("Preto @Snapmaker U1", {
            "filament_z_hop_types": ("Spiral Lift", "Normal Lift"), "filament_wipe": ("1", "0"),
            "filament_wipe_distance": ("1.5", "nil")}, None))


if __name__ == "__main__":
    unittest.main()
