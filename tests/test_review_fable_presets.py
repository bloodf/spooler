"""Fable review, presets made from Spoolman: values OrcaSlicer would refuse (SPL-006, SPL-064, SPL-111, SPL-113),
malformed data that stopped every preset (SPL-063), the empty section name (SPL-112), long printer labels that made
names collide (SPL-007) and names too long in bytes for a file (SPL-114)."""

import json
import unittest
from unittest import mock

from fake_bundle import U1
from plugin_loader import load

sp, orca = load()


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

    def settings(self, field, **kw):
        return sp.orca_settings(filament(field), U1, **kw)


class ValuesOrcaSlicerTakes(Base):
    def test_nil_only_on_nullable_overrides(self):
        self.assertEqual(self.settings({"nozzle_temperature": "nil"}), {})
        self.assertEqual(self.settings({"filament_density": "nil"}), {})
        self.assertEqual(self.settings({"filament_retraction_length": "nil", "filament_ironing_flow": "nil"}),
                         {"filament_retraction_length": ["nil"], "filament_ironing_flow": ["nil"]})
        self.assertTrue(self.notices, "a skipped nil is said on screen")

    def test_pressure_advance_switches_are_on_off(self):
        for key in ("enable_pressure_advance", "adaptive_pressure_advance", "adaptive_pressure_advance_overhangs"):
            for raw in (2, "1.0", 0.5, "yes"):
                self.assertEqual(self.settings({key: raw}), {}, (key, raw))
            for raw, want in ((True, "1"), ("true", "1"), (1, "1"), ("0", "0")):
                self.assertEqual(self.settings({key: raw}), {key: [want]}, (key, raw))

    def test_non_finite_numbers_are_skipped_not_the_whole_preset(self):
        for raw in ("nan", "inf", "-inf", "Infinity", float("nan"), float("inf")):
            self.assertEqual(self.settings({"pressure_advance": raw, "fan_min_speed": 20}), {"fan_min_speed": ["20"]}, raw)

    def test_number_text_only_python_reads_is_skipped(self):
        for raw in ("1_000", " 20 ", "1e3", "+5", "0,95"):
            self.assertEqual(self.settings({"filament_max_volumetric_speed": raw}), {}, raw)
        self.assertEqual(self.settings({"filament_max_volumetric_speed": "-1.5"}), {"filament_max_volumetric_speed": ["-1.5"]})
        self.assertEqual(self.settings({"filament_ironing_flow": "15%"}), {"filament_ironing_flow": ["15%"]})

    def test_notes_are_capped_and_cleaned(self):
        self.assertEqual(self.settings({"filament_notes": "a\x00b\r\nc\td"}), {"filament_notes": ["ab\nc\td"]})
        self.assertEqual(self.settings({"filament_notes": "x" * (sp.NOTES_MAX + 1)}), {})

    def test_preset_problem_refuses_nil_on_a_non_nullable_key(self):
        self.assertIn("not a number", sp.preset_problem({"nozzle_temperature": ["nil"]}))
        self.assertEqual(sp.preset_problem({"filament_z_hop": ["nil"]}), "")

    def test_an_empty_section_name_is_not_every_printer(self):
        self.assertEqual(self.settings({"*": {"fan_min_speed": 10}, "": {"fan_min_speed": 99}, " ": {"fan_min_speed": 98}}),
                         {"fan_min_speed": ["10"]})


class MalformedDataStopsOneFilamentOnly(Base):
    def test_a_mode_that_is_not_text_is_skipped(self):
        out = self.settings({"filament_start_gcode": "M117 hi", "filament_start_gcode_mode": ["append"]}, gcode=True)
        self.assertNotIn("filament_start_gcode", out)

    def test_a_huge_integer_is_skipped(self):
        huge = int("9" * 400)
        self.assertEqual(self.settings({"pressure_advance": huge, "fan_cooling_layer_time": huge}), {})
        self.assertIsNone(sp.extra_number({"extra": {"orca_pressure_advance": str(huge)}}, "orca_pressure_advance"))

    def test_one_filament_that_fails_to_build_leaves_the_others(self):
        spools = [{"id": 1, "remaining_weight": 500, "filament": {**filament({}, fid=1), "name": "A"}},
                  {"id": 2, "remaining_weight": 500, "filament": {**filament({}, fid=2), "name": "B"}}]

        def build(f, name, *a, **k):
            if f["id"] == 1:
                raise OverflowError("int too large to convert to float")
            return {"name": name}
        snap = {"names": set(), "parents": [], "folder": "1", "printers": [{"target": U1, "label": "U1", "hosts": []}]}
        fp = sp._filament_profiles
        with mock.patch.object(fp, "build_preset", build), mock.patch.object(fp, "spool_link", lambda *a: None), \
                mock.patch.object(fp, "load_matches", lambda p: {}), mock.patch.object(fp, "matches_path", lambda: None):
            files, by_key = sp.profile_files(spools, snap, {})
        self.assertEqual(list(by_key), [(2, U1)])


class PresetNames(unittest.TestCase):
    PRINTERS = [{"target": f"P{n}", "label": f"Flashforge Adventurer 5M Pro {n}"} for n in ("0.4", "0.6", "0.8")]
    SPOOLS = [{"id": 1, "remaining_weight": 500, "filament": {"id": 5, "name": "Red", "material": "PLA", "vendor": {"name": "Acme"}}}]

    def test_long_labels_keep_their_nozzle_and_names_stay_unique(self):
        names = sp.profile_names(self.SPOOLS, self.PRINTERS)
        self.assertEqual(len(set(names.values())), 3, names)
        self.assertTrue(all(n.endswith(("0.4", "0.6", "0.8")) for n in names.values()), names)

    def test_per_spool_names_unique_too(self):
        loaded = {}
        with mock.patch.object(sp._filament_profiles, "spool_targets", lambda s, p, loaded: [x["target"] for x in p]):
            names = sp.spool_profile_names(self.SPOOLS, self.PRINTERS, loaded)
        self.assertEqual(len(set(names.values())), 3, names)

    def test_same_labels_still_get_distinct_names(self):
        printers = [{"target": "A", "label": "Same"}, {"target": "B", "label": "Same"}]
        names = sp.profile_names(self.SPOOLS, printers)
        self.assertEqual(len({n.casefold() for n in names.values()}), 2, names)

    def test_names_fit_a_file_name_in_bytes(self):
        spools = [{"id": 1, "remaining_weight": 500, "filament": {"id": 5, "name": "漢" * 60, "material": "PLA",
                                                                    "vendor": {"name": "供应商"}}}]
        name = sp.profile_names(spools, [{"target": "A", "label": "打" * 30}])[(5, "A")]
        self.assertLessEqual(len(name.encode("utf-8")), sp.NAME_BYTES)
        self.assertTrue(name.endswith("@" + "打" * 30))



class KeptFilesReachTheDisk(unittest.TestCase):
    def test_a_kept_file_is_flushed_before_the_rename(self):
        """SPL-115: settings and matches (keep=True) are fsync-ed before they replace the old file."""
        import tempfile
        from pathlib import Path
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(sp._filament_profiles.os, "fsync") as fsync:
            sp._write_json(Path(tmp) / "a.json", {"x": 1}, keep=True)
            self.assertEqual(fsync.call_count, 1)
            sp._write_json(Path(tmp) / "b.json", {"x": 1})
            self.assertEqual(fsync.call_count, 1, "preset files are rebuilt on the next sync: no fsync")


if __name__ == "__main__":
    unittest.main()


class GcodeConsentPerSpoolman(unittest.TestCase):
    """SPL-010 (owner): G-code from Spoolman is on only for the Spoolman it was turned on for."""

    def test_another_server_gets_no_gcode(self):
        settings = {}
        with mock.patch.object(sp._core, "get_settings", lambda: dict(settings)), \
                mock.patch.object(sp._core, "update_settings", lambda f: settings.update(f(settings)) or True), \
                mock.patch.object(sp._spoolman_sync, "_origin_key", return_value="http://a:7912"):
            sp._filament_profiles.save_presets({"gcode": True})
            self.assertTrue(sp._filament_profiles.presets_settings()["gcode"])
        with mock.patch.object(sp._core, "get_settings", lambda: dict(settings)), \
                mock.patch.object(sp._spoolman_sync, "_origin_key", return_value="http://b:7912"):
            self.assertFalse(sp._filament_profiles.presets_settings()["gcode"])


class AppendNeedsTheParent(unittest.TestCase):
    """SPL-066 (owner): append with the parent's settings unread keeps the inherited G-code and says so."""

    def test_skipped_with_a_notice(self):
        filament = {"id": 4242, "name": "X", "extra": {"orca_settings": json.dumps(
            {"*": {"filament_start_gcode": "M117 hi", "filament_start_gcode_mode": "append"}})}}
        sp._filament_profiles._ignored_keys.discard((4242, "filament_start_gcode"))
        with mock.patch.object(sp._plate_check, "push_notice") as notice:
            out = sp._filament_profiles.orca_settings(filament, "Printer", None, gcode=True)
        self.assertNotIn("filament_start_gcode", out)
        self.assertIn(sp.tr(sp._filament_profiles.SKIP_GCODE_PARENT), notice.call_args.args[1])
        out = sp._filament_profiles.orca_settings(filament, "Printer", {"filament_start_gcode": '"M104"'}, gcode=True)
        self.assertIn("M117 hi", out["filament_start_gcode"][0])
