"""Adaptive pressure advance (OrcaSlicer 2.5.3 filament keys) synced with Spoolman both ways, like pressure_advance."""
import json
import unittest

import test_send
from fake_bundle import U1
from plugin_loader import load
from test_send import stored

sp, orca = load()

# OrcaSlicer 2.5.3 PrintConfig.cpp: the adaptive pressure advance filament keys and their types.
ADAPTIVE = {"adaptive_pressure_advance": "coBools", "adaptive_pressure_advance_model": "coStrings",
            "adaptive_pressure_advance_overhangs": "coBools", "adaptive_pressure_advance_bridges": "coFloats"}
# A real calibration: PA, volumetric flow (mm³/s), acceleration (mm/s²), one set per line.
MODEL = "0.04,3.96,3000\n0.033,3.96,10000\n0.029,7.91,3000\n0.026,7.91,10000"
# How OrcaSlicer's config_value() writes it (escape_strings_cstyle: quoted, newlines as \n).
MODEL_ORCA = '"0.04,3.96,3000\\n0.033,3.96,10000\\n0.029,7.91,3000\\n0.026,7.91,10000"'


def filament(settings=None, **extra):
    ex = {"orca_settings": stored(settings)} if settings is not None else {}
    ex.update({k: json.dumps(v) for k, v in extra.items()})
    return {"id": 7, "name": "X", "material": "PLA", "vendor": {"name": "V"}, "extra": ex}


class KeysTest(unittest.TestCase):
    def test_every_adaptive_key_is_synced(self):
        self.assertTrue(set(ADAPTIVE) <= sp.ORCA_SETTINGS_KEYS)
        self.assertIn("adaptive_pressure_advance_model", sp.TEXT_KEYS)

    def test_calibrated_like_pressure_advance(self):
        # Held for "Save calibrated values to Spoolman" (ask / auto / never), as pressure_advance is.
        for key in ("pressure_advance", "adaptive_pressure_advance_model", "adaptive_pressure_advance_bridges"):
            self.assertIn(key, sp.CALIBRATION_KEYS)


class FromSpoolmanTest(unittest.TestCase):
    def test_model_reaches_the_preset_whole(self):
        f = filament({"pressure_advance": "0.035", "enable_pressure_advance": "1", "adaptive_pressure_advance": "1",
                      "adaptive_pressure_advance_model": MODEL, "adaptive_pressure_advance_overhangs": "0",
                      "adaptive_pressure_advance_bridges": "0.02"})
        preset = sp.profile_preset(f, "X @U1", "Generic PLA @System", U1)
        self.assertEqual(preset["adaptive_pressure_advance_model"], [MODEL])
        self.assertEqual(preset["adaptive_pressure_advance"], ["1"])
        self.assertEqual(preset["adaptive_pressure_advance_overhangs"], ["0"])
        self.assertEqual(preset["adaptive_pressure_advance_bridges"], ["0.02"])
        self.assertEqual(preset["pressure_advance"], ["0.035"])
        self.assertEqual(sp.preset_problem(preset), "")

    def test_a_model_that_is_not_measurements_is_ignored(self):
        f = filament({"adaptive_pressure_advance_model": "fast please", "adaptive_pressure_advance": "1",
                      "pressure_advance": "0.03"})
        preset = sp.profile_preset(f, "X @U1", "Generic PLA @System", U1)
        self.assertNotIn("adaptive_pressure_advance_model", preset)
        self.assertEqual(preset["adaptive_pressure_advance"], ["1"])
        self.assertEqual(preset["pressure_advance"], ["0.03"])

    def test_single_value_spool_is_unchanged(self):
        # Only the one pressure advance value (Spooler's own field, or orca_settings): nothing adaptive is added.
        for f in (filament(orca_pressure_advance=0.032), filament({"pressure_advance": "0.032"})):
            preset = sp.profile_preset(f, "X @U1", "Generic PLA @System", U1)
            self.assertEqual(preset["pressure_advance"], ["0.032"])
            self.assertFalse([k for k in preset if k.startswith("adaptive_")], preset)
        self.assertEqual(sp.profile_preset(filament(orca_pressure_advance=0.032), "X @U1", "Generic PLA @System", U1)
                         ["enable_pressure_advance"], ["1"])


class TextTest(unittest.TestCase):
    def test_orca_text_round_trip(self):
        key = "adaptive_pressure_advance_model"
        self.assertEqual(sp.orca_items(MODEL_ORCA, key), [MODEL])
        self.assertEqual(sp._orca_text([MODEL], key), MODEL_ORCA)
        two = sp._orca_text([MODEL, "0,0,0\n0,0,0"], key)   # two extruder variants
        self.assertEqual(sp.orca_items(two, key), [MODEL, "0,0,0\n0,0,0"])


class ToSpoolmanTest(unittest.TestCase):
    _s = test_send.SendTest   # its set-up only: its own tests run from test_send
    setUp, tearDown, call, send, written = _s.setUp, _s.tearDown, _s.call, _s.send, _s.written

    def test_round_trip_through_spoolman(self):
        self.send(adaptive_pressure_advance=("1", "0"), adaptive_pressure_advance_model=(MODEL_ORCA, '"0,0,0\\n0,0,0"'),
                  adaptive_pressure_advance_bridges=("0.02", "0"))
        written = self.written()[0][U1]
        self.assertEqual(written, {"adaptive_pressure_advance": "1", "adaptive_pressure_advance_model": MODEL,
                                   "adaptive_pressure_advance_bridges": "0.02"})
        # Spoolman keeps it as text; read back, the preset gets exactly what OrcaSlicer had.
        self.filament["extra"]["orca_settings"] = json.dumps(json.dumps(self.written()[0]))
        back = sp.orca_settings(self.filament, U1)
        self.assertEqual(back["adaptive_pressure_advance_model"], [MODEL])
        self.assertEqual(sp._orca_text(back["adaptive_pressure_advance_model"], "adaptive_pressure_advance_model"), MODEL_ORCA)
        self.assertEqual(back["pressure_advance"], ["0.04"])   # the single value stays as it was


if __name__ == "__main__":
    unittest.main()
