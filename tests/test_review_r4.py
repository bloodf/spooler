"""Review round 4 (Neon and Sol, 2026-12-10): each test fails on the code before. No printer or Spoolman is reached."""
import json
import unittest
from unittest import mock

from fake_bundle import U1
from plugin_loader import load
from test_preset_match import PresetMatchTest
from test_profiles import filament
from test_profiles import sp as psp  # the plugin copy PresetMatchTest patches

sp, orca = load()

A, B = "http://a.invalid", "http://b.invalid"


# --- a damaged matches.json is set aside and replaced, not a TypeError (Path + ".bad") -------------------------------


class DamagedMatchesTest(PresetMatchTest):
    def test_pick_parent_over_a_damaged_file(self):
        sp = psp
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.path.write_text("{not json")
        result = sp.pick_parent(filament(1, "Preto", "PLA", vendor="3D Procer"), U1, "Generic PLA Silk @U1 0.4 nozzle")
        self.assertTrue(result["ok"], result)
        self.assertEqual(self.path.with_name("matches.json.bad").read_text(), "{not json")
        self.assertIn("filament:1", json.loads(self.path.read_text())["entries"])


# --- toolheads 5 to 8 are marked active ------------------------------------------------------------------------------


class ActiveToolheadTest(unittest.TestCase):
    def test_fifth_toolhead(self):
        job = sp._live_prog({"heads": True, "prog": {"gcode_state": "RUNNING", "tray_now": "5"}})
        self.assertEqual(job["tray"], {"unit": 0, "slot": 5})

    def test_ams_units_unchanged(self):
        job = sp._live_prog({"prog": {"gcode_state": "RUNNING", "tray_now": "5"}})
        self.assertEqual(job["tray"], {"unit": 1, "slot": 1})


# --- resolving a row from another Spoolman keeps its history -------------------------------------------------------


class ResolveOtherServerTest(unittest.TestCase):
    def resolve(self, origin):
        entry = {"id": "e1", "origin": origin, "rows": [{"slot": 1, "spool": 5, "state": "unknown"}]}
        store = {"prints": [entry], "done": [], "active": {}}
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(B, 1)), \
                mock.patch.dict(sp._spool_cache, {"url": B, "spools": [{"id": 5, "filament": {"material": "PETG"}}]}), \
                mock.patch.object(sp._netprinters, "usage_load", return_value=store), \
                mock.patch.object(sp._netprinters, "usage_save"), \
                mock.patch.object(sp._editor, "_hist_after", return_value="") as after:
            sp._stats.usage_resolve("e1", 1, "applied")
        return after.call_args[0][1]

    def test_other_server(self):
        self.assertEqual(self.resolve(A), {})

    def test_same_server(self):
        self.assertIn(5, self.resolve(B))

    def test_not_noted_as_usage_book_treats_it(self):
        self.assertEqual(self.resolve(""), {})


# --- the stock read is bound to the Spoolman asked for ---------------------------------------------------------------


class PlateSpoolsOriginTest(unittest.TestCase):
    def test_moved_settings_read_nothing(self):
        with mock.patch.dict(sp._spool_cache, {"url": "", "time": 0.0, "spools": []}), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(B, 2)), \
                mock.patch.object(sp._sources, "load_spools", return_value={"ok": True, "spools": [{"id": 9}]}) as load:
            self.assertIsNone(sp._plate_check.plate_spools(A))
            load.assert_not_called()
            self.assertEqual(sp._plate_check.plate_spools(B + "/"), [{"id": 9}])


# --- slice filling reads Spoolman before taking the Printer tab's lock -----------------------------------------------


class SliceFillLockTest(unittest.TestCase):
    def test_read_outside_the_lock(self):
        held = []
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(A, 1)), \
                mock.patch.object(sp._plate_check, "plate_spools",
                                  side_effect=lambda url: held.append(sp._printers._printers_lock._is_owned()) or []), \
                mock.patch.object(sp._netprinters, "_slice_fill", return_value=False) as fill:
            sp._netprinters.slice_fill([{"n": 1, "grams": 3}], "h")
        self.assertEqual(held, [False], "Spoolman read with the printers lock free")
        fill.assert_called_once()

    def test_settings_moved_during_the_read(self):
        origins = iter([(A, 1), (B, 2)])
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", side_effect=lambda: next(origins)), \
                mock.patch.object(sp._plate_check, "plate_spools", return_value=[]), \
                mock.patch.object(sp._netprinters, "_slice_fill") as fill:
            self.assertFalse(sp._netprinters.slice_fill([{"n": 1, "grams": 3}], "h"))
        fill.assert_not_called()


# --- slot assignments belong to the Spoolman they were made for -----------------------------------------------------


class SlotOriginTest(unittest.TestCase):
    PRINTER = {"id": "p1", "name": "MK4", "type": "prusalink", "ip": "http://10.0.0.5",
               "units": [{"kind": "tool", "slots": ["5"]}]}

    def setUp(self):
        self.settings = {"spool_source": "spoolman", "spoolman_url": A, "printers": {"spoolman": []}}
        for p in (mock.patch.object(sp._core, "get_settings", lambda: self.settings),
                  mock.patch.object(sp._core, "save_settings", self.store),
                  mock.patch.object(sp._sources, "source", return_value="spoolman"),
                  mock.patch.object(sp._live_updates, "prune_codes"), mock.patch.object(sp._live_updates, "_local_sync"),
                  mock.patch.object(sp._moonraker, "_auto_printers", [])):
            p.start()
            self.addCleanup(p.stop)

    def store(self, settings):
        self.settings = settings
        return True

    def slots(self):
        return [s for p in sp._printers.printers_cfg() for u in p["units"] for s in u["slots"]]

    def test_other_server_clears_them(self):
        sp._printers.save_printers([self.PRINTER])
        self.assertEqual(self.slots(), ["5"])
        self.settings = dict(self.settings, spoolman_url=B)
        self.assertEqual(self.slots(), [None], "server B's spool 5 is another spool")
        self.settings = dict(self.settings, spoolman_url=A + "/")
        self.assertEqual(self.slots(), ["5"], "back on A: still there")

    def test_page_showing_the_old_list_saves_nothing(self):
        sp._printers.save_printers([self.PRINTER])
        rev = sp._printers._printers_rev["n"]
        sp._printers.save_printers([dict(self.PRINTER, name="Renamed", units=[{"kind": "tool", "slots": ["9"]}])], stale=True)
        self.assertEqual(self.slots(), ["5"], "the saved assignments are kept, never wiped")
        self.assertEqual([p["name"] for p in sp._printers.printers_cfg()], ["MK4"])
        self.assertGreater(sp._printers._printers_rev["n"], rev, "the page is sent the saved printers")

    def test_window_passes_the_list_origin(self):
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(A, 3)):
            self.assertTrue(sp._editor.stale_list({"origin": 2}))
            self.assertFalse(sp._editor.stale_list({"origin": None}))

    def test_slice_pick_from_another_server_refused(self):
        pick = {"printer": "p1", "n": 1, "slice": 1, "unit": 0, "slot": 0, "spools": [5, 6], "gen": 1}
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(B, 2)), \
                mock.patch.object(sp._printers, "save_printers") as save:
            self.assertFalse(sp._netprinters.apply_pick(pick, {"spool": 5}))
        save.assert_not_called()

    def test_saved_before_origins_were_noted(self):
        self.settings["printers"] = {"spoolman": [self.PRINTER]}
        self.settings["spoolman_url"] = B
        self.assertEqual(self.slots(), ["5"])


if __name__ == "__main__":
    unittest.main()
