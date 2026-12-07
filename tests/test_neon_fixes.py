"""Second-pass review findings on 0.39.26 (Neon review): each test fails on 0.39.26."""
import json
import os
import stat
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_edge_a_bridge import FakeWindow
from test_review_fixes import Settings

sp, orca = load()


def run_now(fn, *args, **kwargs):
    fn(*args, **kwargs)
    return threading.current_thread()


class Files(unittest.TestCase):
    """usage.json and history.json in a temp folder."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        self.settings = Settings("http://user:secret@store.invalid:7912")
        for patcher in (mock.patch.object(sp, "USAGE_FILE", root / "usage.json"),
                        mock.patch.object(sp, "HISTORY_FILE", root / "history.json"),
                        mock.patch.object(sp, "get_settings", self.settings)):
            patcher.start()
            self.addCleanup(patcher.stop)
        self.addCleanup(self.tmp.cleanup)


# --- #7: OFD consent only when OrcaSlicer granted its address ------------------------------------------------------


class OfdConsentTest(unittest.TestCase):
    def consent(self, granted):
        with mock.patch.object(sp, "presets_settings", return_value={"ofd": False}), \
                mock.patch.object(sp, "ask_origin", return_value=granted) as ask, \
                mock.patch.object(sp, "set_ofd_consent") as keep, \
                mock.patch.object(sp, "spawn"):
            sp.start_spool_action({"action": "ofd_suggest", "consent": True}, lambda m: None)
        ask.assert_called_once_with(sp.OFD_ORIGIN)
        return keep

    def test_declined_address_keeps_consent_off(self):
        # Kept on, the next load would ask for OFD again, and declining that aborts the whole plugin load.
        self.consent(False).assert_not_called()

    def test_granted_address_keeps_consent(self):
        self.consent(True).assert_called_once_with(True)


# --- #1: preset names from ids are safe file names ---------------------------------------------------------------


class PresetNameTest(unittest.TestCase):
    BAD = "GFA00|../../x"

    def test_name_from_an_id_is_safe(self):
        for name in (sp.profile_name({"id": self.BAD, "name": "", "vendor": {}}),):
            self.assertFalse(set(name) & set('|/\\'), name)

    def test_names_with_ids_are_safe(self):
        filaments = [{"id": self.BAD, "name": "PLA", "vendor": {"name": "A"}},
                     {"id": "GFA01|y", "name": "PLA", "vendor": {"name": "A"}}]
        spools = [{"id": "../7", "filament": filaments[0]}, {"id": 8, "filament": filaments[1]}]
        printers = [{"target": "P", "label": "Printer"}]
        names = list(sp.profile_names(spools, printers).values())
        with mock.patch.object(sp, "spool_targets", return_value=["P"]):
            names += list(sp.spool_profile_names(spools, printers, {}).values())
        for name in names:
            self.assertFalse(set(name) & set('|/\\'), name)

    def test_a_file_outside_the_folder_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "bundle"
            with self.assertRaises(ValueError):
                sp.write_profiles(target, {"../evil.json": {"name": "x"}})
            self.assertFalse((Path(tmp) / "evil.json").exists())


# --- #17: a print two windows note for another tool is noted once ------------------------------------------------


class RecordTwinTest(Files):
    def test_two_windows_record_one_print_once(self):
        spools = [{"id": 5, "remaining_weight": 800, "filament": {"id": 1, "name": "PLA", "material": "PLA"}}]
        with mock.patch.object(sp, "plate_spools", return_value=spools), \
                mock.patch.object(sp, "match_spool", return_value=spools[0]):
            for run_id, start in (("u1-1000", 1000.0), ("u1-1001", 1001.0)):
                run = {"id": run_id, "start": start, "job": {"name": "cube", "file": "cube.gcode"}, "plan": None,
                       "file": [{"n": 1, "grams": 12.5, "preset": "", "material": "PLA", "colour": "FF0000"}],
                       "trays": [], "late": False, "pct": 100, "name": "cube", "printer": "U1", "printer_id": "u1",
                       "result": "finished", "record": True}
                sp.usage_finish(run, "u1")
        hist = json.loads(sp.HISTORY_FILE.read_text(encoding="utf-8"))
        self.assertEqual(len(hist), 1, [e["id"] for e in hist])


# --- #27: undo after a partial booking ----------------------------------------------------------------------------


class PartialUndoTest(Files):
    def test_booked_rows_of_a_partly_booked_print_can_be_undone(self):
        entry = {"id": "job", "state": "pending", "origin": "http://store.invalid:7912", "rows": [
            {"state": "booked", "slot": 1, "spool": 1, "grams": 10.0, "label": "a"},
            {"state": "open", "slot": 2, "spool": 2, "grams": 4.0, "label": "b"}]}
        sp.USAGE_FILE.write_text(json.dumps({"prints": [entry]}), encoding="utf-8")
        calls = []
        with mock.patch.object(sp, "spoolman_at_least", return_value=True), \
                mock.patch.object(sp, "spoolman_unuse", side_effect=lambda *a: calls.append(a)):
            sp.usage_undo("job")
        self.assertEqual(calls, [(1, 10.0)])
        with sp._usage_lock:
            stored = sp.usage_load()["prints"][0]
        self.assertEqual([r["state"] for r in stored["rows"]], ["undone", "open"])
        self.assertEqual(stored["state"], "pending")   # its open row can still be booked


# --- #9: no Spoolman user name or password in usage.json or history.json -----------------------------------------


class CredentialsTest(Files):
    def entry(self, origin):
        return {"id": "job", "state": "booked", "origin": origin, "time": 1.0, "name": "cube",
                "rows": [{"state": "booked", "slot": 1, "spool": 1, "grams": 10.0, "label": "a"}]}

    def test_a_finished_print_keeps_no_password(self):
        spools = [{"id": 5, "remaining_weight": 800, "filament": {"id": 1, "name": "PLA", "material": "PLA"}}]
        run = {"id": "p-1", "job": {}, "plan": None, "trays": [], "late": False, "pct": 100, "name": "cube",
               "printer": "X", "printer_id": "p", "result": "finished",
               "file": [{"n": 1, "grams": 12.5, "preset": "", "material": "PLA", "colour": "FF0000"}]}
        with mock.patch.object(sp, "plate_spools", return_value=spools), \
                mock.patch.object(sp, "match_spool", return_value=spools[0]), \
                mock.patch.object(sp, "usage_mode", return_value="ask"):
            sp.usage_finish(run, "p")
        text = sp.USAGE_FILE.read_text(encoding="utf-8")
        self.assertNotIn("secret", text)
        self.assertIn("http://store.invalid:7912", text)
        # ...and it is still booked to this Spoolman
        with mock.patch.object(sp, "spoolman_use"):
            sp.usage_book("p-1", None)
        with sp._usage_lock:
            self.assertEqual(sp.usage_load()["prints"][0]["state"], "booked")

    def test_saved_passwords_are_cleaned(self):
        old = "http://user:secret@store.invalid:7912"
        sp.USAGE_FILE.write_text(json.dumps({"prints": [self.entry(old)]}), encoding="utf-8")
        sp.HISTORY_FILE.write_text(json.dumps([self.entry(old)]), encoding="utf-8")
        sp.scrub_origins()
        for path in (sp.USAGE_FILE, sp.HISTORY_FILE):
            self.assertNotIn("secret", path.read_text(encoding="utf-8"), path.name)
        with mock.patch.object(sp, "spool_presets", return_value=[]):
            self.assertTrue(sp.spool_detail(1)["prints"][0]["undo"])   # still this Spoolman's print

    @unittest.skipIf(sys.platform == "win32", "POSIX file modes")
    def test_settings_file_is_private(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(sp, "SETTINGS_FILE", Path(tmp) / "settings.json"):
            sp.save_settings({"spoolman_url": "http://user:secret@store.invalid"})
            self.assertEqual(stat.S_IMODE(os.stat(Path(tmp) / "settings.json").st_mode), 0o600)


# --- #29: the printer's estimate is read again when it may have changed -------------------------------------------


class EstimateCacheTest(unittest.TestCase):
    def setUp(self):
        sp._moonraker._estimates.clear()

    def test_a_failed_read_is_retried_later(self):
        with mock.patch.object(sp._moonraker, "_moon_get", side_effect=OSError("down")), \
                mock.patch.object(sp._moonraker.time, "monotonic", return_value=100.0):
            self.assertIsNone(sp._moonraker.moon_estimate("http://u1", "a.gcode"))
        with mock.patch.object(sp._moonraker, "_moon_get", return_value={"estimated_time": 600}), \
                mock.patch.object(sp._moonraker.time, "monotonic", return_value=100.0 + sp._moonraker.ESTIMATE_RETRY + 1):
            self.assertEqual(sp._moonraker.moon_estimate("http://u1", "a.gcode"), 600)

    def test_a_new_print_of_the_same_name_reads_it_again(self):
        with mock.patch.object(sp._moonraker, "_moon_get", return_value={"estimated_time": 600}):
            sp._moonraker.moon_estimate("http://u1", "a.gcode")
        sp._moonraker.forget_estimates("http://u1")   # the printer went idle: a re-upload may follow
        with mock.patch.object(sp._moonraker, "_moon_get", return_value={"estimated_time": 900}):
            self.assertEqual(sp._moonraker.moon_estimate("http://u1", "a.gcode"), 900)

    def test_poll_forgets_when_not_printing(self):
        status = {"print_stats": {"state": "complete", "filename": "a.gcode"}, "print_task_config": {"x": 1}}
        sp._moonraker._estimates[("http://u1", "a.gcode")] = (600, 0.0)
        with mock.patch.object(sp._moonraker, "_moon_get", return_value={"status": status}), \
                mock.patch.object(sp._moonraker, "moon_report", return_value=({"print": {}}, None)), \
                mock.patch.object(sp._moonraker, "moon_found", return_value=None):
            sp._moonraker.moon_poll("http://u1")
        self.assertEqual(sp._moonraker._estimates, {})


# --- #31: the remembered parent counts when a linked preset is compared -------------------------------------------


class BuildPresetStoreTest(unittest.TestCase):
    def test_build_preset_reads_the_remembered_matches(self):
        store = {"remembered": True}
        with mock.patch.object(sp, "load_matches", return_value=store), \
                mock.patch.object(sp, "choose_parent", return_value=("", "", None)) as choose:
            sp.build_preset({"id": 1}, "n", ("1", "P"), {}, {}, [])
        self.assertIs(choose.call_args[0][4], store)


# --- #24: never a Spoolman id in a message ------------------------------------------------------------------------


class SpoolWordTest(unittest.TestCase):
    def test_unknown_spool_is_not_its_id(self):
        with mock.patch.dict(sp._spool_cache, {"spools": []}):
            word = sp.spool_word(4711)
        self.assertNotIn("4711", word)
        self.assertTrue(word)


# --- #25: a usage notice says how serious it is -------------------------------------------------------------------


class NoticeToneTest(Files):
    def test_tone(self):
        with mock.patch.object(sp, "usage_undo", return_value="Spoolman has the change, but ..."):
            self.assertEqual(sp.usage_action({"type": "usage_undo", "run": "x"})["tone"], "warn")
        with mock.patch.object(sp, "usage_undo", side_effect=OSError("disk")):
            self.assertEqual(sp.usage_action({"type": "usage_undo", "run": "x"})["tone"], "error")
        with mock.patch.object(sp, "usage_undo", return_value=""):
            self.assertEqual(sp.usage_action({"type": "usage_undo", "run": "x"})["notice"], "")


# --- #3: Bambu Cloud declared host-wide ----------------------------------------------------------------------------


class BambuGrantTest(unittest.TestCase):
    def test_bambu_hosts_declared_as_origins(self):
        with mock.patch.object(sp, "presets_settings", return_value={"ofd": False}), \
                mock.patch.object(sp, "get_settings", return_value={}):
            urls = sp.permission_targets()["network_http"]
        for region in sp.BAMBU_HOSTS:
            self.assertIn(sp.permission_origin(sp.BAMBU_HOSTS[region]), urls)   # covers ?offset=&limit= too
            self.assertIn(sp.permission_origin(sp.TFA_HOSTS[region]), urls)


# --- #6: a new Spoolman address is asked about on the UI thread -----------------------------------------------------


class AskOnUiThreadTest(unittest.TestCase):
    def test_settings_test_asks_before_the_worker(self):
        owner = sp.SpoolerPage()
        order = []
        with mock.patch.object(sp, "ask_origin", side_effect=lambda u: order.append(("ask", u)) or True), \
                mock.patch.object(sp, "spawn", side_effect=lambda fn, *a, **k: order.append(("spawn",))):
            owner._check_connection("http://new.invalid:7912", FakeWindow(), "spoolman")
        self.assertEqual(order[0], ("ask", "http://new.invalid:7912"))

    def test_guide_asks_first(self):
        asks = sp.guide_asks()
        with mock.patch.object(sp, "ask_origin", return_value=True) as ask:
            asks["spoolman_save"]({"values": {"url": "http://new.invalid:7912"}})
        ask.assert_called_once_with("http://new.invalid:7912")
        with mock.patch.object(sp, "ask_origin", return_value=True) as ask, \
                mock.patch.object(sp, "get_settings", return_value={"spoolman_url": "http://saved.invalid"}):
            asks["spoolman_check"]({})
        ask.assert_called_once_with("http://saved.invalid")


if __name__ == "__main__":
    unittest.main()
