"""Review round 6 (Neon and Sol, 2026-12-11): each test fails on the code before. No printer or Spoolman is reached."""
import json
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()

A, B = "http://spool-a:7912", "http://spool-b:7912"


class Settings:
    """A settings file in memory: get_settings / save_settings / source follow it."""

    def __init__(self, test, **values):
        self.now = {"spool_source": "spoolman", "spoolman_url": A, **values}
        for p in (mock.patch.object(sp._core, "get_settings", lambda: dict(self.now)),
                  mock.patch.object(sp._core, "save_settings", self.save),
                  mock.patch.object(sp._sources, "source", lambda: "spoolman")):
            p.start()
            test.addCleanup(p.stop)

    def save(self, settings):
        self.now = dict(settings)
        return True


# --- AMS: two trays that match a slot equally are a tie; Spooler never guesses (owner, 2026-12-11) -------------------

RED0 = {"key": 0, "tray_type": "PLA", "tray_color": "FF0000FF", "tag_uid": "AA"}
RED1 = {"key": 1, "tray_type": "PLA", "tray_color": "FF0000FF", "tag_uid": "BB"}
BLUE = {"key": 2, "tray_type": "PLA", "tray_color": "0000FFFF", "spool_id": 7}
RED_ITEM = {"n": 1, "grams": 10.0, "preset": "", "material": "PLA", "colour": "FF0000"}
BLUE_ITEM = {"n": 3, "grams": 20.0, "preset": "", "material": "PLA", "colour": "0000FF"}


class AmsTieTest(unittest.TestCase):
    def test_two_used_trays_of_one_colour_are_a_tie(self):
        run = {"trays": [RED0, RED1, BLUE], "used": [0, 1, 2]}
        self.assertIsNone(sp._rfid.run_tray(run, RED_ITEM, 3), "not the slot's position: the user picks")
        self.assertIs(sp._rfid.run_tray(run, BLUE_ITEM, 3), BLUE, "the one fitting tray is still found")

    def test_a_tie_books_nothing_until_the_user_picks(self):
        run = {"id": "r1", "printer": "X1C", "printer_id": "p1", "name": "cube", "result": "finished", "pct": 100,
               "trays": [RED0, RED1, BLUE], "used": [0, 1, 2], "file": [RED_ITEM, dict(RED_ITEM, n=2), BLUE_ITEM],
               "job": {}, "start": 1000.0}
        spools = [{"id": 7}]
        store = {"prints": [], "active": {}, "last": {}, "done": []}
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(A, 1)), \
                mock.patch.object(sp._plate_check, "plate_spools", return_value=spools), \
                mock.patch.object(sp._printers, "printers_cfg", return_value=[]), \
                mock.patch.object(sp._netprinters, "usage_load", return_value=store), \
                mock.patch.object(sp._netprinters, "usage_save"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="auto"), \
                mock.patch.object(sp._rfid, "_link_kind", return_value="bambu"), \
                mock.patch.object(sp._editor, "usage_book", return_value="") as book:
            sp._rfid.usage_finish(run, "p1", fetch=False)
        rows = store["prints"][0]["rows"]
        self.assertEqual([r["spool"] for r in rows], [None, None, 7], "the tied slots wait for a pick")
        book.assert_not_called()
        self.assertEqual(store["prints"][0]["state"], "pending", "the whole print waits in Recent bookings")


# --- a restart mid-print: a report naming the print but not its file yet is the same print ---------------------------


class RestartRecoveryTest(unittest.TestCase):
    def test_partial_first_report_keeps_the_saved_run(self):
        run = {"id": "r1", "job": sp._rfid.job_ident({"subtask_name": "A", "gcode_file": "a.gcode"}), "pct": 40,
               "file": None, "trays": [], "plan": None, "name": "A"}
        state = {"name": "MK4", "link": "p1", "units": {}, "ext": {}, "loaded": True, "fresh": True, "run": run,
                 "job": {"gcode_state": "RUNNING", "mc_percent": 45, "subtask_name": "A", "gcode_file": ""}}
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="auto"), \
                mock.patch.object(sp._netprinters, "usage_load", return_value={"active": {}, "last": {}, "prints": [], "done": []}), \
                mock.patch.object(sp._netprinters, "take_plan", return_value=None):
            events = sp._rfid.usage_track("p1", state, True)
        self.assertNotIn("end", [e[0] for e in events], "not closed as unknown and started again")
        self.assertEqual(state["run"]["id"], "r1")
        self.assertEqual(state["run"]["job"]["file"], "a.gcode", "the file name it knew is kept")

    def test_a_reprint_while_closed_is_another_print(self):
        # Bambu LAN: no task ids, the same file printed again; only the start time tells them apart.
        old = sp._rfid.job_ident({"subtask_name": "A", "gcode_file": "a.gcode", "gcode_start_time": "100"})
        run = {"id": "r1", "job": old, "pct": 100, "file": None, "trays": [], "plan": None, "name": "A"}
        state = {"name": "X1C", "link": "p1", "units": {}, "ext": {}, "loaded": True, "fresh": True, "run": run,
                 "job": {"gcode_state": "RUNNING", "mc_percent": 30, "subtask_name": "A", "gcode_file": "a.gcode",
                         "gcode_start_time": "900"}}
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="auto"), \
                mock.patch.object(sp._netprinters, "usage_load", return_value={"active": {}, "last": {}, "prints": [], "done": []}), \
                mock.patch.object(sp._netprinters, "take_plan", return_value=None):
            events = sp._rfid.usage_track("p1", state, True)
        self.assertEqual([e[0] for e in events][:1], ["end"], "the saved run is closed apart")
        self.assertNotEqual(state["run"]["id"], "r1")


# --- card actions: checked against the server their writes go to -------------------------------------------------------


class CardOriginTest(unittest.TestCase):
    def setUp(self):
        self.settings = Settings(self)
        self.sent = []
        p = mock.patch.object(sp._sources, "_spoolman_open", lambda url, path, method, body: self.sent.append(url) or {})
        p.start()
        self.addCleanup(p.stop)

    def moving_check(self):
        real = sp._editor.stale_list

        def check(data, *args, **kwargs):
            stale = real(data, *args, **kwargs)
            self.settings.now["spoolman_url"] = B   # Settings moved right after the check
            return stale
        return mock.patch.object(sp._editor, "stale_list", check)

    def test_use_never_reaches_the_new_server(self):
        gen = sp._spoolman_sync.current_origin()[1]
        with self.moving_check():
            result = sp._editor.spool_action({"action": "use", "id": 5, "grams": 30, "origin": gen})
        self.assertNotIn(B, self.sent, "server A's spool 5 is not B's")
        self.assertFalse(result["ok"])

    def test_usage_book_never_reaches_the_new_server(self):
        gen = sp._spoolman_sync.current_origin()[1]
        pins = []
        with self.moving_check(), mock.patch.object(sp._editor, "usage_book",
                                                    lambda run, rows: pins.append(getattr(sp._spoolman_sync._op, "origin", None)) or ""), \
                mock.patch.object(sp._netprinters, "usage_state", return_value={}):
            sp._stats.usage_action({"type": "usage_book", "run": "r1", "rows": [], "origin": gen})
        self.assertEqual(len(pins), 1)
        # The booking runs inside the pin the check was made against, so its writes raise OriginChanged, never reach B.
        self.assertIsNotNone(pins[0], "booked inside the checked pin")
        self.assertEqual(pins[0][1], gen)
        self.assertFalse(sp._spoolman_sync.origin_live(pins[0]))


class MoonConfirmOriginTest(unittest.TestCase):
    def test_confirmation_ask_names_the_list_origin(self):
        posted = []
        with mock.patch.object(sp._editor, "stale_list", return_value=False), \
                mock.patch.object(sp._moonraker, "moon_set_spool", return_value={"ok": False, "confirm": True, "text": "x"}), \
                mock.patch.object(sp._live_updates, "live_snapshot", return_value={}), \
                mock.patch.object(sp._netprinters, "usage_state", return_value={}), \
                mock.patch.object(sp._filament_profiles, "spawn", lambda fn: fn()):
            sp._moonraker.start_moon_spool({"id": "sv", "spool": 8, "origin": 3}, posted.append)
        self.assertEqual(posted[0]["origin"], 3, "the page's confirmed resend names the list the spool came from")


# --- a Klipper printer printing when OrcaSlicer starts: its booking rule is still read once ---------------------------


class KlipperBusyAtStartTest(unittest.TestCase):
    def test_first_poll_reads_book_ok_while_printing(self):
        stop = mock.Mock(is_set=lambda: False, wait=lambda t: None)
        doc = {"print": {"gcode_state": "RUNNING"}}
        with mock.patch.object(sp._live_updates, "_live_active", return_value=False), \
                mock.patch.object(sp._anycubic, "printer_kind", return_value="moonraker"), \
                mock.patch.object(sp._peers, "kobra_holds", return_value=None), \
                mock.patch.object(sp._moonraker, "set_saved_key"), \
                mock.patch.object(sp._moonraker, "moon_poll", return_value=(doc, False)), \
                mock.patch.object(sp._moonraker, "moon_book_ok", return_value=True) as book_ok, \
                mock.patch.object(sp._moonraker, "moon_mark"), \
                mock.patch.object(sp._live_updates, "live_apply"), \
                mock.patch.object(sp._live_updates, "_local_sync") as local_sync, \
                mock.patch.object(sp._live_updates, "_link_done"), \
                mock.patch.dict(sp._live_updates._live["printers"], {}, clear=True), \
                mock.patch.dict(sp._live_updates._live["links"], {}, clear=True):
            sp._anycubic._moon_run("auto-k", {"ip": "http://k.invalid", "name": "K"}, stop)
            self.assertTrue(sp._live_updates._live["printers"]["auto-k"]["book_ok"])
        book_ok.assert_called_once()
        local_sync.assert_called_once()


# --- a refresh that outlives a switch to Bambu Cloud builds no presets from Bambu's spools -----------------------------


class BambuSwitchPresetsTest(unittest.TestCase):
    def test_no_presets_from_bambu_spools(self):
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(sp._sources.BAMBU_KEY, 9)), \
                mock.patch.object(sp._sources, "load_spools", return_value={"ok": True, "spools": [{"id": "b1"}]}), \
                mock.patch.object(sp._peers, "profile_sync") as sync:
            result = sp._peers.load_spools_synced({"printers": []})
        sync.assert_not_called()
        self.assertTrue(result["ok"])


# --- the plugin manager refusing a save: the next sync doesn't take its old copy for a new edit ------------------------


class ConfigSaveRefusedTest(unittest.TestCase):
    def test_refused_save_keeps_the_last_synced_copy(self):
        settings = {"low_stock_grams": 50}   # changed in Spooler; the plugin manager still holds 100
        stored = {"low_stock_grams": 100}

        class Capability:
            ok = False

            def get_config(self):
                return json.dumps(stored)

            def save_config(self, text):
                if self.ok:
                    stored.clear()
                    stored.update(json.loads(text))
                return self.ok
        cap = Capability()
        with mock.patch.object(sp._core, "get_settings", lambda: dict(settings)), \
                mock.patch.object(sp._core, "save_settings", lambda s: settings.update(s) or True), \
                mock.patch.object(sp._capabilities, "auto_keep_check"), \
                mock.patch.dict(sp._core._config, {"last": {"low_stock_grams": 100}}):
            sp._core.sync_config(cap)   # refused
            sp._core.sync_config(cap)   # refused again: OrcaSlicer still holds 100
            self.assertEqual(settings["low_stock_grams"], 50, "Spooler's own change is not undone")
            cap.ok = True
            sp._core.sync_config(cap)
        self.assertEqual(stored["low_stock_grams"], 50, "saved once the plugin manager takes it")


if __name__ == "__main__":
    unittest.main()
