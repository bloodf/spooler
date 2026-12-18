"""Review round 5 (Neon and Sol, 2026-12-10): each test fails on the code before. No printer or Spoolman is reached."""
import json
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()

A, B = "http://a.invalid", "http://b.invalid"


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


# --- Send to Spoolman goes only to the server its edits and spool were read for --------------------------------------


class SendOriginTest(unittest.TestCase):
    def setUp(self):
        self.settings = Settings(self)

    def test_moved_before_the_worker_ran(self):
        origin = sp._spoolman_sync.current_origin()
        self.settings.now["spoolman_url"] = B
        with mock.patch.object(sp._spoolman_sync, "_send_changes") as send:
            with self.assertRaises(sp._spoolman_sync.OriginChanged):
                sp._spoolman_sync.send_changes("X", {}, {}, (7, "U1"), origin)
        send.assert_not_called()
        self.assertIsNone(getattr(sp._spoolman_sync._op, "origin", None), "the pin ends with the send")

    def test_page_holding_the_old_list(self):
        posted = []
        gen = sp._spoolman_sync.current_origin()[1]
        with mock.patch.object(sp._moonraker, "refresh_snapshot", return_value={"snapshot": True}), \
                mock.patch.object(sp._spoolman_sync, "chosen_changes") as chosen, \
                mock.patch.object(sp._filament_profiles, "spawn") as spawn:
            sp._spoolman_sync.start_send(posted.append, chosen={"spool": 1, "preset": "P", "origin": gen - 1})
        chosen.assert_not_called()
        spawn.assert_not_called()
        self.assertFalse(posted[0]["ok"])


# --- the Printer tab's save and slice fills: slots only for the server they were picked from -------------------------


class PrinterOriginTest(unittest.TestCase):
    PRINTER = {"id": "p1", "name": "MK4", "type": "prusalink", "ip": "http://10.0.0.5", "units": [{"kind": "tool", "slots": ["5"]}]}

    def setUp(self):
        self.settings = Settings(self, printers={"spoolman": []})
        for p in (mock.patch.object(sp._live_updates, "prune_codes"), mock.patch.object(sp._live_updates, "_local_sync"),
                  mock.patch.object(sp._printers, "ask_net_origins"), mock.patch.object(sp._moonraker, "_auto_printers", [])):
            p.start()
            self.addCleanup(p.stop)

    def saved(self):
        return (self.settings.now.get("printers") or {}).get("spoolman")

    def test_printers_drawn_for_an_older_source(self):
        gen = sp._spoolman_sync.current_origin()[1]
        self.assertFalse(sp._printers.save_from_page({"printers": [self.PRINTER], "origin": None, "cfg_origin": gen - 1}))
        self.assertEqual(self.saved(), [], "an empty list's page (origin null) with old printers saves nothing")
        self.assertTrue(sp._printers.save_from_page({"printers": [self.PRINTER], "origin": None, "cfg_origin": gen}))
        self.assertEqual(len(self.saved()), 1)

    def test_settings_moved_before_the_locked_write(self):
        rev = sp._printers._printers_rev["n"]
        self.settings.now["spoolman_url"] = B
        sp._printers.save_printers([self.PRINTER], origin=A)
        self.assertEqual(self.saved(), [], "server A's slots never saved as server B's")
        self.assertGreater(sp._printers._printers_rev["n"], rev, "the page redraws")

    def test_printer_state_names_its_origin(self):
        self.assertEqual(sp._printers.printer_state()["printers_origin"], sp._spoolman_sync.current_origin()[1])

    def test_refused_page_save_answers_with_the_saved_printers(self):
        window = sp.SpoolerWindow.__new__(sp.SpoolerWindow)
        posted = []
        window._post = posted.append
        gen = sp._spoolman_sync.current_origin()[1]
        with mock.patch.object(sp._printers, "live_message", return_value={"type": "live"}):
            window.on_message({"type": "printers", "printers": [], "origin": gen - 1})
        self.assertEqual(posted, [{"type": "live"}])


# --- live links read only the current server's cached spools -------------------------------------------------------


class CachedSpoolsTest(unittest.TestCase):
    def test_other_servers_cache(self):
        Settings(self, spoolman_url=B)
        sp._spoolman_sync.current_origin()
        with mock.patch.dict(sp._core._spool_cache, {"url": A, "time": 0.0, "spools": [{"id": 5}]}):
            self.assertEqual(sp._core.current_spools(), [])
            sp._core._spool_cache.update(url=B)
            self.assertEqual(sp._core.current_spools(), [{"id": 5}])

    def test_bambu_read_after_a_move_not_cached(self):
        Settings(self)
        origin = sp._spoolman_sync.current_origin()
        with mock.patch.dict(sp._core._spool_cache, {"url": "", "time": 0.0, "spools": []}), \
                mock.patch.object(sp._sources, "bambu_fetch", return_value={"ok": True, "auth": {"account": "x"}, "spools": [{"id": 1}]}), \
                mock.patch.object(sp._sources, "heard"), mock.patch.object(sp._spoolman_sync._op, "origin", (origin[0], origin[1] - 1), create=True):
            sp._sources.get_bambu_spools()
            self.assertEqual(sp._core._spool_cache["spools"], [])


# --- waiting calibration prompts belong to the server they were made for -------------------------------------------


class CalibrationOriginTest(unittest.TestCase):
    def setUp(self):
        self.settings = Settings(self)
        for p in (mock.patch.object(sp._plate_check, "push_notice"), mock.patch.object(sp._plate_check, "send_plate_message")):
            p.start()
            self.addCleanup(p.stop)

    def test_hidden_on_another_server(self):
        sp._spoolman_sync.offer_calibration("PLA", {"pressure_advance": ("0.03", "0.02")})
        self.assertEqual([a["name"] for a in sp._spoolman_sync.calibration_asks()], ["PLA"])
        self.settings.now["spoolman_url"] = B
        self.assertEqual(sp._spoolman_sync.calibration_asks(), [], "server A's prompt is not B's")
        posted = []
        sp._spoolman_sync.answer_calibration({"type": "calibration_save", "name": "PLA"}, posted.append)
        self.assertTrue(all(p.get("text", "") == "" for p in posted if p["type"] == "sent"), "nothing sent to B")
        sp._spoolman_sync.offer_calibration("PETG", {"pressure_advance": ("0.05", "0.04")})
        self.settings.now["spoolman_url"] = A
        self.assertEqual([a["name"] for a in sp._spoolman_sync.calibration_asks()], ["PLA"], "back on A: still waiting")

    def test_failed_send_after_a_move_not_kept_as_the_new_servers(self):
        sp._spoolman_sync.offer_calibration("PLA", {"pressure_advance": ("0.03", "0.02")})

        def start_send(post, edits=None, auto=False, colours=False):
            self.settings.now["spoolman_url"] = B   # Settings moved while it was sent
            post({"type": "sent", "ok": False, "text": "moved"})
        with mock.patch.object(sp._spoolman_sync, "start_send", start_send):
            sp._spoolman_sync.answer_calibration({"type": "calibration_save", "name": "PLA"}, lambda _: None)
        self.assertEqual(sp._spoolman_sync.calibration_asks(), [])

    def test_saved_before_origins_were_noted(self):
        self.settings.now["calibration_asks"] = {"PLA": {"pressure_advance": ["0.03", "0.02"]}}
        self.assertEqual(len(sp._spoolman_sync.calibration_asks()), 1)


# --- prints: one run per print, files kept for the end, a link restart keeps the new link's state --------------------


class PrintTrackingTest(unittest.TestCase):
    def track(self, state, run):
        store = {"active": {"p1": run}, "last": {}, "prints": [], "done": []}
        state["loaded"], state["run"] = True, run
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="auto"), \
                mock.patch.object(sp._netprinters, "usage_load", return_value=store), \
                mock.patch.object(sp._netprinters, "take_plan", return_value=None):
            return sp._rfid.usage_track("p1", state, True)

    def state(self, name, file):
        return {"name": "MK4", "link": "p1", "units": {}, "ext": {},
                "job": {"gcode_state": "RUNNING", "mc_percent": 20, "subtask_name": name, "gcode_file": file}}

    def tracked(self, name, file):
        return {"id": "r1", "job": sp._rfid.job_ident({"subtask_name": name, "gcode_file": file}), "pct": 40, "file": [{"g": 15}],
                "trays": [], "plan": None, "name": name}

    def test_another_print_running_closes_the_tracked_one(self):
        events = self.track(self.state("B", "b.gcode"), self.tracked("A", "a.gcode"))
        kinds = [e[0] for e in events]
        self.assertEqual(kinds[0], "end", "print A is closed apart")
        self.assertIn("start", kinds, "print B gets its own run")
        self.assertNotEqual(next(e for e in events if e[0] == "start")[2]["id"], "r1")

    def test_finished_report_after_a_drop_books_it_as_finished(self):
        state = self.state("", "")
        state["job"]["gcode_state"], state["fresh"] = "FINISH", True   # PrusaLink drops the finished job
        events = self.track(state, self.tracked("A", "a.gcode"))
        ends = [e for e in events if e[0] == "end"]
        self.assertEqual([e[2]["result"] for e in ends], ["finished"], "not closed as unknown")
        self.assertNotIn("missed", [e[0] for e in events])

    def test_a_file_name_filled_in_later_is_the_same_print(self):
        events = self.track(self.state("A", "a.gcode"), self.tracked("A", ""))
        self.assertNotIn("end", [e[0] for e in events])

    def test_finished_prusalink_print_keeps_its_file(self):
        job = sp._rfid.job_ident({"subtask_name": "A", "gcode_file": "/usb/a.gcode"})
        with mock.patch.dict(sp._live_updates._live["printers"], {"p1": {"download": "/usb/a.gcode", "download_job": job}}, clear=True), \
                mock.patch.object(sp._netprinters, "net_poll", return_value={"gcode_state": "FINISH"}), \
                mock.patch.object(sp._netprinters, "net_doc", return_value=({"print": {}}, False)), \
                mock.patch.object(sp._live_updates, "live_apply"), mock.patch.object(sp._live_updates, "_live_active", side_effect=[True, False]), \
                mock.patch.object(sp._printers, "printers_cfg", return_value=[]), mock.patch.object(sp._core, "current_spools", return_value=[]):
            sp._netprinters._net_run("p1", {"name": "MK4", "kind": "prusalink", "ip": "http://10.0.0.5"}, mock.Mock(is_set=lambda: False, wait=lambda t: None))
            self.assertEqual(sp._live_updates._live["printers"]["p1"]["download"], "/usb/a.gcode")

    def test_stopped_link_leaves_the_new_links_state(self):
        old, new = mock.Mock(), mock.Mock()
        with mock.patch.dict(sp._live_updates._local, {"p1": {"stop": new}}, clear=True), \
                mock.patch.dict(sp._live_updates._live["printers"], {"p1": {"run": "new"}}, clear=True):
            sp._live_updates.drop_stopped("p1", old)
            self.assertIn("p1", sp._live_updates._live["printers"])
            sp._live_updates.drop_stopped("p1", new)
            self.assertNotIn("p1", sp._live_updates._live["printers"])


class KlipperFirstPollTest(unittest.TestCase):
    def test_polls_once_with_the_tab_closed(self):
        stop = mock.Mock(is_set=lambda: False, wait=lambda t: None)
        with mock.patch.object(sp._live_updates, "_live_active", return_value=False), \
                mock.patch.object(sp._anycubic, "printer_kind", return_value="moonraker"), \
                mock.patch.object(sp._peers, "kobra_holds", return_value=None), \
                mock.patch.object(sp._moonraker, "set_saved_key"), \
                mock.patch.object(sp._moonraker, "moon_poll", side_effect=OSError("off")) as poll, \
                mock.patch.object(sp._live_updates, "_link_done"):
            sp._anycubic._moon_run("auto-k", {"ip": "http://k.invalid", "name": "K"}, stop)
        poll.assert_called_once()


# --- small ones ---------------------------------------------------------------------------------------------------


class SmallFixesTest(unittest.TestCase):
    def test_numeric_pa_model_is_not_a_model(self):
        self.assertFalse(sp._filament_profiles._one_value("adaptive_pressure_advance_model", 0))

    def test_profile_sync_never_raises(self):
        with mock.patch.object(sp._filament_profiles, "profile_files", side_effect=TypeError("x")), \
                mock.patch.object(sp._filament_profiles, "_orca_data_dir", return_value=None):
            self.assertIn("error", sp._peers.profile_sync([], {"printers": []}))

    def test_bracketed_print_host(self):
        self.assertEqual(sp._moonraker.moon_base("[::1"), "")

    def test_restore_defaults_resets_the_refresh(self):
        with mock.patch.object(sp._core, "get_settings", return_value={"spoolman_refresh_s": 300, "spoolman_url": "http://u:p@a.invalid"}):
            cfg = sp._core.default_config()
        self.assertEqual(cfg["spoolman_refresh_s"], sp._core.REFRESH_DEFAULT)
        self.assertEqual(cfg["spoolman_url"], "http://a.invalid", "no password in the plugin manager")

    def test_heartbeat_keeps_the_read_time(self):
        with mock.patch.object(sp._peers, "_handle", return_value=mock.Mock()), \
                mock.patch.dict(sp._peers._peer, {"caps": {}}):
            sp._peers.publish_source(("http://a.invalid", 1), [{"id": 1}], 0)
            ts = sp._peers._peer["caps"]["spool_source"]["ts"]
            with mock.patch.object(sp._peers.time, "time", return_value=ts + 60):
                sp._peers.publish_source(("http://a.invalid", 1), None, 0)
            self.assertEqual(sp._peers._peer["caps"]["spool_source"]["ts"], ts)

    def test_permission_grant_clears_refused_reads(self):
        with mock.patch.object(orca, "request_permissions", create=True), \
                mock.patch.object(sp._capabilities, "permission_targets", return_value={}):
            sp._core._denied_reads.add(sp._core.SETTINGS_FILE)
            sp._capabilities.request_permissions()
        self.assertNotIn(sp._core.SETTINGS_FILE, sp._core._denied_reads)

    def test_test_button_never_stays_busy(self):
        window = sp.SpoolerWindow.__new__(sp.SpoolerWindow)
        window._testing, window._queued_test = False, None
        view = mock.Mock(is_open=lambda: True, post=mock.Mock(side_effect=RuntimeError("closed")))
        with mock.patch.object(sp._sources, "ping", return_value={"ok": True}), mock.patch.object(sp._sources, "heard"), \
                mock.patch.object(sp._core, "ask_origin"), mock.patch.object(sp._filament_profiles, "spawn", lambda fn: fn()):
            try:
                window._check_connection("http://a.invalid", view, "spoolman")
            except RuntimeError:
                pass
        self.assertFalse(window._testing)


class PluginManagerConfigTest(unittest.TestCase):
    def sync(self, settings, stored, last):
        saved = {}

        class Capability:
            def get_config(self):
                return json.dumps(stored)

            def save_config(self, text):
                saved["text"] = text
                return True
        with mock.patch.object(sp._core, "get_settings", lambda: dict(settings)), \
                mock.patch.object(sp._core, "save_settings", lambda s: settings.update(s) or True), \
                mock.patch.object(sp._capabilities, "auto_keep_check"), mock.patch.dict(sp._core._config, {"last": last}):
            sp._core.sync_config(Capability())
        return settings, saved.get("text")

    def test_only_what_changed_there_is_taken(self):
        last = {"low_stock_grams": 100, "auto_keep_slots": False}
        settings = {"low_stock_grams": 100, "auto_keep_slots": True}   # saved in Spooler since the last sync
        settings, _ = self.sync(settings, {"low_stock_grams": 50, "auto_keep_slots": False}, last)
        self.assertEqual((settings["low_stock_grams"], settings["auto_keep_slots"]), (50, True))

    def test_password_stays_in_spoolers_file(self):
        settings, text = self.sync({"spoolman_url": "http://u:p@a.invalid"}, {}, None)
        self.assertNotIn("u:p", text)
        settings, _ = self.sync(settings, json.loads(text), None)
        self.assertEqual(settings["spoolman_url"], "http://u:p@a.invalid", "the stripped copy never overwrites it")


if __name__ == "__main__":
    unittest.main()
