"""Review round 3 (Neon and Astra, 2026-12-09): each test fails on the code before."""
import threading
import time
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()

ITEM = {"n": 1, "grams": 10.0, "preset": "", "material": "PLA", "colour": "FF0000"}


def spool(sid, material="PLA", colour="FF0000"):
    return {"id": sid, "filament": {"material": material, "color_hex": colour, "name": "PLA"}, "remaining_weight": 500}


class Book(unittest.TestCase):
    RUN = {"id": "r", "file": [ITEM], "plan": None, "job": {}, "pct": 100, "result": "finished", "printer": "K",
           "printer_id": "k1", "name": "x", "late": False}

    def finish(self, run, origin="http://a.invalid", spools=None, mode="ask"):
        store = {"prints": [], "done": [], "active": {}}
        with mock.patch.object(sp, "usage_load", return_value=store), mock.patch.object(sp, "usage_save"), \
                mock.patch.object(sp, "current_origin", return_value=(origin, 1)), \
                mock.patch.object(sp, "plate_spools", return_value=spools or [spool(5)]), \
                mock.patch.object(sp, "usage_mode", return_value=mode), mock.patch.object(sp, "hist_note"), \
                mock.patch.object(sp._editor, "usage_book", return_value="") as book:
            sp.usage_finish(dict(run))
        return store["prints"][0], book


# --- a print started under one Spoolman is never booked against another ------------------------------------------


class OriginKeptTest(Book):
    TRAYS = [{"key": 0, "tray_type": "PLA", "tray_color": "FF0000FF"}]

    def test_run_notes_its_spoolman_when_it_starts(self):
        state = {"name": "K", "link": "k1", "units": {0: {0: {"tray_type": "PLA"}}}, "ext": {}, "loaded": True,
                 "job": {"gcode_state": "RUNNING", "mc_percent": 1, "subtask_name": "cube"}}
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="ask"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=("http://a.invalid", 1)), \
                mock.patch.object(sp._rfid, "_peek_usage", return_value={"active": {}, "last": {}, "prints": []}):
            events = sp.usage_track("k1", state, True)
        start = next(e for e in events if e[0] == "start")
        self.assertEqual(start[2]["origin"], "http://a.invalid")

    def test_server_changed_mid_print_books_nothing_on_the_new_one(self):
        entry, book = self.finish(dict(self.RUN, trays=self.TRAYS, used=[0], origin="http://a.invalid"),
                                  origin="http://b.invalid", mode="auto")
        self.assertEqual(entry["origin"], "http://a.invalid", "kept for the server the trays belong to")
        self.assertEqual([r["spool"] for r in entry["rows"]], [None], "no spool of the other server picked")
        book.assert_not_called()

    def test_same_server_books_as_before(self):
        entry, book = self.finish(dict(self.RUN, trays=self.TRAYS, used=[0], origin="http://a.invalid"), mode="auto")
        self.assertEqual(entry["origin"], "http://a.invalid")
        book.assert_called_once()

    def test_run_without_a_noted_server_books_as_before(self):
        entry, book = self.finish(dict(self.RUN, trays=self.TRAYS, used=[0], origin=""), mode="auto")
        self.assertEqual(entry["origin"], "http://a.invalid")
        book.assert_called_once()

    def test_book_refused_on_the_other_server(self):
        entry, _ = self.finish(dict(self.RUN, trays=self.TRAYS, used=[0], origin="http://a.invalid"),
                               origin="http://b.invalid")
        store = {"prints": [entry], "done": [], "active": {}}
        with mock.patch.object(sp._netprinters, "usage_load", return_value=store), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=("http://b.invalid", 1)), \
                mock.patch.object(sp._plate_check, "plate_spools", return_value=[spool(5)]), \
                mock.patch.object(sp._spoolman_sync, "spoolman_call") as call:
            notice = sp._editor.usage_book(entry["id"], [{"slot": 1, "spool": 5}])
        self.assertEqual(notice, sp._i18n.tr(sp._editor.ORIGIN_TEXT))
        call.assert_not_called()


# --- every toolhead a printer reports is kept for booking, not only the first four ---------------------------------


class ManyToolheadsTest(Book):
    def test_loaded_keeps_all_toolheads(self):
        heads = {i: {"id": str(i), "tray_type": "PLA", "tray_color": "FF0000FF"} for i in range(6)}
        trays = sp._loaded({"units": {0: heads}, "ext": {}})
        self.assertEqual([t["key"] for t in trays], list(range(6)))

    def test_fifth_toolhead_books_its_own_spool(self):
        heads = {i: {"id": str(i), "tray_type": "PLA", "tray_color": "FF0000FF", "tag_uid": f"{i:016X}"} for i in range(6)}
        trays = sp._loaded({"units": {0: heads}, "ext": {}})
        tray = sp.run_tray({"trays": trays, "used": [5]}, dict(ITEM, n=6), 1)
        self.assertEqual(tray["key"], 5)

    def test_ams_units_stay_four_each(self):
        trays = sp._loaded({"units": {0: {0: {}}, 1: {2: {}}}, "ext": {}})
        self.assertEqual([t["key"] for t in trays], list(range(8)))


# --- Moonraker's M73 progress counts for a cancelled print's share ------------------------------------------------


class M73ProgressTest(unittest.TestCase):
    def test_display_progress_used_for_mc_percent(self):
        out = sp._moonraker.moon_progress({"print_stats": {"state": "cancelled", "filename": "a.gcode"},
                                           "display_status": {"progress": 0.5}})
        self.assertEqual(out["mc_percent"], 50)

    def test_file_position_still_wins(self):
        out = sp._moonraker.moon_progress({"print_stats": {"state": "printing"}, "virtual_sdcard": {"progress": 0.25},
                                           "display_status": {"progress": 0.5}})
        self.assertEqual(out["mc_percent"], 25)


# --- an ended print's job file is read once, not again in usage_finish ---------------------------------------------


class EndFetchOnceTest(unittest.TestCase):
    def test_failed_read_not_repeated(self):
        store = {"prints": [], "done": [], "active": {}}
        with mock.patch.object(sp._rfid, "_try_fetch", return_value=None) as fetched, \
                mock.patch.object(sp._netprinters, "usage_load", return_value=store), \
                mock.patch.object(sp._rfid, "_store"):
            sp._end("p1", {"id": "r-1", "result": "finished", "job": {"name": "cube"}, "plan": None, "pct": 100,
                           "printer": "X", "name": "cube"})
        fetched.assert_called_once()


# --- a refused job-file certificate stays on the card while the status link is live -------------------------------


class FtpsCertRefusedTest(unittest.TestCase):
    def setUp(self):
        self.addCleanup(sp._live_updates._cert_refused.clear)
        self.addCleanup(sp._live["links"].pop, "b1", None)
        self.addCleanup(sp._local.pop, "b1", None)
        sp._local["b1"] = {"link": {"ip": "printer.invalid", "serial": "S", "code": "c", "name": "X1"},
                           "stop": threading.Event(), "thread": mock.Mock()}

    def refuse(self):
        with mock.patch.object(sp._rfid, "fetch_job", side_effect=sp._live_updates.CertChanged("changed")):
            return sp._rfid._try_fetch("b1", {"name": "cube"})

    def test_status_report_does_not_hide_the_refusal(self):
        self.assertIsNone(self.refuse())
        sp._live["links"]["b1"] = "live"   # the MQTT link's next report
        self.assertEqual(sp.live_snapshot()["links"]["b1"], "cert")

    def test_manual_refresh_and_trust_clear_it(self):
        self.refuse()
        sp._live_updates.recheck_links()
        sp._live["links"]["b1"] = "live"
        self.assertEqual(sp.live_snapshot()["links"]["b1"], "live")

    def test_removed_printer_drops_the_refusal(self):
        self.refuse()
        with mock.patch.object(sp._printers, "printers_cfg", return_value=[]), \
                mock.patch.object(sp._live_updates, "read_codes", return_value={}):
            sp._live_updates._local_sync_locked()
        self.assertNotIn("b1", sp._live_updates._cert_refused)

    def test_job_fetch_stops_retrying(self):
        with sp._live_lock:
            sp._live["printers"]["b1"] = {"name": "X1", "units": {}, "ext": {}, "time": 0.0,
                                          "run": {"id": "r1", "job": {"name": "cube"}}}
        self.addCleanup(lambda: sp._live["printers"].pop("b1", None))
        with mock.patch.object(sp._rfid, "fetch_job", side_effect=sp._live_updates.CertChanged("changed")) as fetch, \
                mock.patch.object(sp._rfid.time, "sleep") as slept:
            sp._rfid._job_fetch("b1", "r1")
        fetch.assert_called_once()
        slept.assert_not_called()


# --- the timed read does not reconnect refused printers; the Refresh button does ----------------------------------


class AutoRefreshTest(unittest.TestCase):
    def test_timed_read_leaves_links(self):
        window = sp.SpoolerWindow()
        with mock.patch.object(window, "_push_data"), mock.patch.object(sp._live_updates, "recheck_links") as recheck, \
                mock.patch.object(sp._filament_profiles, "spawn") as spawn:
            window.on_message({"type": "refresh"})
            self.assertEqual(recheck.call_count, 0)
            window.on_message({"type": "refresh", "manual": True})
        self.assertEqual(recheck.call_count, 1)
        spawn.assert_not_called()   # the once-a-session scrub belongs to "ready" only


# --- the slicing thread never waits for a booking -----------------------------------------------------------------


class PlanNeverWaitsTest(unittest.TestCase):
    def test_usage_plan_does_not_wait_for_a_booking(self):
        held, release = threading.Event(), threading.Event()

        def booking():
            with sp._usage_lock.thread:
                held.set()
                release.wait(5)
        worker = threading.Thread(target=booking)
        worker.start()
        held.wait(5)
        try:
            with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                    mock.patch.object(sp._live_updates, "_local_sync"):
                done = threading.Thread(target=sp._netprinters.usage_plan, args=([dict(ITEM)],))
                start = time.monotonic()
                done.start()
                done.join(2)
                self.assertFalse(done.is_alive(), "usage_plan waited for the booking's lock")
                self.assertLess(time.monotonic() - start, 2)
        finally:
            release.set()
            worker.join(5)


# --- a network printer's address is asked for before its link starts ----------------------------------------------


class AskBeforeLinkTest(unittest.TestCase):
    def test_origin_asked_before_the_link_starts(self):
        order = []
        with mock.patch.object(sp._core, "update_settings"), mock.patch.object(sp._moonraker, "rename_auto"), \
                mock.patch.object(sp._live_updates, "prune_codes"), \
                mock.patch.object(sp._printers, "ask_net_origins", side_effect=lambda: order.append("ask")), \
                mock.patch.object(sp._live_updates, "_local_sync", side_effect=lambda: order.append("sync")):
            sp._printers.save_printers([], ask=True)
        self.assertEqual(order, ["ask", "sync"])

    def test_page_save_asks(self):
        window = sp.SpoolerWindow()
        with mock.patch.object(sp._printers, "save_printers") as save, mock.patch.object(sp._printers, "ask_net_origins"):
            window.on_message({"type": "printers", "printers": []})
        save.assert_called_once_with([], ask=True, stale=False, origin=mock.ANY)


if __name__ == "__main__":
    unittest.main()
