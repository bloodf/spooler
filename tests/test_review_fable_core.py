"""Fable review, settings, Spoolman and LAN requests (SPL-008, SPL-011, SPL-012, SPL-026, SPL-027, SPL-030, SPL-035,
SPL-036)."""

import json
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()


class HandAddedPrinters(unittest.TestCase):
    """SPL-008: the cap counts printers added by hand, not the ones found from presets."""

    def manual(self, n):
        return [{"id": f"m{i}", "name": f"M{i}"} for i in range(n)]

    def test_presets_found_printers_do_not_push_a_new_one_out(self):
        autos = [{"id": f"auto-{i}", "auto": True, "name": f"A{i}"} for i in range(8)]
        self.assertEqual([p["id"] for p in sp.parse_printers(autos + self.manual(1))], ["m0"])
        self.assertEqual([p["id"] for p in sp.parse_printers(self.manual(3) + autos[:5] + [{"id": "new", "name": "N"}])],
                         ["m0", "m1", "m2", "new"])

    def test_at_most_eight_by_hand(self):
        self.assertEqual(len(sp.parse_printers(self.manual(17))), sp._printers.MAX_MANUAL)
        self.assertEqual(sp._printers.MAX_MANUAL, 16)   # owner, 2026-12-13: room for a print farm



class ARefusedReadIsNotStickyForTheSystem(unittest.TestCase):
    """SPL-011: one PermissionError from the system (errno set) no longer turns every setting into its default."""

    def setUp(self):
        import json
        import tempfile
        from pathlib import Path
        from unittest import mock
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.file = Path(tmp.name) / "spooler_settings.json"
        self.file.write_text(json.dumps({"spoolman_url": "http://box:7912"}))
        for patch in (mock.patch.object(sp, "SETTINGS_FILE", self.file),
                      mock.patch.object(sp, "OLD_SETTINGS", Path(tmp.name) / "none.json"),
                      mock.patch.object(sp._core, "_last_settings", {})):
            patch.start()
            self.addCleanup(patch.stop)
        self.addCleanup(sp._core._denied_reads.clear)
        self.mock = mock

    def refused_once(self, exc):
        real = sp._filament_profiles.read_json_kept
        calls = []

        def read(path, *a, **k):
            if path == self.file and not calls:
                calls.append(1)
                raise exc
            return real(path, *a, **k)
        return self.mock.patch.object(sp._filament_profiles, "read_json_kept", read)

    def test_a_system_refusal_keeps_the_last_settings_and_retries(self):
        self.assertEqual(sp.get_settings()["spoolman_url"], "http://box:7912")
        with self.refused_once(PermissionError(13, "Permission denied")):
            self.assertEqual(sp.get_settings()["spoolman_url"], "http://box:7912")
            self.assertEqual(sp.get_settings()["spoolman_url"], "http://box:7912")
            self.assertNotIn(self.file, sp._core._denied_reads)
            self.assertTrue(sp.update_settings({"show_cart": True}))

    def test_the_sandbox_refusal_stays_refused_this_session(self):
        sp.get_settings()
        with self.refused_once(PermissionError("audit hook refused the read")):
            self.assertEqual(sp.get_settings()["spoolman_url"], "http://box:7912")
            self.assertIn(self.file, sp._core._denied_reads)
            self.assertFalse(sp.update_settings({"show_cart": True}))


class HostNamesOrcaSlicerGrants(unittest.TestCase):
    """SPL-012: a host with an underscore or a non-ASCII letter is declared and asked about."""

    def test_underscore_and_non_ascii_hosts_have_an_origin(self):
        self.assertEqual(sp.permission_origin("http://spool_man:7912"), "http://spool_man")
        self.assertEqual(sp.permission_origin("http://my_pi.local:7912/x"), "http://my_pi.local")
        self.assertEqual(sp.permission_origin("http://müller.local:7912"), "http://müller.local")
        self.assertEqual(sp.saved_origins({"spoolman_url": "http://spool_man:7912"}), ["http://spool_man"])

    def test_still_refused(self):
        for bad in ("ftp://box", "", "http://", "http://a b"):
            self.assertEqual(sp.permission_origin(bad), "", bad)


class LowStockLimitRaised(unittest.TestCase):
    """SPL-030: raising the low-stock limit re-seeds without a notice per spool."""

    def test_raising_the_limit_fires_nothing(self):
        from unittest import mock
        spools = [{"id": i, "remaining_weight": 300.0, "filament": {"name": "x"}} for i in range(5)]
        settings = {"low_stock_grams": 100}
        with mock.patch.object(sp, "get_settings", lambda: settings), \
                mock.patch.dict(sp._low_seen, {"url": None, "ids": set(), "limit": None}), \
                mock.patch.object(sp._core, "display_settings", lambda: {"low_notice": True}):
            self.assertEqual(sp.low_stock_crossed("u", spools), [])
            settings["low_stock_grams"] = 500
            self.assertEqual(sp.low_stock_crossed("u", spools), [])
            spools[0] = {**spools[0], "remaining_weight": 50.0}
            settings["low_stock_grams"] = 500
            self.assertEqual(sp.low_stock_crossed("u", spools), [], "already low under the new limit")
            spools.append({"id": 9, "remaining_weight": 400.0, "filament": {"name": "y"}})
            self.assertEqual(len(sp.low_stock_crossed("u", spools)), 1, "a spool that drops under it still fires")


class DriedDate(unittest.TestCase):
    """SPL-035: a dried date stored as an instant (Spoolman's own form) is the local day."""

    def test_instant_is_the_local_day_and_spoolers_own_day_reads_as_written(self):
        import datetime
        import json
        local_midnight = datetime.datetime(2026, 6, 2).astimezone()
        utc = local_midnight.astimezone(datetime.timezone.utc).isoformat().replace("+00:00", "Z")
        if local_midnight.utcoffset():
            self.assertEqual(sp.dried_date({"extra": {"dried": json.dumps(utc)}}), datetime.date(2026, 6, 2))
        self.assertEqual(sp.dried_date({"extra": {"dried": json.dumps("2026-06-02T00:00:00+00:00")}}), datetime.date(2026, 6, 2))
        self.assertEqual(sp.dried_date({"extra": {"dried": json.dumps("2026-06-02")}}), datetime.date(2026, 6, 2))
        self.assertIsNone(sp.dried_date({"extra": {"dried": json.dumps("soon")}}))


if __name__ == "__main__":
    unittest.main()


class ClosedTabNeverLogsInToAnycubicOrElegoo(unittest.TestCase):
    """SPL-013: the one pass with the Printer tab closed is for a Moonraker printer's booking rule only."""

    def run_syncs(self, kind):
        calls = []
        link = {"ip": "http://192.0.2.7", "name": "Kobra", "kind": "moonraker"}
        sp._anycubic._kinds.pop(link["ip"], None)
        self.addCleanup(lambda: sp._anycubic._kinds.pop(link["ip"], None))
        probes = mock.Mock(return_value=kind)
        with mock.patch.object(sp._live_updates, "_live_active", return_value=False), \
                mock.patch.object(sp._peers, "kobra_holds", return_value=None), \
                mock.patch.object(sp._anycubic, "printer_kind", probes), mock.patch.object(sp._moonraker, "moon_found"), \
                mock.patch.object(sp._anycubic, "_kx_session", side_effect=lambda *a: calls.append("kx")), \
                mock.patch.object(sp._anycubic._elegoo, "run", side_effect=lambda *a: calls.append("elegoo") or True), \
                mock.patch.object(sp._printers, "printers_cfg",
                                  return_value=[{"id": "auto-k", "kind": "moonraker", "ip": link["ip"], "name": "Kobra"}]), \
                mock.patch.object(sp._live_updates, "read_codes", return_value={}), \
                mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.dict(sp._local, {}, clear=True):
            for _ in range(3):
                sp._local_sync()
                sp._local["auto-k"]["thread"].join(5)
        return calls, probes.call_count

    def test_anycubic(self):
        self.assertEqual(self.run_syncs("anycubic"), ([], 1))

    def test_elegoo(self):
        self.assertEqual(self.run_syncs("elegoo"), ([], 1))


class LoadStartsTheLinks(unittest.TestCase):
    """SPL-046: links start at plugin load, not once the page loads or a slice finishes."""

    def test_on_load_starts_a_link_sync(self):
        cls = getattr(sp._windows, "SpoolerPage", None) or sp._windows.SpoolerWindow
        window = cls.__new__(cls)
        with mock.patch.object(sp._core, "sync_config"), mock.patch.object(sp._peers, "start_presence"), \
                mock.patch.object(cls, "_open", create=True), \
                mock.patch.object(sp._filament_profiles, "spawn") as spawn:
            window.on_load()
        self.assertIn(mock.call(sp._live_updates._local_sync), spawn.call_args_list)


class GuideNeverCostsTheTab(unittest.TestCase):
    """SPL-045"""

    def test_a_failing_guide_still_registers_the_page(self):
        with mock.patch.object(sp._guide, "activate", side_effect=RuntimeError("boom")), \
                mock.patch.object(sp.orca, "register_capability") as register, \
                mock.patch.object(sp._capabilities, "request_permissions"), mock.patch.object(sp._core, "start_log"):
            sp._capabilities.SpoolerPlugin().register_capabilities()
        self.assertTrue(register.called)


class CrashLeftoversAreSwept(unittest.TestCase):
    """SPL-057"""

    def test_stale_ones_go_fresh_ones_stay(self):
        import os
        import tempfile
        import time
        from pathlib import Path
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(sp._core, "DATA_DIR", Path(tmp)):
            old = time.time() - 2 * 3600
            names = [".kx-auto-a-1-2-1.pem", ".kx-auto-a-1-2-2.pem", ".job.11-22.tmp", ".settings.json.3-4.tmp"]
            for name in names:
                (Path(tmp) / name).write_text("x")
                os.utime(Path(tmp) / name, (old, old))
            fresh = sp._core.tmp_name(Path(tmp) / "job")
            fresh.write_text("downloading")
            (Path(tmp) / "spooler_settings.json").write_text("{}")
            os.utime(Path(tmp) / "spooler_settings.json", (old, old))
            self.assertEqual(sp._core.sweep_leftovers(), 4)
            self.assertEqual(sorted(p.name for p in Path(tmp).iterdir()), sorted([fresh.name, "spooler_settings.json"]))


class AutoPrinterIdsKeepToTheirHost(unittest.TestCase):
    """SPL-059: two hosts with the same id slug keep their ids whichever preset comes first."""

    def ids(self, hosts):
        found = {h: {"id": "auto-" + sp._moonraker._slug(h.split("://")[1]), "ip": h} for h in hosts}
        return {p["ip"]: p["id"] for p in sp._moonraker._unique_ids(found)}

    def test_both_orders(self):
        a, b = "http://my-long-printer-hostname-1.local", "http://my-long-printer-hostname-2.local"
        self.assertEqual(self.ids([a, b]), self.ids([b, a]))
        self.assertEqual(self.ids([b, a])[a], "auto-my-long-printer-hostname")
        self.assertEqual(len(set(self.ids([a, b]).values())), 2)


class RestartBetweenTwoPolls(unittest.TestCase):
    """SPL-052: cancel and restart of the same file between two polls is two runs, not one."""

    def test_the_first_attempt_ends_and_a_new_run_starts(self):
        store = {"prints": [], "active": {}, "last": {}, "done": []}
        clock = iter(range(1_000_000, 1_000_100, 7))
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), mock.patch.object(sp._live_updates, "_local_sync"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="ask"), \
                mock.patch.object(sp._netprinters, "usage_load", return_value=store), \
                mock.patch.object(sp._rfid.time, "time", side_effect=lambda: float(next(clock))), \
                mock.patch.dict(sp._local, {"auto-k": {"link": {"ip": "http://k.example", "kind": "moonraker", "name": "K"}}}, clear=True):
            st = {"name": "K", "link": "auto-k", "units": {}, "ext": {}, "idle_seen": True, "book_ok": True,
                  "job": {"gcode_state": "RUNNING", "mc_percent": 0, "subtask_name": "cube", "gcode_file": "cube.gcode"}}
            sp.usage_track("auto-k", st, True)
            first = st["run"]["id"]
            st["job"]["mc_percent"] = 40
            sp.usage_track("auto-k", st, True)
            st["job"]["mc_percent"] = 1
            events = sp.usage_track("auto-k", st, True)
        kinds = [e[0] for e in events]
        self.assertEqual(kinds[0], "end")
        self.assertEqual((events[0][2]["result"], events[0][2]["pct"]), ("cancelled", 40))
        self.assertIn("start", kinds)
        self.assertNotEqual(st["run"]["id"], first)
        self.assertEqual(st["run"]["pct"], 1)


class EndedWhileSpoolmanWasAway(unittest.TestCase):
    """SPL-053: the tray's tag is kept and matched when the print is booked with Spoolman back."""

    def test_the_rfid_spool_is_booked_once_spoolman_answers(self):
        tag = "A1B2C3D4E5F60718"
        spool = {"id": 9, "remaining_weight": 800, "extra": {"tag": json.dumps(tag)},
                 "filament": {"id": 1, "name": "PLA Red", "material": "PLA", "color_hex": "FF0000"}}
        run = {"id": "p1-100", "printer": "X1C", "printer_id": "p1", "name": "cube", "result": "finished", "pct": 100,
               "file": [{"n": 1, "grams": 12.5, "preset": "", "material": "PLA", "colour": "FF0000"}],
               "trays": [{"key": 0, "tag_uid": tag, "tray_type": "PLA", "tray_color": "FF0000FF"}], "used": [0],
               "job": {"name": "cube"}, "origin": "http://sm"}
        sp.usage_save({"prints": [], "active": {}, "last": {}, "done": []})
        sent = []
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="ask"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=("http://sm", 1)), \
                mock.patch.object(sp._rfid, "_link_kind", return_value="bambu"), \
                mock.patch.object(sp._rfid, "spoolman_use", side_effect=lambda sid, g: sent.append((sid, g))):
            with mock.patch.object(sp._plate_check, "plate_spools", return_value=None):
                sp.usage_finish(dict(run))
            row = sp.usage_load()["prints"][0]["rows"][0]
            self.assertEqual((row["spool"], row["tray"]), (None, {"tag_uid": tag}))
            with mock.patch.object(sp._plate_check, "plate_spools", return_value=[spool]):
                sp._editor.usage_book("p1-100", None)
        self.assertEqual(sent, [(9, 12.5)])


class RfidChipOnlyForATag(unittest.TestCase):
    """SPL-050: a spool matched by the spool id a toolhead reports is not "Matched by RFID"."""

    def finish(self, tray):
        spool = {"id": 9, "remaining_weight": 800, "extra": {"tag": json.dumps("A1B2C3D4E5F60718")},
                 "filament": {"id": 1, "name": "PLA Red", "material": "PLA", "color_hex": "FF0000"}}
        run = {"id": f"p1-{len(json.dumps(tray))}", "printer": "MK4", "printer_id": "p1", "name": "cube", "result": "finished",
               "pct": 100, "file": [{"n": 1, "grams": 5.0, "preset": "", "material": "PLA", "colour": "FF0000"}],
               "trays": [dict(tray, key=0)], "used": [0], "job": {"name": "cube"}, "origin": "http://sm"}
        sp.usage_save({"prints": [], "active": {}, "last": {}, "done": []})
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="ask"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=("http://sm", 1)), \
                mock.patch.object(sp._rfid, "_link_kind", return_value="prusalink"), \
                mock.patch.object(sp._plate_check, "plate_spools", return_value=[spool]):
            sp.usage_finish(run)
        return sp.usage_load()["prints"][0]["rows"][0]["how"]

    def test_how(self):
        self.assertEqual(self.finish({"spool_id": 9, "tray_type": "PLA"}), "id")
        self.assertEqual(self.finish({"tag_uid": "A1B2C3D4E5F60718", "tray_type": "PLA"}), "rfid")


class CancelledKlipperShareFromFilamentUsed(unittest.TestCase):
    """SPL-061 (owner): a cancelled Klipper print books what was extruded, not the position in the file."""

    def test_progress_carries_filament_used(self):
        status = {"print_stats": {"state": "cancelled", "filename": "a.gcode", "filament_used": 2000.0},
                  "virtual_sdcard": {"progress": 0.6}}
        self.assertEqual(sp._moonraker.moon_progress(status)["mc_filament_mm"], 2000.0)

    def test_two_thousand_of_ten_thousand_mm_books_twenty_percent(self):
        items = sp.moon_items({"filament_weights": [50.0], "filament_type": "PLA", "filament_total": 10000.0})
        run = {"id": "auto-k-1", "printer": "K", "printer_id": "auto-k", "name": "a", "result": "cancelled", "pct": 60,
               "used_mm": 2000.0, "file": items, "trays": [], "job": {"name": "a"}, "origin": "http://sm"}
        sp.usage_save({"prints": [], "active": {}, "last": {}, "done": []})
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="ask"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=("http://sm", 1)), \
                mock.patch.object(sp._rfid, "_link_kind", return_value="moonraker"), \
                mock.patch.object(sp._plate_check, "plate_spools", return_value=[]):
            sp.usage_finish(run)
        self.assertEqual(sp.usage_load()["prints"][0]["rows"][0]["grams"], 10.0)


class SliceGramsAreNotBookedByThemselves(unittest.TestCase):
    """SPL-004 (owner): a print whose grams come only from the last slice waits in Ask, even in Book automatically."""

    def test_waits(self):
        run = {"id": "p1-777", "printer": "X1C", "printer_id": "p1", "name": "b", "result": "finished", "pct": 100,
               "plan": [{"n": 1, "grams": 12.5, "preset": "", "material": "PLA", "colour": "FF0000"}],
               "trays": [], "job": {"name": "b"}, "origin": "http://sm"}
        sp.usage_save({"prints": [], "active": {}, "last": {}, "done": []})
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="auto"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=("http://sm", 1)), \
                mock.patch.object(sp._rfid, "_link_kind", return_value="bambu"), \
                mock.patch.object(sp._plate_check, "plate_spools", return_value=[]), \
                mock.patch.object(sp._editor, "usage_book") as book:
            sp.usage_finish(run)
        book.assert_not_called()
        self.assertEqual(sp.usage_load()["prints"][0]["src"], "slice")


class UnknownUseIsListed(unittest.TestCase):
    """SPL-009 (owner): a print with no readable grams is listed, one slot with no grams, to book by hand."""

    def test_listed_and_booked_once_the_grams_are_typed(self):
        run = {"id": "p1-888", "printer": "X1C", "printer_id": "p1", "name": "c", "result": "finished", "pct": 100,
               "trays": [], "job": {"name": "c"}, "origin": "http://sm"}
        spool = {"id": 3, "remaining_weight": 500, "filament": {"id": 1, "name": "PLA", "material": "PLA"}}
        sp.usage_save({"prints": [], "active": {}, "last": {}, "done": []})
        sent = []
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._netprinters, "usage_mode", return_value="auto"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=("http://sm", 1)), \
                mock.patch.object(sp._rfid, "_link_kind", return_value="bambu"), \
                mock.patch.object(sp._plate_check, "plate_spools", return_value=[spool]), \
                mock.patch.object(sp._rfid, "spoolman_use", side_effect=lambda sid, g: sent.append((sid, g))):
            sp.usage_finish(run)
            entry = sp.usage_load()["prints"][0]
            self.assertEqual((entry["src"], entry["rows"][0]["grams"], entry["rows"][0]["state"]), ("none", None, "open"))
            sp._editor.usage_book("p1-888", None)   # nothing entered: nothing sent
            self.assertEqual(sent, [])
            sp._editor.usage_book("p1-888", [{"slot": 1, "spool": 3, "grams": 7.5}])
        self.assertEqual(sent, [(3, 7.5)])


class SlotTieIsNotGuessed(unittest.TestCase):
    """SPL-051 (owner): two spools of the same filament fit a slot without a spool id: no spool is named."""

    def spool(self, sid):
        return {"id": sid, "remaining_weight": 500, "filament": {"id": 7, "name": "PLA Red", "material": "PLA",
                                                                 "color_hex": "FF0000", "vendor": {"name": "Acme"}}}

    def test_two_fit_one_named_one_fits(self):
        two = sp._moonraker.slot_tray(0, None, "", "Acme", "PLA", "FF0000FF", "", [self.spool(1), self.spool(2)], "")
        self.assertEqual((two["spool_id"], two["tray_sub_brands"]), (None, "PLA Red"))
        one = sp._moonraker.slot_tray(0, None, "", "Acme", "PLA", "FF0000FF", "", [self.spool(1)], "")
        self.assertEqual(one["spool_id"], 1)


class BothHostsShareTheSettingsHandlers(unittest.TestCase):
    """SPL-106: the tab and the separate window run the same Settings code, so a fix can't land in one only."""

    def test_same_functions(self):
        for name in ("_save_settings", "_check_connection", "_bambu_sign_in", "_on_settings"):
            self.assertIs(getattr(sp._windows.SpoolerPage, name), getattr(sp._windows.SpoolerWindow, name), name)
