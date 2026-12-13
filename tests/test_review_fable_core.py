"""Fable review, settings, Spoolman and LAN requests (SPL-008, SPL-011, SPL-012, SPL-026, SPL-027, SPL-030, SPL-035,
SPL-036)."""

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
        self.assertEqual(len(sp.parse_printers(self.manual(9))), 8)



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
