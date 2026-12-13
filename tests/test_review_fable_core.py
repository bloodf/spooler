"""Fable review, settings, Spoolman and LAN requests (SPL-008, SPL-011, SPL-012, SPL-026, SPL-027, SPL-030, SPL-035,
SPL-036)."""

import unittest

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
