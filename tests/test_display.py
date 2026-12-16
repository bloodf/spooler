"""Settings > Display: what the Spools and Printer tabs show, saved with the Settings page and
sent to the pages; the page script for grouped spools, loaded spools and full slot cards."""

import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()


class ParseTest(unittest.TestCase):
    def test_defaults_and_cleaning(self):
        self.assertEqual(sp.parse_display(None), sp.DISPLAY_DEFAULTS)
        parsed = sp.parse_display({"group_same": False, "spool_id": "yes", "unknown": True, "bar": "no"})
        self.assertFalse(parsed["group_same"])
        self.assertTrue(parsed["spool_id"])
        self.assertFalse(parsed["bar"])
        self.assertNotIn("unknown", parsed)
        self.assertEqual(set(parsed), set(sp.DISPLAY_DEFAULTS))


class SaveTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.patches = [mock.patch.object(sp, "SETTINGS_FILE", Path(self.tmp.name) / "s.json"),
                        mock.patch.object(sp, "OLD_SETTINGS", Path(self.tmp.name) / "none.json")]
        for patch in self.patches:
            patch.start()

    def tearDown(self):
        for patch in self.patches:
            patch.stop()
        self.tmp.cleanup()

    def test_a_refused_save_writes_nothing(self):
        """SPL-047: a changed, untested source refuses the whole save."""
        sp.save_settings({"spool_source": "spoolman", "spoolman_url": "http://saved.invalid:7912"})
        window = sp.SpoolerWindow()
        window._settings_window = mock.Mock()
        window._verified_url = ""
        window._on_settings({"type": "save", "url": "http://unverified", "display": {"group_same": False}})
        self.assertTrue(sp.display_settings()["group_same"])

    def test_an_unchanged_source_saves_without_a_new_test(self):
        """SPL-047 (owner): Spoolman unreachable, the address unchanged: the other settings still save."""
        sp.save_settings({"spool_source": "spoolman", "spoolman_url": "http://saved.invalid:7912"})
        window = sp.SpoolerWindow()
        window._settings_window = mock.Mock()
        window._verified_url = ""
        with mock.patch.object(window, "_save_settings", wraps=window._save_settings) as saved, \
                mock.patch.object(sp._core, "sync_config"), mock.patch.object(window, "_after_save"):
            window._on_settings({"type": "save", "source": "spoolman", "url": "http://saved.invalid:7912/",
                                 "display": {"group_same": False}})
        self.assertFalse(sp.display_settings()["group_same"])
        saved.assert_called_once()

    def form(self, host, url, **fields):
        host._verified_url = url
        host._settings_window = mock.Mock()
        with mock.patch.object(sp._core, "sync_config"), mock.patch.object(host, "_after_save") as after:
            host._on_settings({"type": "save", "source": "spoolman", "url": url, "low_stock": 50,
                               "display": {"group_same": False}, **fields})
        self.assertEqual(host._settings_window.close.called, after.called)
        return after.called

    def test_one_save_cannot_transfer_consent_between_servers(self):
        a, b = "https://a.example", "https://b.example"
        for host in (sp.SpoolerWindow(), sp.SpoolerPage()):
            sp.save_settings({"spoolman_url": a, "presets": {"gcode": True, "gcode_origin": a}})
            old = sp.presets_settings()
            self.assertTrue(self.form(host, a, presets=old))
            self.assertTrue(sp.presets_settings()["gcode"])
            self.assertTrue(self.form(host, b, presets=old))
            self.assertFalse(sp.presets_settings()["gcode"])
            self.assertTrue(self.form(host, a, presets=old))
            self.assertFalse(sp.presets_settings()["gcode"], "stale consent must not come back")
            self.assertTrue(self.form(host, b, presets={"gcode": True}, confirm_gcode=True))
            self.assertEqual(sp.presets_settings()["gcode_origin"], b)
            self.assertTrue(sp.presets_settings()["gcode"])

    def test_missing_consent_origin_is_not_a_wildcard(self):
        sp.save_settings({"spoolman_url": "https://a.example", "presets": {"gcode": True}})
        self.assertFalse(sp.presets_settings()["gcode"])

    def test_failed_save_keeps_all_fields_and_stops_side_effects(self):
        a, b = "https://a.example", "https://b.example"
        for host in (sp.SpoolerWindow(), sp.SpoolerPage()):
            sp.save_settings({"spoolman_url": a, "auto_send": True})
            before = sp.get_settings()
            with mock.patch.object(sp._core, "save_settings", return_value=False) as write, \
                    mock.patch.object(sp._capabilities, "auto_keep_check") as apply, \
                    mock.patch.object(orca.host.ui, "message") as error:
                self.assertFalse(self.form(host, b, auto_send=False, auto_keep_slots=True))
            write.assert_called_once()
            self.assertEqual(write.call_args.args[0]["spoolman_url"], b)
            self.assertFalse(write.call_args.args[0]["auto_send"])
            self.assertEqual(sp.get_settings(), before)
            apply.assert_not_called()
            error.assert_called_once()

    def test_save_uses_latest_independent_consent_and_only_runs_after_commit(self):
        a = "https://a.example"
        sp.save_settings({"spoolman_url": a, "presets": {"ofd": True}, "worker": 42})
        applied = []
        with mock.patch.object(sp._capabilities, "auto_keep_check", side_effect=lambda: applied.append(sp.get_settings())), \
                mock.patch.object(sp._core, "save_settings", wraps=sp._core.save_settings) as write:
            self.assertTrue(self.form(sp.SpoolerWindow(), a, auto_send=False, auto_keep_slots=True,
                                      presets={"ofd": False}, drying={"TPU": 4}, refresh_s=0))
        write.assert_called_once()
        saved = sp.get_settings()
        self.assertEqual(applied, [saved])
        self.assertTrue(saved["auto_keep_slots"])
        self.assertFalse(saved["auto_send"])
        self.assertTrue(saved["presets"]["ofd"])
        self.assertEqual(saved["worker"], 42)
        self.assertEqual(saved["drying"]["TPU"], 4)
        self.assertEqual(saved["spoolman_refresh_s"], 0)

    def test_other_settings_are_kept(self):
        sp.save_settings({"spoolman_url": "http://spoolman:7912", "low_stock_grams": 80})
        sp.save_display({"head_preset": False})
        settings = sp.get_settings()
        self.assertEqual((settings["spoolman_url"], settings["low_stock_grams"]), ("http://spoolman:7912", 80))
        self.assertFalse(settings["display"]["head_preset"])

    def test_not_a_dict_changes_nothing(self):
        sp.save_display("nonsense")
        self.assertEqual(sp.display_settings(), sp.DISPLAY_DEFAULTS)








if __name__ == "__main__":
    unittest.main()
