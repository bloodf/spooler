"""Lane d: core edges: data folder on each platform (Windows paths included), the log, the settings
file unreadable, refused or from an older build, the plugin manager's copy, and the parsers' bad input."""

import json
import logging
import tempfile
import unittest
from pathlib import Path, PureWindowsPath
from unittest import mock

from plugin_loader import load

sp, orca = load()


class Folders(unittest.TestCase):
    def test_config_root_per_platform(self):
        with mock.patch.object(sp.sys, "platform", "win32"), mock.patch.dict(sp.os.environ, {"APPDATA": r"C:\Users\a\AppData\Roaming"}):
            self.assertEqual(str(sp._config_root()), r"C:\Users\a\AppData\Roaming")
        with mock.patch.object(sp.sys, "platform", "win32"), mock.patch.dict(sp.os.environ, {"APPDATA": ""}), \
                mock.patch.object(sp.Path, "home", return_value=Path("/h")):
            self.assertEqual(sp._config_root(), Path("/h/AppData/Roaming"))
        with mock.patch.object(sp.sys, "platform", "darwin"), mock.patch.object(sp.Path, "home", return_value=Path("/h")):
            self.assertEqual(sp._config_root(), Path("/h/Library/Application Support"))
        with mock.patch.object(sp.sys, "platform", "linux"), mock.patch.dict(sp.os.environ, {"XDG_CONFIG_HOME": "/x"}):
            self.assertEqual(sp._config_root(), Path("/x"))

    def test_windows_plugin_paths(self):
        plugin = PureWindowsPath(r"C:\Users\a\AppData\Roaming\OrcaSlicer\orca_plugins\spooler\spooler")
        self.assertEqual(sp._data_dir(plugin), PureWindowsPath(r"C:\Users\a\AppData\Roaming\OrcaSlicer\spooler"))
        portable = PureWindowsPath(r"D:\Apps\OrcaSlicer\plugins\spooler")
        self.assertEqual(sp._data_dir(portable), PureWindowsPath(r"D:\Apps\OrcaSlicer\spooler"))
        # A --datadir folder of another name: its system/ folder (made by OrcaSlicer at startup) marks it.
        data = PureWindowsPath(r"D:\data\orca_plugins\spooler\spooler")
        with mock.patch.object(sp.os.path, "isdir", lambda p: str(p) == r"D:\data\system"):
            self.assertEqual(sp._data_dir(data), PureWindowsPath(r"D:\data\spooler"))
        # A source checkout in a folder named orca_plugins, with no OrcaSlicer system/ folder above it: the default.
        checkout = PureWindowsPath(r"D:\src\orca_plugins\spooler\plugin\spooler")
        with mock.patch.object(sp, "_config_root", lambda: PureWindowsPath(r"C:\Users\a\AppData\Roaming")):
            self.assertEqual(sp._data_dir(checkout), PureWindowsPath(r"C:\Users\a\AppData\Roaming\OrcaSlicer\spooler"))


class Log(unittest.TestCase):
    def test_redact_survives_a_bad_format(self):
        record = logging.LogRecord("spooler", logging.INFO, __file__, 1, "%d items at http://u:pw@h", ("x",), None)
        self.assertTrue(sp._Redact().filter(record))
        self.assertEqual(record.msg, "%d items at http://***@h")
        self.assertEqual(record.args, ())

    def test_redact_prefixed_names_basic_and_bare_credentials(self):
        """SPL-100"""
        for text, secret in (('{"access_code": "12345678"}', "12345678"), ("url?access_code=12345678", "12345678"),
                             ("{'X-Api-Key': '0123456789abcdef'}", "0123456789abcdef"),
                             ("Authorization: Basic dXNlcjpwdw==", "dXNlcjpwdw=="),
                             ("reading user:pw@192.0.2.1:7912 now", "pw@")):
            with self.subTest(text=text):
                self.assertNotIn(secret, sp.redact(text))
        for text in ("10:30 at 192.0.2.1:7912", "http://192.0.2.1:7912/api", "me@example.com", "PLA 1.75"):
            with self.subTest(text=text):
                self.assertEqual(sp.redact(text), text)

    def test_redact_exception_text(self):
        try:
            raise ValueError("http://me:abc123@pi")
        except ValueError:
            import sys
            record = logging.LogRecord("spooler", logging.ERROR, __file__, 1, "x", (), sys.exc_info())
        sp._Redact().filter(record)
        self.assertIn("http://***@pi", record.exc_text)
        self.assertNotIn("abc123", record.exc_text)

    def test_setup_log_unwritable_and_once(self):
        handlers = list(sp.log.handlers)
        self.addCleanup(lambda: setattr(sp.log, "handlers", handlers))
        sp.log.handlers = [h for h in handlers if not isinstance(h, sp.RotatingFileHandler)]
        with tempfile.NamedTemporaryFile() as blocker:   # a file where the log folder should be
            sp.setup_log(Path(blocker.name) / "spooler.log")
        self.assertFalse(any(isinstance(h, sp.RotatingFileHandler) for h in sp.log.handlers))
        with tempfile.TemporaryDirectory() as folder:
            sp.setup_log(Path(folder) / "spooler.log")
            count = len(sp.log.handlers)
            sp.setup_log(Path(folder) / "other.log")
            self.assertEqual(len(sp.log.handlers), count)
            for handler in sp.log.handlers:
                if isinstance(handler, sp.RotatingFileHandler):
                    handler.close()

    def test_page_error_report(self):
        with mock.patch.object(sp.log, "error") as error:
            sp.log_page_error({"errors": ["a" * 600] * 12, "agent": "UA"})
            sp.log_page_error({"errors": "boom"})
        text = error.call_args_list[0].args[2]
        self.assertEqual(text.count("; "), 9)
        self.assertEqual(error.call_args_list[1].args[2], "boom")


class SettingsFile(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        folder = Path(self.dir.name)
        for name, value in (("SETTINGS_FILE", folder / "spooler_settings.json"), ("OLD_SETTINGS", folder / "old.json")):
            patcher = mock.patch.object(sp, name, value)
            patcher.start()
            self.addCleanup(patcher.stop)
        sp._denied_reads.clear()
        self.addCleanup(sp._denied_reads.clear)

    def test_refused_read_is_not_asked_again(self):
        sp.OLD_SETTINGS.write_text(json.dumps({"low_stock_grams": 7}), encoding="utf-8")
        reads = []
        real = Path.read_text

        def read_text(path, *a, **k):
            reads.append(path)
            if path == sp.SETTINGS_FILE:
                raise PermissionError("sandbox")
            return real(path, *a, **k)
        with mock.patch.object(Path, "read_text", read_text):
            self.assertEqual(sp.get_settings()["low_stock_grams"], 7)
            self.assertEqual(sp.get_settings()["low_stock_grams"], 7)
        self.assertEqual(reads.count(sp.SETTINGS_FILE), 1)

    def test_corrupt_old_location_not_moved(self):
        sp.OLD_SETTINGS.write_text("{", encoding="utf-8")
        self.assertEqual(sp.get_settings()["low_stock_grams"], sp.LOW_DEFAULT)
        self.assertTrue(sp.OLD_SETTINGS.exists())

    def test_corrupt_settings_moved_aside(self):
        sp.SETTINGS_FILE.write_text('{"spoolman_url": "http://pi', encoding="utf-8")
        self.assertEqual(sp.get_settings()["spoolman_url"], "")
        self.assertTrue(sp.SETTINGS_FILE.with_name("spooler_settings.json.bad").exists())

    def test_not_a_dict_falls_back(self):
        sp.SETTINGS_FILE.write_text("[]", encoding="utf-8")
        sp.OLD_SETTINGS.write_text(json.dumps({"show_cart": True}), encoding="utf-8")
        self.assertTrue(sp.get_settings()["show_cart"])

    def test_folder_in_place_of_the_file(self):
        sp.SETTINGS_FILE.mkdir()
        self.assertEqual(sp.get_settings()["spool_source"], "spoolman")

    def test_older_send_saved_copies_off_means_never(self):
        sp.SETTINGS_FILE.write_text(json.dumps({"send_saved_copies": "off"}), encoding="utf-8")
        self.assertEqual(sp.get_settings()["save_calibration"], "never")
        sp.SETTINGS_FILE.write_text(json.dumps({"send_saved_copies": False, "save_calibration": "auto"}), encoding="utf-8")
        self.assertEqual(sp.get_settings()["save_calibration"], "auto")

    def test_save_failure_reported(self):
        with mock.patch.object(sp, "_write_json", side_effect=OSError("disk full")):
            self.assertFalse(sp.save_settings({"a": 1}))
            self.assertFalse(sp.update_settings({"a": 1}))

    def test_update_with_a_function(self):
        sp.update_settings({"n": 1})
        sp.update_settings(lambda now: {"n": now["n"] + 1})
        self.assertEqual(sp.get_settings()["n"], 2)

    def test_concurrent_updates_lose_nothing(self):
        import threading
        sp.update_settings({"n": 0})

        def bump():
            for _ in range(20):
                sp.update_settings(lambda now: {"n": now["n"] + 1})
        threads = [threading.Thread(target=bump) for _ in range(4)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(sp.get_settings()["n"], 80)
        self.assertEqual([p.name for p in Path(self.dir.name).iterdir() if p.name.endswith(".tmp")], [])

    def test_save_view_and_display_and_drying(self):
        sp.save_spool_view(None)
        sp.save_spool_view("cards")
        sp.save_display("x")
        sp.save_display({"vendor": "off"})
        sp.save_drying(["x"])
        sp.save_drying({" pa ": "9.7", "": 3, "ABS": True})
        settings = sp.get_settings()
        self.assertEqual(settings["spool_view"], "cards")
        self.assertFalse(settings["display"]["vendor"])
        self.assertEqual(settings["drying"], {"PA": 9})
        self.assertEqual(sp.spool_view(), "cards")
        self.assertEqual(sp.spool_columns(), 1)
        self.assertFalse(sp.cart_on())
        self.assertEqual(sp.weight_mode(), "both")
        self.assertEqual(sp.progress_settings()["idle"], "line")
        self.assertEqual(sp.plate_settings(), (True, sp.DEFAULT_MARGIN))


class Parsers(unittest.TestCase):
    def test_low(self):
        for value, want in (("nan", 100), ("1e999", 100), (-1, 100), (None, 100), ("12.5", 12.5), (40.0, 40)):
            with self.subTest(value=value):
                self.assertEqual(sp.parse_low(value), want)

    def test_margin(self):
        for value, want in (("nan", 10), (float("inf"), 10), ("x", 10), (99, 50), (-3, 0), ("7.6", 8)):
            with self.subTest(value=value):
                self.assertEqual(sp.parse_margin(value), want)

    def test_flag_and_columns(self):
        self.assertTrue(sp.parse_flag(" YES "))
        self.assertFalse(sp.parse_flag("0"))
        self.assertFalse(sp.parse_flag(None, False))
        self.assertEqual(sp.parse_columns("2"), 2)
        self.assertEqual(sp.parse_columns(2.5), 1)

    def test_dried_date(self):
        self.assertEqual(str(sp.dried_date({"extra": {"dried": '"2026-03-01T10:00:00"'}})), "2026-03-01")
        for spool in ({"extra": {"dried": "2026-03-01"}}, {"extra": {"dried": '"2026-13-40"'}}, {"extra": {"dried": "5"}},
                      {"extra": None}, "x", {"extra": {"dried": 5}}):
            with self.subTest(spool=spool):
                self.assertIsNone(sp.dried_date(spool))

    def test_drying_days(self):
        table = {"PA": 7, "PETG": 30}
        self.assertEqual(sp.drying_days("PA-CF", table), 7)
        self.assertEqual(sp.drying_days(None, table), 0)

    def test_settings_form_bambu_has_no_url(self):
        form = sp.settings_form("http://x", 5, src="bambu", columns="2", progress={"on": False}, stats={"cur": "usd"})
        self.assertNotIn("spoolman_url", form)
        self.assertEqual((form["spool_columns"], form["progress"]["on"], form["stats"]["cur"]), (2, False, "usd"))

    def test_split_auth(self):
        url, headers = sp.split_auth("http://us%40er:p%3Ass@pi:7912/x")
        self.assertEqual(url, "http://pi:7912/x")
        self.assertEqual(headers["Authorization"], "Basic dXNAZXI6cDpzcw==")
        self.assertEqual(sp.split_auth("http://pi:7912"), ("http://pi:7912", {}))
        self.assertTrue(sp.split_auth("http://user@pi")[1])

    def test_use_first(self):
        spools = [{"id": 1, "filament": {"id": 9}, "first_used": "2026-02-01"},
                  {"id": 2, "filament": {"id": 9}, "used_weight": 5, "registered": "2026-01-01"},
                  {"id": 3, "filament": {"id": 9}, "remaining_weight": 0, "first_used": "2025-01-01"},
                  {"id": 4, "filament": None}, {"id": 5, "filament": {"id": 8}, "archived": True}]
        self.assertEqual(sp.use_first_id(spools), {9: 2})

    def test_message_summary(self):
        self.assertEqual(sp.message_summary("{bad"), "unparsed text of 4 characters")
        self.assertEqual(sp.message_summary([1]), "list")
        self.assertEqual(sp.message_summary({}), "empty message")
        self.assertEqual(sp.message_summary('{"type": "x y", "code": "1"}'), "keys: code")  # a routing field with an odd value is left out whole


class PluginManager(unittest.TestCase):
    class Cap:
        def __init__(self, stored, ok=True):
            self.stored, self.ok, self.saved = stored, ok, []

        def get_config(self):
            return self.stored

        def save_config(self, text):
            self.saved.append(json.loads(text))
            return self.ok

    def setUp(self):
        self.settings = {"spoolman_url": "http://a", "low_stock_grams": 100}
        for patch in (mock.patch.object(sp, "get_settings", lambda: dict(self.settings)),
                      mock.patch.object(sp, "update_settings", side_effect=lambda c: self.settings.update(c)),
                      mock.patch.object(sp, "auto_keep_check"), mock.patch.dict(sp._config, {"last": None})):
            patch.start()
            self.addCleanup(patch.stop)

    def test_no_config_api(self):
        sp.sync_config(object())

    def test_bad_value_ignored_rest_taken(self):
        self.settings["config_synced"] = {"spoolman_url": "http://a", "low_stock_grams": 100}   # synced before, then edited there
        cap = self.Cap(json.dumps({"low_stock_grams": 5, "spool_columns": None, "spoolman_url": "http://b/"}))
        with mock.patch.dict(sp.CONFIG_KEYS, {"low_stock_grams": mock.Mock(side_effect=ValueError)}):
            sp.sync_config(cap)
        self.assertEqual(self.settings["spoolman_url"], "http://b")
        self.assertEqual(self.settings["low_stock_grams"], 100)

    def test_older_config_send_saved_copies(self):
        cap = self.Cap(json.dumps({"send_saved_copies": False, "low_stock_grams": 100}))
        sp.sync_config(cap)
        self.assertEqual(self.settings["save_calibration"], "never")

    def test_not_json_and_refused_save(self):
        cap = self.Cap("{not json")
        sp.sync_config(cap)   # logged, never raised
        cap = self.Cap("[]", ok=False)
        sp.sync_config(cap)
        self.assertEqual(cap.saved, [{"spoolman_url": "http://a", "low_stock_grams": 100}])

    def test_default_config_keeps_address(self):
        self.assertEqual(sp.default_config()["spoolman_url"], "http://a")


class LowStock(unittest.TestCase):
    def test_first_list_seeds_then_fires_and_rearms(self):
        with mock.patch.object(sp, "get_settings", lambda: {"low_stock_grams": 50}), \
                mock.patch.object(sp, "display_settings", lambda: {"low_notice": True}), \
                mock.patch.dict(sp._low_seen, {"url": None, "ids": set()}):
            self.assertEqual(sp.low_stock_crossed("u", [{"id": 1, "remaining_weight": 10}]), [])
            self.assertEqual(len(sp.low_stock_crossed("u", [{"id": 1, "remaining_weight": 10},
                                                            {"id": 2, "remaining_weight": 9.5}])), 1)
            self.assertEqual(sp.low_stock_crossed("u", [{"id": 1, "remaining_weight": "x"}]), [])
            self.assertEqual(len(sp.low_stock_crossed("u", [{"id": 1, "remaining_weight": 1}])), 1)

    def test_get_spools_spawns_notices(self):
        spawned = []
        with mock.patch.object(sp, "_spoolman_open", return_value=[{"id": 1, "remaining_weight": 1}, "junk"]), \
                mock.patch.object(sp, "display_settings", lambda: {"archived": False, "low_notice": True}), \
                mock.patch.object(sp, "low_stock_crossed", return_value=["low"]), \
                mock.patch.object(sp, "publish_stock"), mock.patch.object(sp, "spawn", spawned.append), \
                mock.patch.object(sp, "push_notice") as push:
            result = sp.get_spools("http://pi")
            spawned[0]()
        self.assertEqual(result["spools"], [{"id": 1, "remaining_weight": 1}])
        push.assert_called_once_with("warning", "low")


if __name__ == "__main__":
    unittest.main()
