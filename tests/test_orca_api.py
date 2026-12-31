"""OrcaSlicer plugin API use: native notifications, links on Windows, Keep Slots cancel, the
plugin manager's settings copy, saved copies of Spooler presets, and the all-OS wheel."""

import base64
import hashlib
import importlib
import json
import os
import subprocess
import sys
import tempfile
import time
import types
import unittest
import zipfile
from pathlib import Path
from unittest import mock

from fake_bundle import Preset
from plugin_loader import load

sp, orca = load()
ROOT = Path(__file__).resolve().parent.parent


class NotificationTest(unittest.TestCase):
    def setUp(self):
        self.calls = []
        self.original = orca.host.ui

    def tearDown(self):
        orca.host.ui = self.original

    def ui(self, **attrs):
        orca.host.ui = types.SimpleNamespace(push_notification=lambda *a, **k: self.calls.append(a), **attrs)

    def test_levels_from_notification_level(self):
        # OrcaSlicer 2.5: orca.host.ui.NotificationLevel.WarningNotificationLevel
        self.ui(NotificationLevel=types.SimpleNamespace(WarningNotificationLevel="W", RegularNotificationLevel="R"))
        self.assertTrue(sp.push_notice("warning", "low"))
        self.assertTrue(sp.push_notice("info", "ok"))
        self.assertEqual(self.calls, [("W", "low"), ("R", "ok")])

    def test_older_builds_with_levels_on_ui(self):
        self.ui(WarningNotificationLevel="W", RegularNotificationLevel="R")
        self.assertTrue(sp.push_notice("warning", "low"))
        self.assertEqual(self.calls, [("W", "low")])

    def test_no_notifications_at_all(self):
        orca.host.ui = types.SimpleNamespace()
        self.assertFalse(sp.push_notice("warning", "low"))


class OpenUrlTest(unittest.TestCase):
    def test_windows_uses_startfile(self):
        with mock.patch.object(sp.sys, "platform", "win32"), \
                mock.patch.object(sp.os, "startfile", create=True) as startfile, \
                mock.patch.object(sp.webbrowser, "open") as browser:
            self.assertTrue(sp.open_url("https://example.com"))
        startfile.assert_called_once_with("https://example.com")
        browser.assert_not_called()

    def test_windows_falls_back_to_webbrowser(self):
        with mock.patch.object(sp.sys, "platform", "win32"), \
                mock.patch.object(sp.os, "startfile", create=True, side_effect=OSError("no")), \
                mock.patch.object(sp.webbrowser, "open", return_value=True) as browser:
            self.assertTrue(sp.open_url("https://example.com"))
        browser.assert_called_once()

    def test_other_systems_use_webbrowser(self):
        with mock.patch.object(sp.sys, "platform", "darwin"), \
                mock.patch.object(sp.webbrowser, "open", return_value=True) as browser:
            self.assertTrue(sp.open_url("https://example.com"))
        browser.assert_called_once_with("https://example.com")


class CancelTest(unittest.TestCase):
    def test_cancel_stops_keep_slots_and_clears_the_marker(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(sp, "_orca_data_dir", lambda: Path(tmp)):
            sp._keep["run"] = sp.KeepRun(set(), 0.0)
            sp.SpoolerKeepSlots().on_cancelled()
            self.assertIsNone(sp._keep["run"])
            self.assertFalse(json.loads((Path(tmp) / "spooler" / "keep_slots.json").read_text())["active"])

    def test_reload_failure_logs_the_offered_bundles(self):
        orca.host.preset.bundles.list_ids = lambda: ["other"]
        try:
            self.assertEqual(sp.offered_bundles(), ["other"])
        finally:
            del orca.host.preset.bundles.list_ids
        self.assertIsNone(sp.offered_bundles())


class Capability:
    """A capability's config as OrcaSlicer's plugin manager keeps it."""

    def __init__(self, stored=None, accept=True):
        self.stored, self.accept, self.saved = json.dumps(stored or {}), accept, []

    def get_config(self):
        return self.stored

    def save_config(self, text):
        self.saved.append(json.loads(text))
        if self.accept:
            self.stored = text
        return self.accept


class ConfigTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.file = Path(self.tmp.name) / "spooler_settings.json"
        self.patches = [mock.patch.object(sp, "SETTINGS_FILE", self.file),
                        mock.patch.object(sp, "OLD_SETTINGS", Path(self.tmp.name) / "none.json")]
        for patch in self.patches:
            patch.start()
        sp._config["last"] = None
        self.file.write_text(json.dumps({"spoolman_url": "http://spoolman:7912", "low_stock_grams": 150}))

    def tearDown(self):
        for patch in self.patches:
            patch.stop()
        self.tmp.cleanup()

    def test_first_sync_copies_the_file_to_the_plugin_manager(self):
        cap = Capability()
        sp.sync_config(cap)
        self.assertEqual(cap.saved[-1]["spoolman_url"], "http://spoolman:7912")
        self.assertEqual(cap.saved[-1]["low_stock_grams"], 150)
        self.assertNotIn("progress", cap.saved[-1])  # only the simple settings are shown there

    def test_an_edit_in_the_plugin_manager_reaches_the_file(self):
        cap = Capability()
        sp.sync_config(cap)
        cap.stored = json.dumps({**json.loads(cap.stored), "low_stock_grams": "250", "spool_columns": 9})
        sp.sync_config(cap)
        settings = sp.get_settings()
        self.assertEqual(settings["low_stock_grams"], 250.0)  # checked like the Settings page does
        self.assertEqual(settings["spool_columns"], sp.parse_columns(9))
        self.assertEqual(settings["spoolman_url"], "http://spoolman:7912")

    def test_an_edit_in_spooler_reaches_the_plugin_manager_without_ping_pong(self):
        cap = Capability()
        sp.sync_config(cap)
        sp.save_settings({**sp.get_settings(), "low_stock_grams": 75})
        sp.sync_config(cap)
        self.assertEqual(json.loads(cap.stored)["low_stock_grams"], 75)
        self.assertEqual(sp.get_settings()["low_stock_grams"], 75)
        before = len(cap.saved)
        sp.sync_config(cap)
        self.assertEqual(len(cap.saved), before)  # nothing left to copy either way

    def edited(self, **values):
        """The plugin manager's copy after a sync, then edited there."""
        cap = Capability()
        sp.sync_config(cap)
        cap.stored = json.dumps({**json.loads(cap.stored), **values})
        return cap

    def test_bad_values_are_cleaned(self):
        cap = self.edited(spoolman_url="spoolman:7912/ ", weight_display="nonsense", plate_check="no")
        sp.sync_config(cap)
        settings = sp.get_settings()
        self.assertEqual(settings["spoolman_url"], sp.clean_url("spoolman:7912/ "))
        self.assertEqual(settings["weight_display"], sp.parse_weights("nonsense"))
        self.assertEqual(settings["plate_check"], sp.parse_flag("no"))

    def test_a_value_that_fails_its_check_is_skipped(self):
        with mock.patch.dict(sp.CONFIG_KEYS, {"low_stock_grams": lambda v: 1 / 0}):
            sp.sync_config(self.edited(low_stock_grams=5, spoolman_url=None, show_cart=True))
        settings = sp.get_settings()
        self.assertEqual(settings["low_stock_grams"], 150)
        self.assertEqual(settings["spoolman_url"], "http://spoolman:7912")
        self.assertTrue(settings["show_cart"])

    def test_saving_on_the_settings_page_mirrors_at_once(self):
        cap = Capability()
        sp.sync_config(cap)
        window = sp.SpoolerWindow()
        window.get_config, window.save_config = cap.get_config, cap.save_config
        with mock.patch.object(sp.orca.host.ui, "message", create=True):
            window._save_settings("http://other:7912", 90)
        self.assertEqual(json.loads(cap.stored)["spoolman_url"], sp.clean_url("http://other:7912"))
        # A restart now finds the plugin manager's copy already the same as the file.
        sp._config["last"] = None
        sp.sync_config(cap)
        self.assertEqual(sp.get_settings()["spoolman_url"], sp.clean_url("http://other:7912"))

    def test_settings_page_save_wins_over_a_pending_plugin_manager_edit(self):
        cap = Capability()
        sp.sync_config(cap)
        cap.stored = json.dumps({**json.loads(cap.stored), "spoolman_url": "http://edited:7912"})
        window = sp.SpoolerWindow()
        window.get_config, window.save_config = cap.get_config, cap.save_config
        window._save_settings("http://page:7912", 90)
        self.assertEqual(sp.get_settings()["spoolman_url"], sp.clean_url("http://page:7912"))
        self.assertEqual(json.loads(cap.stored)["spoolman_url"], sp.clean_url("http://page:7912"))

    def restart(self):
        sp._config["last"] = None   # a new OrcaSlicer session: only what is on disk is left

    def test_a_save_without_a_sync_survives_the_next_start(self):
        """SPL-003: the setup guide saves the address with no sync after it; the next start must keep it."""
        cap = Capability()
        sp.sync_config(cap)
        sp.update_settings({"spoolman_url": "http://192.0.2.10:7912"})
        self.restart()
        sp.sync_config(cap)
        self.assertEqual(sp.get_settings()["spoolman_url"], "http://192.0.2.10:7912")
        self.assertEqual(json.loads(cap.stored)["spoolman_url"], "http://192.0.2.10:7912")

    def test_a_hand_edit_while_closed_keeps_its_values_and_credentials(self):
        cap = Capability()
        sp.sync_config(cap)
        self.restart()
        sp.save_settings({**sp.get_settings(), "auto_send": False, "spoolman_url": "http://user:pw@192.0.2.20:7912"})
        sp.sync_config(cap)
        settings = sp.get_settings()
        self.assertFalse(settings["auto_send"])
        self.assertEqual(settings["spoolman_url"], "http://user:pw@192.0.2.20:7912")
        self.assertEqual(json.loads(cap.stored)["spoolman_url"], "http://192.0.2.20:7912")   # never the credentials

    def test_an_edit_in_the_plugin_manager_in_an_earlier_session_still_wins(self):
        cap = self.edited(low_stock_grams=300)
        self.restart()
        sp.sync_config(cap)
        self.assertEqual(sp.get_settings()["low_stock_grams"], 300.0)

    def test_with_no_record_the_file_wins(self):
        cap = Capability({"spoolman_url": "http://old:7912", "low_stock_grams": 40})
        sp.sync_config(cap)
        self.assertEqual(sp.get_settings()["spoolman_url"], "http://spoolman:7912")
        self.assertEqual(json.loads(cap.stored)["low_stock_grams"], 150)

    def test_builds_without_the_config_api_are_left_alone(self):
        sp.sync_config(object())
        sp.sync_config(Capability(accept=False))
        self.assertEqual(sp.get_settings()["low_stock_grams"], 150)

    def test_restore_defaults_keeps_the_spoolman_address(self):
        defaults = sp.default_config()
        self.assertEqual(defaults["spoolman_url"], "http://spoolman:7912")
        self.assertEqual(defaults["low_stock_grams"], sp.LOW_DEFAULT)
        self.assertTrue(defaults["auto_send"])
        self.assertEqual(sp.SpoolerWindow().get_default_config(), defaults)


SPOOLER = "_local/spooler/Acme PLA Black @Snapmaker U1"


class Filaments:
    def __init__(self, presets):
        self.presets = {p.name: p for p in presets}

    def find_preset(self, name):
        return self.presets.get(name)


class SavedCopyTest(unittest.TestCase):
    def setUp(self):
        base = {"inherits": "Generic PLA @U1", "filament_flow_ratio": "0.98", "pressure_advance": "0.04",
                "filament_settings_id": "x", "filament_vendor": "Acme", "default_filament_colour": "#000000"}
        self.presets = [Preset(SPOOLER, base),
                        Preset("My Black", dict(base, filament_flow_ratio="0.95", filament_settings_id="y")),
                        Preset("Unrelated", dict(base, inherits="Generic PETG", filament_flow_ratio="0.9"))]
        orca.host.preset_bundle = lambda: types.SimpleNamespace(filaments=Filaments(self.presets))
        sp._recent_filaments.clear()
        self.sent = []
        self.patches = [mock.patch.object(sp, "start_send", lambda post, edits=None, auto=False, colours=False: self.sent.append(edits)),
                        mock.patch.object(sp, "source", return_value="spoolman"),
                        mock.patch.object(sp, "get_settings", return_value={"save_calibration": "auto"})]
        for patch in self.patches:
            patch.start()

    def tearDown(self):
        for patch in self.patches:
            patch.stop()
        orca.host.preset_bundle = None

    def event(self, kind, name, msg):
        events = types.SimpleNamespace(PresetSelected="sel", PresetSaved="saved")
        with mock.patch.object(orca, "LifecycleEvent", events, create=True), \
                mock.patch.object(sp, "refresh_snapshot", lambda: None):
            sp.SpoolerLoadFilaments().on_lifecycle_event(getattr(events, kind), types.SimpleNamespace(name=name, msg=msg))

    def test_a_saved_copy_sends_its_calibration_changes(self):
        self.event("PresetSelected", SPOOLER, "filament")
        self.event("PresetSelected", "My Black", "filament")  # OrcaSlicer picks the new copy
        self.event("PresetSaved", "My Black", "new")
        self.assertEqual(self.sent, [("Acme PLA Black @Snapmaker U1", {"filament_flow_ratio": ("0.95", "0.98")})])

    def test_not_from_a_spooler_preset(self):
        self.event("PresetSelected", "Generic PLA @U1", "filament")
        self.event("PresetSaved", "My Black", "new")
        self.event("PresetSelected", SPOOLER, "filament")
        self.event("PresetSaved", "Unrelated", "new")  # inherits something else
        self.assertEqual(self.sent, [])

    def test_another_filament_tweaked_after_picking_a_spooler_preset(self):
        # Review case: pick a Spooler preset, then the generic parent, tweak and save it.
        generic = Preset("Generic PLA @U1", {"inherits": "", "filament_flow_ratio": "0.98"})
        tweaked = Preset("My PLA", {"inherits": "Generic PLA @U1", "filament_flow_ratio": "0.9"})
        self.presets += [generic, tweaked]
        orca.host.preset_bundle = lambda: types.SimpleNamespace(filaments=Filaments(self.presets))
        self.event("PresetSelected", SPOOLER, "filament")
        self.event("PresetSelected", "Generic PLA @U1", "filament")
        self.event("PresetSaved", "My PLA", "new")
        self.assertEqual(self.sent, [])

    def test_a_copy_of_another_spooler_filament_does_not_match(self):
        red = Preset("Red copy", dict(self.presets[0]._config, default_filament_colour="#FF0000",
                                      filament_flow_ratio="0.9"))
        self.presets.append(red)
        orca.host.preset_bundle = lambda: types.SimpleNamespace(filaments=Filaments(self.presets))
        self.event("PresetSelected", SPOOLER, "filament")
        self.event("PresetSaved", "Red copy", "new")
        self.assertEqual(self.sent, [])

    def test_overwrites_and_other_preset_types_are_ignored(self):
        self.event("PresetSelected", SPOOLER, "filament")
        self.event("PresetSaved", "My Black", "overwrite")
        self.event("PresetSelected", "Some process", "print")
        self.assertEqual(self.sent, [])
        self.assertEqual(sp._recent_filaments, [SPOOLER])

    def test_nothing_changed_sends_nothing(self):
        self.presets[1] = Preset("My Black", dict(self.presets[0]._config, filament_settings_id="y"))
        orca.host.preset_bundle = lambda: types.SimpleNamespace(filaments=Filaments(self.presets))
        self.event("PresetSelected", SPOOLER, "filament")
        self.event("PresetSaved", "My Black", "new")
        self.assertEqual(self.sent, [])

    def test_turned_off_in_settings(self):
        with mock.patch.object(sp, "get_settings", return_value={"save_calibration": "never"}):
            self.event("PresetSelected", SPOOLER, "filament")
            self.event("PresetSaved", "My Black", "new")
        self.assertEqual(self.sent, [])


class WheelTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run([sys.executable, str(ROOT / "scripts" / "build.py")], check=True, capture_output=True)
        version = sp.PLUGIN_VERSION
        cls.path = ROOT / "dist" / "spooler_any.whl"
        cls.info = f"spooler-{version}.dist-info"

    def test_one_dist_info_with_name_version_and_pure_tag(self):
        with zipfile.ZipFile(self.path) as wheel:
            names = wheel.namelist()
            self.assertEqual({n.split("/")[0] for n in names if ".dist-info/" in n}, {self.info})
            metadata = wheel.read(f"{self.info}/METADATA").decode()
            self.assertIn("Name: Spooler\n", metadata)
            self.assertIn(f"Version: {sp.PLUGIN_VERSION}\n", metadata)
            self.assertIn("Tag: py3-none-any\n", wheel.read(f"{self.info}/WHEEL").decode())
            package = ROOT / "plugin" / "spooler"
            shipped = sorted(n.split("/", 1)[1] for n in names if n.startswith("spooler/"))
            self.assertEqual(shipped, sorted([f.name for f in package.glob("*.py")] + ["app.html"]))
            for name in shipped:
                self.assertEqual(wheel.read(f"spooler/{name}"), (package / name).read_bytes(), name)
            for name in shipped:   # each module small enough for Orca Cloud's review (150 kB a file), with a margin
                if name.endswith(".py"):
                    self.assertLess(len(wheel.read(f"spooler/{name}")), 140_000, name)

    def test_the_licence_and_notice_ship_in_the_wheel(self):
        """SPL-092"""
        with zipfile.ZipFile(self.path) as wheel:
            for name in ("LICENSE", "NOTICE.md"):
                self.assertEqual(wheel.read(f"{self.info}/licenses/{name}"), (ROOT / name).read_bytes(), name)

    def test_the_foundation_mit_and_the_page_licences_ship_in_the_wheel(self):
        """The ui-foundation's MIT licence (filmatch.py, mesh.py, wizard.py and the page's shared code) and every
        third-party licence of the page, from the pinned foundation, are listed in RECORD."""
        foundation = ROOT / "ui" / "node_modules" / "@orca-plugins" / "ui-foundation"
        notices = sorted(p.name for p in (foundation / "licenses").glob("*.txt"))
        self.assertEqual(len(notices), 12)
        with zipfile.ZipFile(self.path) as wheel:
            record = {line.split(",")[0] for line in wheel.read(f"{self.info}/RECORD").decode().splitlines()}
            mit = wheel.read(f"{self.info}/licenses/Orca-UI-Foundation.txt")
            self.assertEqual(mit, (foundation / "LICENSE").read_bytes().replace(b"\r\n", b"\n"))
            self.assertTrue(mit.startswith(b"MIT License\n") and b"Copyright (c) 2026 bloodf" in mit)
            for name in ["Orca-UI-Foundation.txt", "LICENSE", "NOTICE.md"] + notices:
                self.assertIn(f"{self.info}/licenses/{name}", record, name)
            for name in notices:
                self.assertEqual(wheel.read(f"{self.info}/licenses/{name}"),
                                 (foundation / "licenses" / name).read_bytes().replace(b"\r\n", b"\n"), name)

    def test_files_are_readable_when_unpacked(self):
        with zipfile.ZipFile(self.path) as wheel:
            for info in wheel.infolist():
                self.assertEqual(info.external_attr >> 16, 0o644, info.filename)

    def test_record_hashes_match(self):
        with zipfile.ZipFile(self.path) as wheel:
            for line in wheel.read(f"{self.info}/RECORD").decode().splitlines():
                name, digest, size = line.split(",")
                if not digest:
                    continue
                data = wheel.read(name)
                expected = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=").decode()
                self.assertEqual((digest, int(size)), (f"sha256={expected}", len(data)), name)

    def test_the_package_imports_and_marks_the_plugin_class(self):
        for name in [n for n in sys.modules if n == "spooler" or n.startswith("spooler.")]:
            del sys.modules[name]
        sys.path.insert(0, str(self.path))
        host = sys.modules["orca"]  # the stub the package will import: the last one any test made
        decorated = list(host.decorated)
        try:
            module = importlib.import_module("spooler")
            self.assertEqual(Path(module.__file__).name, "__init__.py")
            self.assertEqual(module.tab.ui_page(), (ROOT / "plugin" / "spooler" / "app.html").read_text(encoding="utf-8"))
            new = [cls for cls in host.decorated if cls not in decorated]
            self.assertEqual([cls.__name__ for cls in new], ["SpoolerPlugin"])
        finally:
            sys.path.remove(str(self.path))
            for name in [n for n in sys.modules if n == "spooler" or n.startswith("spooler.")]:
                del sys.modules[name]


class WheelLicenceGateTest(unittest.TestCase):
    """The build stops, naming what is missing, rather than ship a wheel without the foundation's licences."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(ROOT / "scripts"))   # build.py imports check_version from there
        spec = importlib.util.spec_from_file_location("spooler_build", ROOT / "scripts" / "build.py")
        cls.build = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.build)

    def copy(self, drop=None, change=None):
        """A copy of the installed foundation's licences and modules, with one file left out or changed."""
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        real = self.build.FOUNDATION
        for rel in ["LICENSE"] + [f"licenses/{n}.txt" for n in self.build.UI_NOTICES] + [f"python/{n}" for n in self.build.VENDORED]:
            if rel != drop:
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                (root / rel).write_bytes((real / rel).read_bytes() + (b"# changed\n" if rel == change else b""))
        return mock.patch.object(self.build, "FOUNDATION", root)

    def test_complete(self):
        with self.copy():
            texts = self.build.foundation_licenses()
        self.assertEqual(sorted(texts), sorted(["Orca-UI-Foundation.txt"] + [f"{n}.txt" for n in self.build.UI_NOTICES]))

    def test_stops_without_the_mit_licence_or_a_page_licence(self):
        for drop in ("LICENSE", "licenses/Vue.txt"):
            with self.subTest(drop=drop), self.copy(drop=drop), self.assertRaises(SystemExit) as stop:
                self.build.foundation_licenses()
            self.assertIn(drop.split("/")[-1], str(stop.exception.code))

    def test_stops_when_a_shipped_module_is_not_the_foundations(self):
        with self.copy(change="python/mesh.py"), self.assertRaises(SystemExit) as stop:
            self.build.foundation_licenses()
        self.assertIn("plugin/spooler/mesh.py differs", str(stop.exception.code))


class WheelDateTest(unittest.TestCase):
    """#242: Python reuses a cached .pyc while a module's date and size match, so every release dates its files anew."""

    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(ROOT / "scripts"))
        spec = importlib.util.spec_from_file_location("spooler_build", ROOT / "scripts" / "build.py")
        cls.build = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(cls.build)

    def wheel(self, core, epoch):
        """The dates and bytes of a wheel holding one module, built at SOURCE_DATE_EPOCH epoch."""
        dist = Path(self.enterContext(tempfile.TemporaryDirectory()))
        with mock.patch.object(self.build, "DIST", dist), mock.patch.dict("os.environ", {"SOURCE_DATE_EPOCH": str(epoch)}):
            out = self.build.build_wheel('# name = "Spooler"\n# version = "0.0.0"\n', {"spooler/core.py": core}, {})
        with zipfile.ZipFile(out) as wheel:
            return {info.filename: info.date_time for info in wheel.infolist()}, out.read_bytes()

    def test_two_releases_of_a_same_size_module_get_different_dates(self):
        old_dates, _ = self.wheel(b'PLUGIN_VERSION = "0.46.0"\n', 1_766_000_000)
        new_dates, _ = self.wheel(b'PLUGIN_VERSION = "0.50.0"\n', 1_767_000_000)
        self.assertNotEqual(old_dates["spooler/core.py"], new_dates["spooler/core.py"])
        self.assertEqual(new_dates["spooler/core.py"], tuple(time.gmtime(1_767_000_000)[:6]))

    def test_the_same_sources_and_date_give_the_same_bytes(self):
        self.assertEqual(self.wheel(b"x = 1\n", 1_767_000_000)[1], self.wheel(b"x = 1\n", 1_767_000_000)[1])

    def test_without_source_date_epoch_the_commit_date(self):
        commit = int(subprocess.run(["git", "log", "-1", "--format=%ct"], cwd=ROOT, capture_output=True, text=True,
                                    check=True).stdout)
        env = {k: v for k, v in os.environ.items() if k != "SOURCE_DATE_EPOCH"}
        with mock.patch.dict("os.environ", env, clear=True):
            self.assertEqual(self.build.source_date(), time.gmtime(commit)[:6])


if __name__ == "__main__":
    unittest.main()
