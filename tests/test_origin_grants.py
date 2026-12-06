"""GitHub #168: the saved Spoolman and printer addresses are declared at load as scheme://host, which OrcaSlicer
grants for every path, query and port on that host, so no URL on them is asked about at runtime. OrcaSlicer 2.5.3
refuses orca.request_permissions() outside register_capabilities ("called outside plugin discovery context"), so a
runtime need (OFD's consent) asks for its scheme://host through the audit hook instead."""
import sys
import types
import unittest
import urllib.parse
from unittest import mock

from plugin_loader import load

sp, orca = load()

_events: list | None = None


def _hook(event, args):
    if _events is not None and event == "urllib.Request":
        _events.append(args[0])


sys.addaudithook(_hook)


def orca_grants(granted: list, url: str) -> bool:
    """PluginAuditManager::network_permission_matches for a URL target: an exact entry, or a canonical scheme://host
    entry for the URL's host (any port, path or query)."""
    parts = urllib.parse.urlsplit(url)
    host = parts.hostname or ""
    origin = f"{parts.scheme}://{f'[{host}]' if ':' in host else host}"
    return url in granted or origin in granted


class OriginGrantsTest(unittest.TestCase):
    def setUp(self):
        self.saved = sp.get_settings()

    def tearDown(self):
        sp.save_settings(self.saved)

    def declare(self, **settings):
        sp.update_settings(settings)
        return sp.permission_targets()["network_http"]

    def test_saved_addresses_declared_as_origins(self):
        urls = self.declare(spoolman_url="http://user:pw@Spoolman.LAN:7912/base",
                            printers={"spoolman": [{"type": "prusalink", "ip": "10.0.0.5:8080"}],
                                      "bambu": [{"type": "octoprint", "ip": "https://octo.lan"}]},
                            network_origins=["http://10.0.0.9", "ftp://junk", "not a host", 7])
        for want in ("http://spoolman.lan", "http://10.0.0.5", "https://octo.lan", "http://10.0.0.9"):
            self.assertIn(want, urls)
        self.assertFalse([u for u in urls if "pw" in u or "7912" in u or "junk" in u])
        self.assertTrue(all(urls))

    def test_no_runtime_prompt_for_urls_on_a_granted_host(self):
        urls = self.declare(spoolman_url="http://spoolman.lan:7912", network_origins=["http://10.0.0.9"])
        for url in ("http://spoolman.lan:7912/api/v1/spool/26", "http://spoolman.lan:7912/api/v1/info",
                    "http://10.0.0.9/server/files/metadata?filename=Body1_PETG_31.7g.gcode",
                    "http://10.0.0.9:7125/printer/objects/query?print_stats"):
            self.assertTrue(orca_grants(urls, url), url)

    def test_settings_found_when_storage_raises_at_register(self):
        def storage():
            raise RuntimeError("plugin.storage() must be called from a plugin callback")
        sp.update_settings({"spoolman_url": "http://spoolman.lan:7912"})
        declared = []
        with mock.patch.object(orca.host, "plugin", types.SimpleNamespace(storage=storage), create=True), \
                mock.patch.object(orca, "request_permissions", lambda **kw: declared.append(kw), create=True):
            sp.request_permissions()
        self.assertIn("http://spoolman.lan", declared[0]["network_http"])

    def test_moonraker_hosts_from_presets_are_remembered_for_the_next_load(self):
        snapshot = {"printers": [{"hosts": ["http://10.0.0.7:7125"], "label": "U1"}]}
        with mock.patch.object(sp._filament_profiles, "profile_snapshot", return_value=snapshot), \
                mock.patch.object(sp._capabilities, "auto_keep_check"):
            sp.refresh_snapshot()
            sp.refresh_snapshot()
        self.assertEqual(sp.get_settings()["network_origins"].count("http://10.0.0.7"), 1)
        self.assertIn("http://10.0.0.7", sp.permission_targets()["network_http"])

    def test_ofd_consent_never_calls_request_permissions_at_runtime(self):
        global _events

        def refuse(**kw):
            raise ValueError("request_permissions() called outside plugin discovery context")
        sp.set_ofd_consent(False)
        _events = []
        try:
            with mock.patch.object(orca, "request_permissions", refuse, create=True), \
                    mock.patch.object(sp, "spawn"), self.assertNoLogs(sp.log, "ERROR"):
                sp.start_spool_action({"action": "ofd_suggest", "consent": True}, lambda _: None)
            asked = list(_events)
        finally:
            _events = None
            sp.set_ofd_consent(False)
        self.assertEqual(asked, [sp.OFD_ORIGIN])   # the bare origin: approved once for every OFD URL


class DamagedSettingsAtLoadTest(unittest.TestCase):
    """Review round 3: a damaged settings file was repaired (moved aside, the last good copy written back) while
    the permission targets were worked out, inside register_capabilities and before request_permissions, so
    OrcaSlicer refused or asked about each of those writes. At load it is now read only; the repair waits for
    the grant."""

    def setUp(self):
        import json
        import tempfile
        from pathlib import Path
        self.root = Path(tempfile.mkdtemp(prefix="spooler-damaged-"))
        self.file = self.root / sp.SETTINGS_FILENAME
        self.file.write_text("{broken", encoding="utf-8")
        self.file.with_name(self.file.name + ".bak").write_text(
            json.dumps({"spoolman_url": "http://spoolman.lan:7912"}), encoding="utf-8")
        self.writes, self.state = [], {"on": False, "declared": False}
        sys.addaudithook(self.hook)

    def hook(self, event, args):
        if not self.state["on"] or self.state["declared"]:
            return
        write = event in ("os.rename", "os.replace", "os.mkdir", "os.remove", "os.chmod")
        if event == "open":
            mode = args[1]
            write = isinstance(mode, str) and any(c in mode for c in "wax+")
        if write and str(self.root) in str(args[0]):
            self.writes.append(event)
            raise PermissionError("writes refused before request_permissions")

    def test_read_only_until_the_grant_then_repaired(self):
        declared = []

        def request(**kw):
            self.state["declared"] = True
            declared.append(kw)
        with mock.patch.object(sp._core, "SETTINGS_FILE", self.file), \
                mock.patch.object(sp._core, "OLD_SETTINGS", self.root / "none.json"), \
                mock.patch.object(orca, "request_permissions", request, create=True):
            self.state["on"] = True
            try:
                sp.request_permissions()
            finally:
                self.state["on"] = False
            self.assertEqual(self.writes, [])
            self.assertIn("http://spoolman.lan", declared[0]["network_http"])   # the last good copy, in memory
            self.assertEqual(self.file.read_text(encoding="utf-8"), "{broken")   # untouched before the grant
            self.assertEqual(sp.get_settings()["spoolman_url"], "http://spoolman.lan:7912")   # after it: repaired
        self.assertIn("spoolman.lan", self.file.read_text(encoding="utf-8"))
        self.assertTrue((self.root / (self.file.name + ".bad")).exists())


if __name__ == "__main__":
    unittest.main()
