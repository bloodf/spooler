"""GitHub #175: a Moonraker with logins on (force_logins) answers 401 to Spooler. That is a Moonraker that needs an
API key, not "not a Moonraker printer"; the key goes as X-Api-Key, from the printer's own saved key or else its
OrcaSlicer preset's printhost_apikey; and Spooler checks again later and on Refresh instead of giving up."""
import io
import logging
import threading
import unittest
import urllib.error
from unittest import mock

from plugin_loader import load
from test_audit_fixes import FakeServer

sp, orca = load()

KEY = "0123456789abcdef0123456789abcdef"
INFO = b'{"result": {"klippy_state": "ready", "moonraker_version": "v0.9"}}'


def key_of(request):
    return next((v for k, v in request["headers"].items() if k.lower() == "x-api-key"), None)


def _http(code):
    return urllib.error.HTTPError("http://k/server/info", code, "x", {}, io.BytesIO())


class ProbeTest(unittest.TestCase):
    def tearDown(self):
        sp._moonraker._keys.clear()
        sp._moonraker._preset_keys.clear()

    def test_401_and_403_mean_moonraker_needs_a_login(self):
        for code in (401, 403):
            with mock.patch.object(sp._moonraker, "_moon_get", side_effect=_http(code)), \
                    self.assertRaises(sp.MoonAuthError):
                sp._moonraker.is_moonraker("http://k")
            with mock.patch.object(sp._moonraker, "is_moonraker", side_effect=sp.MoonAuthError("http://k", code)), \
                    self.assertRaises(sp.MoonAuthError):
                sp.printer_kind("http://k")
        with mock.patch.object(sp._moonraker, "_moon_get", side_effect=_http(404)):
            self.assertFalse(sp._moonraker.is_moonraker("http://k"))   # still "not Moonraker"

    def test_key_sent_as_x_api_key_saved_key_first_then_preset(self):
        routes = {"/server/info": (200, {}, INFO), "/server/spoolman/spool_id": (200, {}, b'{"result": {}}'),
                  "/server/files/gcodes/a.gcode": (200, {}, b"G1")}
        with FakeServer(routes) as server:
            base = f"http://127.0.0.1:{server.port}"
            sp._moonraker._moon_get(base, "/server/info")
            self.assertIsNone(key_of(server.requests[-1]))
            sp._moonraker.note_preset_key(base, f"  {KEY}\n")
            sp._moonraker._moon_get(base, "/server/info")
            self.assertEqual(key_of(server.requests[-1]), KEY)
            sp._moonraker.set_saved_key(base, "saved-key")
            sp._moonraker._moon_post(base, "/server/spoolman/spool_id", {"spool_id": 1})
            self.assertEqual(key_of(server.requests[-1]), "saved-key")
            with sp._moon_open({"ip": base}, "/server/files/gcodes/a.gcode") as resp:
                resp.read()
            self.assertEqual(key_of(server.requests[-1]), "saved-key")
        other = "http://10.9.9.9"
        self.assertEqual(sp._moonraker.moon_headers(other), {})   # a key goes only to its own host

    def test_a_key_never_reaches_the_log(self):
        sp._moonraker.note_preset_key("http://k", KEY)
        stream = io.StringIO()
        handler = logging.StreamHandler(stream)
        for f in sp.log.filters:
            handler.addFilter(f)
        sp.log.addHandler(handler)
        try:
            with mock.patch.object(sp._moonraker, "_moon_get", side_effect=_http(401)):
                try:
                    sp._moonraker.is_moonraker("http://k")
                except sp.MoonAuthError as exc:
                    sp.log.warning("probe: %s %r", exc, exc)
        finally:
            sp.log.removeHandler(handler)
        self.assertNotIn(KEY, stream.getvalue())


class Stop(threading.Event):
    """Stops after n waits, noting each timeout."""

    def __init__(self, n=1):
        super().__init__()
        self.n, self.waits = n, []

    def wait(self, timeout=None):
        self.waits.append(timeout)
        if len(self.waits) >= self.n:
            self.set()
        return self.is_set()


class MoonRunAuthTest(unittest.TestCase):
    PID = "auto-auth"
    LINK = {"ip": "http://10.0.0.9:7125", "name": "U1", "kind": "moonraker"}

    def setUp(self):
        self.live = {"seen": 0.0, "printers": {}, "links": {}, "keep": False}
        for patcher in (mock.patch.object(sp._live_updates, "_live", self.live),
                        mock.patch.object(sp._live_updates, "_live_active", return_value=True),
                        mock.patch.object(sp._live_updates, "_link_done"),
                        mock.patch.object(sp._peers, "kobra_holds", return_value=None),
                        mock.patch.object(sp._core, "_report")):
            patcher.start()
            self.addCleanup(patcher.stop)
        self.addCleanup(sp._moonraker._keys.clear)

    def probed_twice(self, answer):
        """Run the link with no wait between checks until the second check; how many checks it made."""
        stop, calls = threading.Event(), []

        def kind(base):
            calls.append(base)
            if len(calls) == 2:
                stop.set()
            if isinstance(answer, Exception):
                raise answer
            return answer
        with mock.patch.object(sp, "printer_kind", side_effect=kind), mock.patch.object(sp._anycubic, "MOON_RECHECK", 0.0):
            sp._moon_run(self.PID, self.LINK, stop)
        return len(calls)

    def test_needs_a_login_then_checks_again(self):
        self.assertEqual(self.probed_twice(sp.MoonAuthError(self.LINK["ip"], 401)), 2)   # not given up after one answer
        self.assertEqual(self.live["links"][self.PID], "moon_auth")

    def test_refused_key_says_so(self):
        link = dict(self.LINK, code="wrong")
        with mock.patch.object(sp, "printer_kind", side_effect=sp.MoonAuthError(link["ip"], 401)):
            sp._moon_run(self.PID, link, Stop(n=1))
        self.assertEqual(self.live["links"][self.PID], "moon_key")

    def test_saved_key_used_by_the_link(self):
        link = dict(self.LINK, code=KEY)
        with mock.patch.object(sp, "printer_kind", return_value="none"):
            sp._moon_run(self.PID, link, Stop(n=1))
        self.assertEqual(sp._moonraker.moon_headers(link["ip"]), {"X-Api-Key": KEY})

    def test_not_moonraker_is_checked_again_later(self):
        self.assertEqual(self.probed_twice("none"), 2)
        self.assertEqual(self.live["links"][self.PID], "none")

    def test_refresh_cuts_the_wait_short(self):
        stop = threading.Event()
        calls = []

        def kind(base):
            calls.append(base)
            if len(calls) == 2:
                stop.set()
            raise sp.MoonAuthError(base, 401)
        with mock.patch.object(sp, "printer_kind", side_effect=kind), \
                mock.patch.object(sp._anycubic, "MOON_RECHECK", 3600.0), \
                mock.patch.object(sp._anycubic, "RECHECK_TICK", 0.01):
            thread = threading.Thread(target=sp._moon_run, args=(self.PID, self.LINK, stop), daemon=True)
            thread.start()
            for _ in range(200):
                if calls:
                    break
                threading.Event().wait(0.01)
            sp._live_updates.recheck_links()   # the Refresh button
            thread.join(5)
        self.assertFalse(thread.is_alive())
        self.assertEqual(len(calls), 2)


class PresetKeyTest(unittest.TestCase):
    def tearDown(self):
        sp._moonraker._preset_keys.clear()

    def bundle(self, *presets):
        class Root:
            name, is_system, is_visible = "Root", True, True

            def config_value(self, k):
                return ""

        class Printers:
            items = [*presets, Root()]

            def size(self):
                return len(self.items)

            def preset(self, i):
                return self.items[i]

            def find_preset(self, name):
                return next((p for p in self.items if p.name == name), None)

            def selected_preset(self):
                return self.items[0]
        return type("B", (), {"printers": Printers()})()

    def preset(self, name, host, key, host_type):
        cfg = {"print_host": host, "printhost_apikey": key, "inherits": "Root", "host_type": host_type}
        return type("P", (), {"name": name, "is_system": False, "is_visible": True, "is_user": lambda self: True,
                              "config_value": lambda self, k: cfg.get(k, "")})()

    def test_only_hosts_that_can_be_klipper_anycubic_or_elegoo_are_read(self):
        """SPL-058 (owner): a PrusaConnect or Obico host is never probed; the API key goes only to a Moonraker-style one."""
        found = sp.target_printers(self.bundle(
            self.preset("Cloud", "connect.prusa3d.com", KEY, "prusaconnect"),
            self.preset("Obico", "app.obico.io", KEY, "obico"),
            self.preset("Klipper", "10.0.0.9:7125", KEY, "octoprint"),
            self.preset("CC", "10.0.0.8", KEY, "elegoolink")))
        self.assertEqual(sorted(h for e in found for h in e["hosts"]), ["http://10.0.0.8", "http://10.0.0.9:7125"])
        self.assertEqual(sorted(sp._moonraker._preset_keys), ["10.0.0.9:7125"])

    def test_preset_key_read_but_never_in_the_snapshot(self):
        class Preset:
            def __init__(self, name, host, key):
                self.name, self.is_system, self.is_visible, self._cfg = name, False, True, {
                    "print_host": host, "printhost_apikey": key, "inherits": "Root"}

            def config_value(self, k):
                return self._cfg.get(k, "")

            def is_user(self):
                return True

        class Root(Preset):
            def __init__(self):
                super().__init__("Root", "", "")
                self.is_system = True

        class Printers:
            def __init__(self):
                self.items = [Preset("Mine", "10.0.0.9:7125", KEY), Root()]

            def size(self):
                return len(self.items)

            def preset(self, i):
                return self.items[i]

            def find_preset(self, name):
                return next((p for p in self.items if p.name == name), None)

            def selected_preset(self):
                return self.items[0]

        bundle = type("B", (), {"printers": Printers()})()
        found = sp.target_printers(bundle)
        self.assertNotIn(KEY, repr(found))
        self.assertEqual(sp._moonraker.moon_headers("http://10.0.0.9:7125"), {"X-Api-Key": KEY})


if __name__ == "__main__":
    unittest.main()
