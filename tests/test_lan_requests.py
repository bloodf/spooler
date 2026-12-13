"""Spoolman and Moonraker requests go through http.client (core.lan_urlopen), not urllib.request.

OrcaSlicer's plugin audit matches a urllib.Request grant against the full URL, query included, so every new G-code
file name (/server/files/metadata?filename=...) and every spool id (/api/v1/spool/<id>) asked the user again, and the
request failed while the prompt was open. http.client's events carry only the host and port: one grant covers them."""
import json
import sys
import unittest
import urllib.error
import urllib.request
from unittest import mock

from plugin_loader import load
from test_audit_fixes import FakeServer

sp, orca = load()

_events: list | None = None


def _hook(event, args):
    if _events is not None and event in ("urllib.Request", "http.client.connect"):
        _events.append((event, args))


sys.addaudithook(_hook)


class Audited:
    """Records the audit events OrcaSlicer's permission hook keys on, while the block runs."""

    def __enter__(self):
        global _events
        _events = []
        return _events

    def __exit__(self, *exc):
        global _events
        _events = None


class LanUrlopenTest(unittest.TestCase):
    def test_no_urllib_request_event_and_host_only_connect(self):
        routes = {f"/server/files/metadata?filename=Body{i}.gcode": (200, {}, b'{"result": {}}') for i in range(3)}
        with FakeServer(routes) as server, Audited() as events:
            for i in range(3):
                with sp.lan_urlopen(f"http://127.0.0.1:{server.port}/server/files/metadata?filename=Body{i}.gcode") as r:
                    self.assertEqual(r.status, 200)
        self.assertFalse([e for e in events if e[0] == "urllib.Request"])
        connects = [args[1:] for name, args in events if name == "http.client.connect"]
        self.assertEqual(connects, [("127.0.0.1", server.port)] * 3)  # same target every time: one grant

    def test_method_body_and_headers(self):
        with FakeServer({"/api/v1/spool/5": (200, {}, b'{"id": 5}')}) as server:
            req = urllib.request.Request(f"http://127.0.0.1:{server.port}/api/v1/spool/5", method="PATCH",
                                         data=json.dumps({"location": "T1"}).encode(),
                                         headers={"Content-Type": "application/json", "Authorization": "Basic x"})
            with sp.lan_urlopen(req) as resp:
                self.assertEqual(json.loads(resp.read()), {"id": 5})
        seen = server.requests[-1]
        self.assertEqual(seen["method"], "PATCH")
        self.assertEqual(json.loads(seen["body"]), {"location": "T1"})
        self.assertEqual(seen["headers"]["Authorization"], "Basic x")

    def test_non_2xx_raises_http_error(self):
        with FakeServer({}) as server, self.assertRaises(urllib.error.HTTPError) as ctx:
            sp.lan_urlopen(f"http://127.0.0.1:{server.port}/missing")
        self.assertEqual(ctx.exception.code, 404)

    def test_nothing_listening_is_url_error_with_os_reason(self):
        with FakeServer({}) as server:
            port = server.port
        with self.assertRaises(urllib.error.URLError) as ctx:
            sp.lan_urlopen(f"http://127.0.0.1:{port}/", timeout=2)
        self.assertIsInstance(ctx.exception.reason, OSError)

    def test_same_host_redirect_followed_other_host_refused(self):
        with FakeServer({"/old": (302, {"Location": "/new"}, b""), "/new": (200, {}, b"ok"),
                         "/away": (302, {"Location": "http://example.com/x"}, b"")}) as server:
            with sp.lan_urlopen(f"http://127.0.0.1:{server.port}/old") as resp:
                self.assertEqual(resp.read(), b"ok")
            with self.assertRaises(urllib.error.HTTPError):
                sp.lan_urlopen(f"http://127.0.0.1:{server.port}/away")

    def test_a_write_redirected_with_301_or_302_is_not_resent_as_a_get(self):
        """SPL-026: only a POST becomes a GET; a PATCH, PUT or DELETE redirected raises and is never re-sent."""
        routes = {"/old": (301, {"Location": "/new"}, b""), "/new": (200, {}, b"{}"), "/o2": (302, {"Location": "/new"}, b"")}
        with FakeServer(routes) as server:
            for method, path in (("PATCH", "/old"), ("PUT", "/o2"), ("DELETE", "/old")):
                req = urllib.request.Request(f"http://127.0.0.1:{server.port}{path}", data=b"{}", method=method)
                with self.assertRaises(urllib.error.HTTPError):
                    sp.lan_urlopen(req)
            self.assertNotIn("GET", [r["method"] for r in server.requests])
            req = urllib.request.Request(f"http://127.0.0.1:{server.port}/old", data=b"{}", method="POST")
            with sp.lan_urlopen(req) as resp:
                self.assertEqual(resp.read(), b"{}")
            self.assertEqual(server.requests[-1]["method"], "GET")

    def test_a_bad_port_or_bracket_is_url_error(self):
        """SPL-027"""
        for url in ("http://127.0.0.1:99999/x", "http://127.0.0.1:abc/x", "http://[::1/x"):
            with self.assertRaises(urllib.error.URLError, msg=url):
                sp.lan_urlopen(url)

    def test_an_answer_over_the_cap_is_url_error(self):
        """SPL-036: a body past READ_MAX (or the read deadline) is refused, not read into memory for good."""
        with FakeServer({"/big": (200, {}, b"x" * 300_000)}) as server, mock.patch.object(sp._core, "READ_MAX", 100_000):
            with sp.lan_urlopen(f"http://127.0.0.1:{server.port}/big") as resp, self.assertRaises(urllib.error.URLError):
                resp.read()
        with FakeServer({"/big": (200, {}, b"x" * 300_000)}) as server, mock.patch.object(sp._core, "READ_TIME_FACTOR", -10):
            with sp.lan_urlopen(f"http://127.0.0.1:{server.port}/big") as resp, self.assertRaises(urllib.error.URLError):
                resp.read()

    def test_only_http(self):
        with self.assertRaises(urllib.error.URLError):
            sp.lan_urlopen("file:///etc/passwd")


class CallersUseLanUrlopenTest(unittest.TestCase):
    """The Spoolman and Moonraker paths never reach urllib.request.urlopen."""

    def test_spoolman_moonraker_and_job_file(self):
        meta = {"result": {"filament_weights": [12.5]}}
        routes = {"/api/v1/spool/7": (200, {}, b'{"id": 7}'),
                  "/server/files/metadata?filename=Body1_PETG.gcode": (200, {}, json.dumps(meta).encode())}
        with FakeServer(routes) as server, \
                mock.patch.object(sp.urllib.request, "urlopen", side_effect=AssertionError("urllib.request")), \
                Audited() as events:
            base = f"http://127.0.0.1:{server.port}"
            self.assertEqual(sp._spoolman_open(base, "spool/7", "PATCH", {"location": None}), {"id": 7})
            self.assertEqual(sp._moon_get(base, "/server/files/metadata?filename=Body1_PETG.gcode"), meta["result"])
        self.assertFalse([e for e in events if e[0] == "urllib.Request"])


if __name__ == "__main__":
    unittest.main()
