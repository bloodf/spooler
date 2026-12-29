"""Edge cases for Anycubic LAN mode: garbled HTTP, odd credentials, MQTT reports that break or lie, and the poll loop."""
import json
import socket
import threading
import unittest
import urllib.error
from unittest import mock

from plugin_loader import load

sp, orca = load()

TOKEN = "0123456789abcdefabcdefghijklmnop"  # the AES key is token[16:32]
IV = "0123456789ABCDEF"
# openssl enc -aes-128-cbc -K <"abcdefghijklmnop"> -iv <"0123456789ABCDEF"> -base64 of:
ENC_LIST = "IJPrAY9FpnxcKqEgk+NZLQ=="          # [1, 2]
ENC_NO_MODEL = ("pBrpB93zvuiCwGvI+vesEUW90RY1kKRimmF7RLLljepzDZnvL0X9vSX+TxXvRFdDqaCm9IqBO1zdjrYHahmuI+D1BrghjDFQG5MuBnn+"
                "GM2mGNAsfI1XNmaPs6Op/Kly")       # every key but modelId
ENC_NO_PK = ("pBrpB93zvuiCwGvI+vesEUW90RY1kKRimmF7RLLljepzDZnvL0X9vSX+TxXvRFdDqaCm9IqBO1zdjrYHahmuI1W8kQFccWr1tSkfgYtsxxk=")
ENC_NOT_UTF8 = "4aKRxY7nmrAHyD5Sxfr47g=="     # b"\xff\xfe"


def reply(info, token=IV, code=200):
    return {"code": code, "data": {"info": info, "token": token}}


class AesEdgeTest(unittest.TestCase):
    def test_bad_inputs(self):
        for key, iv, data in ((b"short", IV.encode(), bytes(16)), (b"k" * 16, b"iv", bytes(16)),
                              (b"k" * 16, IV.encode(), b""), (b"k" * 16, IV.encode(), bytes(17))):
            with self.assertRaises(ValueError):
                sp.aes128_cbc_decrypt(key, iv, data)


class DecryptBundleTest(unittest.TestCase):
    def test_wrong_shapes_are_value_errors(self):
        # Every bad answer is a ValueError: the poll loop shows anything else's raw text ("'list' object has
        # no attribute 'get'") as the printer's problem.
        cases = [reply(ENC_LIST), reply(ENC_NOT_UTF8), reply(ENC_NO_MODEL), reply(ENC_NO_PK),
                 reply(12345), reply("not base64 ü"), reply(ENC_LIST, token="short"), reply(ENC_LIST, token=["x"]),
                 {"code": 200, "data": "x"}, {"code": "200", "data": {"info": "a", "token": "b"}}, [], None]
        for case in cases:
            with self.assertRaises(ValueError, msg=repr(case)):
                sp.kx_decrypt_bundle(case, TOKEN)

    def test_unicode_token_key(self):
        with self.assertRaises(ValueError):
            sp.kx_decrypt_bundle(reply(ENC_LIST), "0123456789abcdef" + "é" * 16)


class FakeHTTPResponse:
    def __init__(self, status=200, body=b"{}", fail=None):
        self.status, self.reason, self.headers, self.body, self.fail = status, "R", {}, body, fail

    def read(self, n=-1):
        if self.fail:
            raise self.fail
        return self.body[:n] if n >= 0 else self.body


class FakeConn:
    made = []

    def __init__(self, host, port, timeout=None, answer=None):
        self.host, self.port, self.closed, self.answer = host, port, False, answer
        FakeConn.made.append(self)

    def request(self, method, path, body=None, headers=None):
        self.method, self.path = method, path

    def getresponse(self):
        if isinstance(self.answer, BaseException):
            raise self.answer
        return self.answer

    def close(self):
        self.closed = True


class KxHttpTest(unittest.TestCase):
    def http(self, answer, url="http://10.0.0.9:18910/info", post=False):
        FakeConn.made = []
        conn = lambda host, port, timeout=None: FakeConn(host, port, timeout, answer)  # noqa: E731
        with mock.patch("http.client.HTTPConnection", conn), mock.patch("http.client.HTTPSConnection", conn):
            return sp._kx_http(url, post)

    def test_good_and_query(self):
        self.assertEqual(self.http(FakeHTTPResponse(body=b'{"a": "\xc3\xbc"}')), {"a": "ü"})
        self.http(FakeHTTPResponse(), "https://h/ctrl?x=1&y=2", post=True)
        conn = FakeConn.made[0]
        self.assertEqual((conn.method, conn.path, conn.closed), ("POST", "/ctrl?x=1&y=2", True))
        self.http(FakeHTTPResponse(), "http://h")
        self.assertEqual(FakeConn.made[0].path, "/")

    def test_not_http(self):
        for url in ("ftp://h/x", "http:///nohost", "file:///etc/passwd"):
            with self.assertRaises(ValueError):
                self.http(FakeHTTPResponse(), url)

    def test_non_200_is_http_error_and_closes(self):
        for status in (301, 401, 404, 500):
            with self.assertRaises(urllib.error.HTTPError) as ctx:
                self.http(FakeHTTPResponse(status=status))
            self.assertEqual(ctx.exception.code, status)
            self.assertTrue(FakeConn.made[0].closed)

    def test_garbled_answers(self):
        import http.client
        for answer in (http.client.BadStatusLine("SSH-2.0"), FakeHTTPResponse(fail=http.client.IncompleteRead(b"{")),
                       FakeHTTPResponse(body=b"x" * (sp.KX_MAX_BODY + 5)), FakeHTTPResponse(body=b"<html>"),
                       FakeHTTPResponse(body=b"\xff\xfe")):
            with self.assertRaises(ValueError, msg=repr(answer)):
                self.http(answer)

    def test_drops_are_os_errors(self):
        for exc in (ConnectionResetError(), socket.timeout("timed out"), ConnectionRefusedError()):
            with self.assertRaises(OSError):
                self.http(exc)
        with self.assertRaises(OSError):
            self.http(FakeHTTPResponse(fail=TimeoutError()))


class KxInfoTest(unittest.TestCase):
    def test_info_shapes(self):
        for answer in ([], {"token": "short", "ctrlInfoUrl": "http://x"}, {"token": "x" * 32}, None):
            with mock.patch.object(sp, "_kx_http", return_value=answer), self.assertRaises(ValueError):
                sp.kx_info("http://10.0.0.9")

    def test_credentials_url_checks(self):
        info = {"token": TOKEN, "ctrlInfoUrl": "ftp://10.0.0.9/ctrl"}
        with mock.patch.object(sp, "kx_info", return_value=info), self.assertRaises(ValueError):
            sp.kx_credentials("http://10.0.0.9")
        info = {"token": TOKEN, "ctrlInfoUrl": "http://10.0.0.9:18910/ctrl?a=1"}
        with mock.patch.object(sp, "kx_info", return_value=info), \
             mock.patch.object(sp, "_kx_http", return_value={"code": 500}) as http, self.assertRaises(ValueError):
            sp.kx_credentials("http://10.0.0.9")
        url = http.call_args[0][0]
        self.assertIn("?a=1&ts=", url)
        self.assertTrue(http.call_args[1]["post"])


class RedactTest(unittest.TestCase):
    def test_nested_and_unicode(self):
        doc = {"type": "info", "data": {"sn": "ABC", "list": [{"token": "x"}, "printer at 10.0.0.9", "ÜNÏCÖDE 日本"],
                                        "name": "abcdefghijklmnopqrstu", "n": 5, "ok": None}}
        out = sp.kx_redact(doc)
        self.assertEqual(out["data"]["sn"], "<redacted>")
        self.assertEqual(out["data"]["list"][0]["token"], "<redacted>")
        self.assertEqual(out["data"]["list"][1], "printer at <ip>")
        self.assertEqual(out["data"]["list"][2], "ÜNÏCÖDE 日本")
        self.assertEqual(out["data"]["name"], "<redacted>")   # SPL-107: printer and file names too
        out = sp.kx_redact({"data": {"filename": "my secret project.gcode", "printer_name": "Workshop", "progress": 40}})
        self.assertEqual(out["data"], {"filename": "<redacted>", "printer_name": "<redacted>", "progress": 40})

    def test_capture_once_per_type(self):
        seen = set()
        with self.assertLogs(sp._core.log, "INFO") as logs:
            sp.kx_capture({"type": "Info", "data": [1]}, seen, "a/b/c/d/e/f/g/info/report")
            sp.kx_capture({"type": "info"}, seen)
            sp.kx_capture(["not", "a", "dict"], seen)
        self.assertEqual(len(logs.output), 2)
        self.assertEqual(seen, {"info", "?"})


class TrayEdgeTest(unittest.TestCase):
    def test_odd_slot_values(self):
        self.assertEqual(sp.kx_tray(0, None, [], ""), {"id": "0"})
        self.assertEqual(sp.kx_tray(0, {"type": "PLA", "status": 0}, [], ""), {"id": "0"})
        for pct in (float("nan"), True, 100, -1, "50"):
            self.assertIsNone(sp.kx_tray(1, {"type": "PLA", "consumables_percent": pct}, [], "")["remain"], pct)
        out = sp.kx_tray(1, {"type": "PLA", "color": [999, -5, 10 ** 20], "consumables_percent": 0}, [], "")
        self.assertEqual((out["tray_color"], out["remain"]), ("FF00FFFF", 0))
        self.assertEqual(sp.kx_tray(1, {"type": "PLA", "color": [1.5, 2, 3]}, [], "")["tray_color"], "")

    def test_box_ids_and_indices(self):
        self.assertIsNone(sp._kx_box_id({"id": True}))
        self.assertIsNone(sp._kx_box_id({"id": -2}))
        self.assertIsNone(sp._kx_box_id("box"))
        self.assertEqual(sp._kx_place([{"index": 9}, {"index": "1"}, "junk"], 4), [])
        self.assertEqual(sp._kx_place([{"index": 2, "t": "x"}, {"t": "y"}], 4), [None, None, {"index": 2, "t": "x"}])


class MergeBoxesTest(unittest.TestCase):
    OLD = [{"id": 0, "slots": [{"index": 0, "type": "PLA"}, {"index": 1, "type": "PETG"}]}]

    def test_report_without_a_box_list_keeps_the_boxes(self):
        # Only an empty list (the printer saying it has none) clears the boxes; a null or garbled
        # multi_color_box says nothing about them.
        for new in (None, {"id": 0}, "x", 5):
            self.assertEqual(sp.kx_merge_boxes(self.OLD, new), self.OLD, new)
        self.assertEqual(sp.kx_merge_boxes(self.OLD, []), [])
        self.assertEqual(sp.kx_merge_boxes(None, None), [])

    def test_partial_slots_and_unindexed(self):
        out = sp.kx_merge_boxes(self.OLD, [{"id": 0, "slots": [{"index": 1, "type": "ABS"}]}, {"slots": []}])
        self.assertEqual([s["type"] for s in out[0]["slots"]], ["PLA", "ABS"])
        out = sp.kx_merge_boxes(self.OLD, [{"id": 0, "slots": [{"type": "TPU"}]}])
        self.assertEqual(out[0]["slots"], [{"type": "TPU"}])
        out = sp.kx_merge_boxes(self.OLD, [{"id": 0, "temp": 30}])
        self.assertEqual((out[0]["temp"], len(out[0]["slots"])), (30, 2))


class ReportEdgeTest(unittest.TestCase):
    def test_odd_boxes_and_external(self):
        out = sp.kx_report("nope", {"type": "PLA", "color": [1, 2, 3]}, [])
        self.assertEqual(out["print"]["ams"]["ams"], [])
        self.assertEqual(out["print"]["vt_tray"]["id"], str(sp._moonraker.MOON_EXT))
        out = sp.kx_report([{"id": 10 ** 6, "slots": "x"}, {"id": -1, "slots": []}], None, [])
        units = out["print"]["ams"]["ams"]
        self.assertEqual([(u["id"], u["size"]) for u in units], [(str(10 ** 6), 4), (str(10 ** 6 + 1), 3)])


class FakeSocket:
    """A printer's MQTT side: the packets given, then silence (which stops the session)."""

    def __init__(self, stop, packets, connack=b"\x20\x02\x00\x00"):
        self.incoming = bytearray(connack + b"".join(packets))
        self.sent, self.stop = [], stop

    def settimeout(self, value):
        pass

    def sendall(self, data):
        self.sent.append(bytes(data))

    def recv(self, size):
        if not self.incoming:
            self.stop.set()
            raise socket.timeout()
        chunk, self.incoming = bytes(self.incoming[:size]), self.incoming[size:]
        return chunk

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False


BUNDLE = {"deviceId": "X1", "modelId": 20030, "username": "u", "password": "p", "devicecrt": "C", "devicepk": "K"}
LINK = {"ip": "http://10.0.0.9", "name": "Kobra X"}


def publish(doc, kind="multiColorBox"):
    topic = sp._mqtt_str(f"anycubic/anycubicCloud/v1/printer/public/20030/X1/{kind}/report")
    body = doc if isinstance(doc, bytes) else json.dumps(doc).encode()
    return sp._mqtt_packet(0x30, topic + body)


class SessionEdgeTest(unittest.TestCase):
    PID = "auto-edge-kx"

    def setUp(self):
        self.applied = []
        self.live = {"seen": 0.0, "printers": {}, "links": {}, "keep": False}
        for patcher in (mock.patch.object(sp, "kx_credentials", return_value=dict(BUNDLE)),
                        mock.patch.object(sp._live_updates, "_live", self.live),
                        mock.patch.object(sp._live_updates, "_live_active", return_value=True),
                        mock.patch.object(sp._live_updates, "live_apply",
                                          side_effect=lambda pid, name, doc, **k: self.applied.append(doc)),
                        mock.patch.object(sp._peers, "kobra_holds", return_value=None),
                        mock.patch.object(sp._peers, "target_for_host", return_value="")):
            patcher.start()
            self.addCleanup(patcher.stop)

    def session(self, packets, connack=b"\x20\x02\x00\x00", stop=None):
        stop = stop or threading.Event()
        fake = FakeSocket(stop, packets, connack)
        with mock.patch.object(sp, "_kx_socket", return_value=fake):
            sp._kx_session(self.PID, LINK, stop)
        return fake

    def test_refused_connect(self):
        for connack in (b"\x20\x02\x00\x05", b"\x30\x02\x00\x00", b"\x20\x01\x00"):
            with self.assertRaises(ConnectionError):
                self.session([], connack)

    def test_garbage_messages_skipped_and_each_kind_applied(self):
        packets = [publish(b"{not json"), publish(b"\xff\xfe"), publish({"type": "info", "data": {}}),
                   publish(["list"]), publish({"type": "multiColorBox", "data": {"other": 1}}),
                   publish({"type": "extfilbox", "data": {"type": "PLA", "color": [1, 2, 3]}}, "extfilbox"),
                   publish({"type": "MULTICOLORBOX", "data": {"multi_color_box": [{"id": 0, "slots": []}]}})]
        self.session(packets)
        self.assertEqual(len(self.applied), 2)
        self.assertIn("vt_tray", self.applied[0]["print"])
        self.assertEqual(self.live["links"][self.PID], "live")

    def test_null_box_report_keeps_the_boxes(self):
        slots = [{"index": 0, "type": "PLA", "color": [1, 2, 3], "status": 5}]
        packets = [publish({"type": "multiColorBox", "data": {"multi_color_box": [{"id": 0, "slots": slots}]}}),
                   publish({"type": "multiColorBox", "data": {"multi_color_box": None}})]
        self.session(packets)
        self.assertEqual([len(d["print"]["ams"]["ams"]) for d in self.applied], [1, 1])

    def test_stopped_while_report_on_its_way(self):
        stop = threading.Event()
        with mock.patch.object(sp._peers, "target_for_host", side_effect=lambda base: stop.set() or ""):
            self.session([publish({"type": "extfilbox", "data": {}})], stop=stop)
        self.assertEqual(self.applied, [])

    def test_capture_sends_info_query(self):
        with mock.patch.object(sp._core, "get_settings", return_value={"kx_capture": True}):
            fake = self.session([publish({"type": "info", "data": {"sn": "S"}})])
        self.assertTrue(any(b"/info" in s for s in fake.sent))


class OnceStop(threading.Event):
    def wait(self, timeout=None):
        self.waited = timeout
        self.set()
        return True


class MoonRunTest(unittest.TestCase):
    PID = "auto-edge-run"
    LINK = {"ip": "10.0.0.9", "name": "P"}

    def setUp(self):
        self.live = {"seen": 0.0, "printers": {}, "links": {}, "keep": False}
        for patcher in (mock.patch.object(sp._live_updates, "_live", self.live),
                        mock.patch.object(sp._live_updates, "_live_active", return_value=True),
                        mock.patch.object(sp._live_updates, "_link_done"),
                        mock.patch.object(sp._live_updates, "live_apply"),
                        mock.patch.object(sp._moonraker, "moon_found"),
                        mock.patch.object(sp._peers, "kobra_holds", return_value=None),
                        mock.patch.object(sp._core, "_report"),
                        mock.patch.dict(sp._anycubic._kinds, {}, clear=True)):
            patcher.start()
            self.addCleanup(patcher.stop)

    def run_loop(self, stop=None):
        stop = stop or OnceStop()
        sp._moon_run(self.PID, self.LINK, stop)
        return stop

    def test_none_stops_reading(self):
        with mock.patch.object(sp, "printer_kind", return_value="none"):
            self.run_loop()
        self.assertEqual(self.live["links"][self.PID], "none")

    def test_unreachable_then_retry_wait(self):
        for exc, reason in ((urllib.error.URLError("x"), "not reachable"), (KeyError("print"), "'print'")):
            with mock.patch.object(sp, "printer_kind", side_effect=exc):
                stop = self.run_loop()
            self.assertEqual(self.live["links"][self.PID], "unreachable")
            self.assertEqual(stop.waited, sp._live_updates.LIVE_RETRY[0])
            self.assertEqual(sp._core._report.call_args[0][1], reason)

    def test_kobra_holds(self):
        held = {"connected": False, "boxes": []}
        with mock.patch.object(sp._peers, "kobra_holds", return_value=held):
            stop = self.run_loop()
        self.assertEqual((self.live["links"][self.PID], stop.waited), ("kobra_wait", sp.KX_KOBRA_SECS))

    def test_kobra_report(self):
        held = {"connected": True, "boxes": [{"id": 0, "slots": []}]}
        with mock.patch.object(sp._peers, "kobra_holds", return_value=held), \
             mock.patch.object(sp._peers, "target_for_host", return_value=""):
            self.run_loop()
        self.assertEqual(sp._live_updates.live_apply.call_args.kwargs["card"],
                         {"bind": "S", "via": "kobracontrol", "slot_source": ("kobracontrol", "", ()),
                          "boxes_reported": False, "manual_holder": False})
        stop = threading.Event()
        stop.set()
        with mock.patch.object(sp._peers, "target_for_host", return_value=""):
            sp._kx_from_kobra(self.PID, self.LINK, held, stop)

    def test_anycubic_session_drop(self):
        with mock.patch.object(sp, "printer_kind", return_value="anycubic"), \
             mock.patch.object(sp, "_kx_session", side_effect=ConnectionError("The printer stopped answering")):
            self.run_loop()
        self.assertEqual(sp._core._report.call_args[0][1], "not reachable")

    def test_elegoo_waiting_for_code(self):
        with mock.patch.object(sp, "printer_kind", return_value="elegoo"), \
             mock.patch.object(sp._elegoo, "run", return_value=False) as run:
            self.run_loop()
        run.assert_called_once()

    def test_moonraker_poll(self):
        doc = {"print": {"gcode_state": "IDLE"}}
        with mock.patch.object(sp, "printer_kind", return_value="moonraker"), \
             mock.patch.object(sp._moonraker, "moon_poll", return_value=(doc, True)), \
             mock.patch.object(sp._moonraker, "moon_book_ok", return_value=True), \
             mock.patch.object(sp._moonraker, "moon_mark") as mark:
            stop = self.run_loop()
        self.assertEqual(self.live["printers"][self.PID]["book_ok"], True)
        self.assertEqual(self.live["links"][self.PID], "live")
        self.assertEqual(stop.waited, sp._moonraker.MOON_IDLE)
        mark.assert_called_once()

    def test_moonraker_poll_soon_after_boot(self):
        """time.monotonic() counts from boot on Linux and Windows: within a minute of it the first
        poll must still check the booking rule."""
        doc = {"print": {"gcode_state": "IDLE"}}
        with mock.patch.object(sp, "printer_kind", return_value="moonraker"), \
             mock.patch.object(sp._moonraker, "moon_poll", return_value=(doc, True)), \
             mock.patch.object(sp._moonraker, "moon_book_ok", return_value=True) as book, \
             mock.patch.object(sp._moonraker, "moon_mark"), \
             mock.patch("time.monotonic", return_value=5.0):
            self.run_loop()
        book.assert_called_once()
        self.assertEqual(self.live["printers"][self.PID]["book_ok"], True)

    def test_moonraker_stopped_mid_poll(self):
        stop = threading.Event()

        def poll(ip):
            stop.set()
            return {"print": {}}, False
        with mock.patch.object(sp, "printer_kind", return_value="moonraker"), \
             mock.patch.object(sp._moonraker, "moon_poll", side_effect=poll):
            sp._moon_run(self.PID, self.LINK, stop)
        self.assertNotIn(self.PID, self.live["links"])

    def test_moonraker_removed_after_apply(self):
        stop = threading.Event()
        self.live["printers"][self.PID] = {}
        with mock.patch.object(sp, "printer_kind", return_value="moonraker"), \
             mock.patch.object(sp._moonraker, "moon_poll", return_value=({"print": {"gcode_state": "RUNNING"}}, False)), \
             mock.patch.object(sp._live_updates, "live_apply", side_effect=lambda *a, **k: stop.set()):
            sp._moon_run(self.PID, self.LINK, stop)
        self.assertNotIn(self.PID, self.live["printers"])


class PrinterKindTest(unittest.TestCase):
    def test_moonraker_garbled_and_anycubic_down(self):
        with mock.patch.object(sp._moonraker, "is_moonraker", return_value=False), \
             mock.patch.object(sp, "kx_info", side_effect=urllib.error.URLError("refused")), \
             mock.patch.object(sp._elegoo, "answers", return_value=False):
            self.assertEqual(sp.printer_kind("http://h"), "none")

    def test_garbled_info_after_moonraker_down(self):
        with mock.patch.object(sp._moonraker, "is_moonraker", side_effect=OSError("down")), \
             mock.patch.object(sp, "kx_info", side_effect=ValueError("garbled")), \
             mock.patch.object(sp._elegoo, "answers", return_value=False):
            self.assertEqual(sp.printer_kind("http://h"), "none")


class KxSocketTest(unittest.TestCase):
    def test_key_files_removed_even_when_the_pair_is_bad(self):
        import tempfile
        from pathlib import Path
        with tempfile.TemporaryDirectory() as tmp:
            files = (Path(tmp) / "sub" / "a.pem", Path(tmp) / "sub" / "b.pem")
            with self.assertRaises(OSError):   # ssl.SSLError: not a certificate
                sp._kx_socket("10.0.0.9", {"devicecrt": "not a cert", "devicepk": "not a key\n"}, files)
            self.assertFalse(any(p.exists() for p in files))

    def test_connects_after_loading(self):
        context = mock.Mock()
        with mock.patch("ssl.create_default_context", return_value=context), \
             mock.patch("socket.create_connection", return_value="raw") as connect:
            import tempfile
            from pathlib import Path
            with tempfile.TemporaryDirectory() as tmp:
                files = (Path(tmp) / "a.pem", Path(tmp) / "b.pem")
                sp._kx_socket("10.0.0.9", {"devicecrt": "C", "devicepk": "K"}, files)
                self.assertFalse(any(p.exists() for p in files))
        self.assertEqual(connect.call_args[0][0], ("10.0.0.9", sp.KX_MQTT_PORT))
        context.wrap_socket.assert_called_once_with("raw", server_hostname="10.0.0.9")


if __name__ == "__main__":
    unittest.main()
