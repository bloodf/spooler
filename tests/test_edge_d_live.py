"""Lane d: live_updates edges: the MQTT and WebSocket readers against fake sockets, the link threads'
failure paths, clock jumps, printer codes on disk and odd printer reports."""

import json
import socket
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()


class Sock:
    """recv() hands out the queued chunks one per call; an empty queue times out (or reads b"" once closed)."""

    def __init__(self, *chunks: bytes, closed: bool = False, on_empty=None):
        self.chunks = [c for c in chunks]
        self.closed, self.on_empty = closed, on_empty
        self.sent: list[bytes] = []

    def recv(self, size):
        if not self.chunks:
            if self.on_empty:
                self.on_empty()
            if self.closed:
                return b""
            raise socket.timeout()
        chunk = self.chunks.pop(0)
        if len(chunk) > size:
            self.chunks.insert(0, chunk[size:])
            chunk = chunk[:size]
        return chunk

    def sendall(self, data):
        self.sent.append(bytes(data))

    def settimeout(self, value):
        pass


def pub(topic: str, payload: bytes) -> bytes:
    return sp._mqtt_packet(0x30, sp._mqtt_str(topic) + payload)


CONNACK = b"\x20\x02\x00\x00"


class MqttReader(unittest.TestCase):
    def test_exact_waits_out_timeouts(self):
        sock = Sock()
        calls = []

        def recv(size):
            calls.append(size)
            if len(calls) == 1:
                raise socket.timeout()
            return b"ab"[:size]
        sock.recv = recv
        self.assertEqual(sp._mqtt_exact(sock, 2), b"ab")

    def test_exact_peer_closes(self):
        with self.assertRaisesRegex(ConnectionError, "closed"):
            sp._mqtt_exact(Sock(b"a", closed=True), 2)

    def test_exact_past_deadline(self):
        with self.assertRaises(TimeoutError):
            sp._mqtt_exact(Sock(b"a"), 2, deadline=0.0)

    def test_exact_stopped(self):
        with self.assertRaisesRegex(ConnectionError, "stopped"):
            sp._mqtt_exact(Sock(b"a"), 1, alive=lambda: False)

    def test_read_timeout_and_close(self):
        self.assertIsNone(sp._mqtt_read(Sock()))
        with self.assertRaises(ConnectionError):
            sp._mqtt_read(Sock(closed=True))

    def test_read_length_over_four_bytes(self):
        with self.assertRaisesRegex(ConnectionError, "malformed"):
            sp._mqtt_read(Sock(b"\x30\xff\xff\xff\xff"))

    def test_read_too_large(self):
        with self.assertRaisesRegex(ConnectionError, "more than"):
            sp._mqtt_read(Sock(b"\x30" + sp._mqtt_len(sp.MQTT_MAX + 1)))

    def test_message_malformed(self):
        self.assertIsNone(sp._mqtt_message((0x30, b"\x00")))
        self.assertIsNone(sp._mqtt_message((0x30, b"\x00\x09ab")))
        # QoS 1 carries a packet id after the topic
        self.assertEqual(sp._mqtt_message((0x32, sp._mqtt_str("t") + b"\x00\x01{}")), ("t", b"{}"))


class MqttSession(unittest.TestCase):
    def run_session(self, sock, keep_n=3, on_report=None, push=(), tick=None):
        left = [keep_n]

        def keep():   # also asked between the chunks of one packet
            left[0] -= 1
            return left[0] >= 0 or bool(sock.chunks)
        sp._mqtt_run(sock, "bblp", "code", ["device/+/report"], list(push), on_report or (lambda d, doc: None),
                     keep, tick=tick)

    def test_connack_refusals(self):
        for body, error in ((b"\x20\x02\x00\x05", sp.AuthError), (b"\x20\x02\x00\x04", sp.AuthError),
                            (b"\x20\x02\x00\x03", ConnectionError), (b"\x90\x02\x00\x00", ConnectionError)):
            with self.subTest(body=body), self.assertRaises(error):
                self.run_session(Sock(body))
        with self.assertRaisesRegex(ConnectionError, "accept"):
            self.run_session(Sock())   # no answer at all

    def test_reports_replies_bad_json_and_ping(self):
        reports = []

        def on_report(dev, doc):
            reports.append((dev, doc))
            return [("device/S/request", "{}")]
        sock = Sock(CONNACK, pub("device/S/report", b'{"print": {}}'), pub("device/S/report", b"not json"),
                    pub("x", b"{}"))
        with mock.patch.object(sp, "LIVE_PING", -1.0):
            self.run_session(sock, keep_n=3, on_report=on_report, push=[("device/S/request", "{}")],
                             tick=lambda: [("t", "p")])
        self.assertEqual(reports, [("S", {"print": {}}), ("", {})])
        self.assertIn(b"\xc0\x00", sock.sent)
        self.assertTrue(any(s[0] == 0x30 and b"device/S/request" in s for s in sock.sent))

    def test_suback_refused(self):
        sock = Sock(CONNACK, b"\x90\x03\x00\x01\x80")
        with self.assertRaises(sp.TopicError):
            self.run_session(sock)

    def test_silence_is_dead(self):
        with mock.patch.object(sp, "LIVE_DEAD", -1.0), self.assertRaisesRegex(ConnectionError, "stopped answering"):
            self.run_session(Sock(CONNACK))

    def test_wall_clock_jump_is_a_wake_from_sleep(self):
        clock = iter([1000.0, 5000.0, 5001.0, 5002.0])
        with mock.patch.object(sp.time, "time", lambda: next(clock)), \
                self.assertRaisesRegex(ConnectionError, "woke"):
            self.run_session(Sock(CONNACK))

    def test_wall_clock_set_back_is_not_a_wake(self):
        # DST or an NTP step backwards: the wall clock falls behind the monotonic one; not a sleep.
        clock = iter([5000.0, 1000.0, 1000.0, 1000.0])
        with mock.patch.object(sp.time, "time", lambda: next(clock)):
            self.run_session(Sock(CONNACK), keep_n=1)


class WsReader(unittest.TestCase):
    def test_read_closed(self):
        with self.assertRaisesRegex(ConnectionError, "closed"):
            sp._ws_read(Sock(closed=True))

    def test_masked_server_frame(self):
        mask = b"\x01\x02\x03\x04"
        body = bytes(b ^ mask[i % 4] for i, b in enumerate(b"hello"))
        self.assertEqual(sp._ws_read(Sock(b"\x81\x85" + mask + body)), (True, 1, b"hello"))

    def test_handshake_answer_too_long(self):
        sock = Sock(b"H" * 17000)
        with self.assertRaisesRegex(ConnectionError, "too long"):
            sp._ws_handshake(sock, "ws://pi:7912/api/v1/spool")

    def test_notify_without_page(self):
        with mock.patch.dict(sp._ws, {"post": None}):
            sp._ws_notify()   # nothing to tell, nothing raised

    def listen(self, *chunks):
        stop = threading.Event()
        sock = Sock(*chunks, on_empty=stop.set)
        sp._ws_listen(sock, stop)
        return sock

    def test_pong_and_binary_frames_ignored(self):
        sock = self.listen(b"\x8a\x00", b"\x82\x02ab")
        self.assertEqual(sock.sent, [])

    def test_fragments_over_the_limit(self):
        with mock.patch.object(sp, "WS_MAX", 4), self.assertRaisesRegex(ConnectionError, "too large"):
            self.listen(b"\x01\x03abc", b"\x00\x03def")


class WsThreads(unittest.TestCase):
    def test_session_plain_and_secure(self):
        raw = mock.MagicMock()
        raw.__enter__.return_value = raw
        wrapped = mock.MagicMock()
        wrapped.__enter__.return_value = wrapped
        context = mock.Mock(wrap_socket=mock.Mock(return_value=wrapped))
        stop = threading.Event()
        with mock.patch.object(sp.socket, "create_connection", return_value=raw) as connect, \
                mock.patch.object(sp.ssl, "create_default_context", return_value=context), \
                mock.patch.object(sp, "_ws_handshake") as shake, mock.patch.object(sp, "_ws_listen") as listen:
            sp._ws_session("ws://pi/api/v1/spool", stop)
            sp._ws_session("wss://pi.example/api/v1/spool", stop)
        self.assertEqual([c.args[0] for c in connect.call_args_list], [("pi", 80), ("pi.example", 443)])
        self.assertEqual(shake.call_args_list[0].args[0], raw)
        self.assertEqual(listen.call_args_list[1].args[0], wrapped)

    def test_run_reports_failures_and_backs_off(self):
        stop = threading.Event()
        waits = []

        def session(url, ev):
            if len(waits) >= 5:
                stop.set()
            raise OSError()
        with mock.patch.object(sp, "_ws_session", session), mock.patch.object(stop, "wait", waits.append), \
                mock.patch.object(sp, "_report") as report:
            sp._ws_run("ws://pi/api/v1/spool", stop)
        self.assertEqual(waits[:5], [5.0, 15.0, 60.0, 300.0, 300.0])   # SPL-103: a long ceiling for a refused upgrade
        self.assertEqual(report.call_args.args, (sp.WS_KEY, "OSError"))


class Reports(unittest.TestCase):
    def setUp(self):
        self.addCleanup(lambda: [sp._live["printers"].pop(k, None) for k in ("e1", "e2")])

    def test_non_dict_report_ignored(self):
        sp.live_apply("e1", "P", {"print": "x"})
        sp.live_apply("e1", "P", ["x"])
        self.assertNotIn("e1", sp._live["printers"])

    def test_bad_units_trays_and_extruder(self):
        doc = {"print": {"ams": {"ams": [{"id": "x"}, "junk", {"id": 0, "tray": ["junk", {"id": "?"}, {"id": 1, "tray_type": "PLA"}]}]},
                         "device": {"extruder": {"state": 0x10, "info": [{"id": 1, "snow": 0x0001}, "junk", {"id": 0}]}}}}
        sp.live_apply("e1", "P", doc)
        state = sp._live["printers"]["e1"]
        self.assertEqual(list(state["units"]), [0])
        self.assertEqual(list(state["units"][0]), [1])
        self.assertEqual((state["prog"]["ex_now"], state["prog"]["snow"]), (1, {1: 1}))
        self.assertEqual(state["prog"]["key"], 1)

    def test_finish_without_a_live_state_has_no_end(self):
        sp.live_apply("e2", "P", {"print": {"gcode_state": "FINISH"}}, track=False)
        self.assertNotIn("end", sp._live["printers"]["e2"]["prog"])

    def test_tray_kinds_in_the_job(self):
        for now, want in ((130, {"unit": 130, "slot": 0}), (254, {"unit": "ext", "slot": 0}), (255, None)):
            with self.subTest(now=now):
                job = sp._live_prog({"prog": {"gcode_state": "RUNNING", "tray_now": now}})
                self.assertEqual(job["tray"], want)

    def test_finish_before_start_after_a_clock_step_has_no_duration(self):
        job = sp._live_prog({"prog": {"gcode_state": "FINISH", "gcode_start_time": "2000", "end": 1000.0}})
        self.assertIsNone(job["took"])
        job = sp._live_prog({"prog": {"gcode_state": "FINISH", "gcode_start_time": "1000", "end": 1000.0}})
        self.assertIsNone(job["took"])


class Codes(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        patcher = mock.patch.object(sp, "CODES_FILE", Path(self.dir.name) / "printer_codes.json")
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_corrupt_file_kept_aside(self):
        sp.CODES_FILE.write_text("{not json", encoding="utf-8")
        self.assertEqual(sp.read_codes(), {})
        self.assertTrue(sp.CODES_FILE.with_name("printer_codes.json.bad").exists())

    def test_not_a_dict_and_unreadable(self):
        sp.CODES_FILE.write_text("[1, 2]", encoding="utf-8")
        self.assertEqual(sp.read_codes(), {})
        sp.CODES_FILE.unlink()
        sp.CODES_FILE.mkdir()   # a folder where the file should be: an OSError, not a crash
        self.assertEqual(sp.read_codes(), {})

    def test_write_failure_logged(self):
        with mock.patch.object(sp, "_write_json", side_effect=PermissionError("denied")):
            sp.write_codes({"a": "b"})   # never raises

    def test_save_code_unknown_printer_and_clear(self):
        cfg = [{"id": "p1", "type": "bambu", "ip": "10.0.0.2", "name": "X"}]
        with mock.patch.object(sp, "printers_cfg", return_value=cfg), mock.patch.object(sp, "source", return_value="spoolman"):
            sp.save_printer_code("nope", "12345678")
            self.assertFalse(sp.CODES_FILE.exists())
            sp.save_printer_code("p1", " 1234 5678 ")
            self.assertEqual(sp.read_codes(), {"spoolman:p1": "12345678"})
            sp.save_printer_code("p1", "")
            self.assertEqual(sp.read_codes(), {})

    def test_prune_keeps_unchanged_file(self):
        sp.CODES_FILE.write_text(json.dumps({"spoolman:p1": "c"}), encoding="utf-8")
        with mock.patch.object(sp, "printers_cfg", return_value=[{"id": "p1", "ip": "x"}]), \
                mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(sp, "write_codes") as write:
            sp.prune_codes()
        write.assert_not_called()


class LinkThreads(unittest.TestCase):
    LINK = {"ip": "192.0.2.9", "serial": "", "code": "1", "name": "X1"}

    def tearDown(self):
        sp._live["links"].pop("bx", None)
        sp._live["printers"].pop("bx", None)

    def test_cert_serial(self):
        cn = b"\x06\x03\x55\x04\x03"
        cert = b"junk" + cn + b"\x0c\x0f01P00A123456789" + cn + b"\x0c\x03bad" + cn + b"\x0c"
        self.assertEqual(sp._cert_serial(mock.Mock(getpeercert=lambda binary_form: cert)), "01P00A123456789")
        self.assertEqual(sp._cert_serial(mock.Mock(getpeercert=lambda binary_form: None)), "")

    def session(self, cert_error=None, serial="SER123456"):
        stop = threading.Event()
        replies = []

        def fake_run(sock, user, code, topics, push, on_report, alive):
            replies.append((topics, push))
            replies.append(on_report("DEV1", {"print": {"ams": {"ams": []}}}))
            replies.append(on_report("DEV1", {"print": {}}))
            alive()
        wrapped = mock.MagicMock()
        wrapped.__enter__.return_value = wrapped
        wrapped.getpeercert.side_effect = cert_error or (lambda binary_form: b"\x06\x03\x55\x04\x03\x0c\x09" + serial.encode())
        context = mock.Mock(wrap_socket=mock.Mock(return_value=wrapped))
        with sp._live_lock:
            sp._live["printers"]["bx"] = {"name": "X1", "units": {}, "ext": {}, "time": 0.0}
        with mock.patch.object(sp.socket, "create_connection", return_value=mock.MagicMock()), \
                mock.patch.object(sp.ssl, "create_default_context", return_value=context), \
                mock.patch.object(sp, "_mqtt_run", fake_run):
            sp._local_session("bx", dict(self.LINK), stop)
        return replies

    def test_a_report_applied_while_the_printer_is_removed_leaves_no_state(self):
        """SPL-102: the stop that lands between the check and live_apply drops the state it wrote back."""
        stop = threading.Event()
        real = sp._live_updates.live_apply

        def apply_then_removed(*a, **k):
            real(*a, **k)
            stop.set()   # _local_sync_locked stopped and popped the printer meanwhile

        def fake_run(sock, user, code, topics, push, on_report, alive):
            on_report("DEV1", {"print": {"ams": {"ams": []}}})
        wrapped = mock.MagicMock()
        wrapped.__enter__.return_value = wrapped
        wrapped.getpeercert.side_effect = lambda binary_form: b"\x06\x03\x55\x04\x03\x0c\x09SER123456"
        context = mock.Mock(wrap_socket=mock.Mock(return_value=wrapped))
        with mock.patch.object(sp.socket, "create_connection", return_value=mock.MagicMock()), \
                mock.patch.object(sp.ssl, "create_default_context", return_value=context), \
                mock.patch.object(sp, "_mqtt_run", fake_run), \
                mock.patch.object(sp._live_updates, "live_apply", apply_then_removed):
            sp._local_session("bx", dict(self.LINK), stop)
        self.assertNotIn("bx", sp._live["printers"])

    def test_serial_from_the_certificate(self):
        replies = self.session()
        self.assertEqual(replies[0], (["device/SER123456/report"], [("device/SER123456/request", sp.PUSHALL)]))
        self.assertEqual(replies[1:], [None, None])
        self.assertEqual(sp._live["links"]["bx"], "live")

    def test_no_serial_listens_for_any_and_asks_each_once(self):
        replies = self.session(cert_error=ValueError("bad cert"))
        self.assertEqual(replies[0], (["device/+/report"], []))
        self.assertEqual(replies[1], [("device/DEV1/request", sp.PUSHALL)])
        self.assertIsNone(replies[2])

    def run_link(self, error):
        stop = threading.Event()

        def session(pid, link, ev):
            if not isinstance(error, (sp.AuthError, sp.TopicError)):
                stop.set()
            raise error
        with mock.patch.object(sp, "_local_session", session), mock.patch.object(sp, "_live_active", return_value=True), \
                mock.patch.object(stop, "wait"), mock.patch.dict(sp._local, {"bx": {"stop": threading.Event()}}):
            sp._local_run("bx", dict(self.LINK), stop)
        return sp._live["links"].get("bx")

    def test_link_end_states(self):
        self.assertEqual(self.run_link(sp.AuthError()), "auth")
        self.assertEqual(self.run_link(sp.TopicError()), "serial")
        # a newer thread took over: the old one's status is not dropped over it
        self.assertEqual(self.run_link(OSError("unreachable")), "unreachable")

    def test_link_done_drops_own_status(self):
        stop = threading.Event()
        sp._live["links"]["bx"] = "live"
        with mock.patch.dict(sp._local, {"bx": {"stop": stop}}):
            sp._link_done("bx", stop)
        self.assertNotIn("bx", sp._live["links"])


class LocalSync(unittest.TestCase):
    def test_bambu_link_started_and_renamed_when_not_shown(self):
        cfg = [{"id": "b1", "type": "bambu", "ip": "10.0.0.9", "serial": "S", "name": "New"}]
        started = []
        thread_cls = mock.Mock(side_effect=lambda target, args, daemon: mock.Mock(start=lambda: started.append(args)))
        old = {"ip": "10.0.0.9", "serial": "S", "code": "c", "name": "Old"}
        entry = {"link": old, "stop": threading.Event(), "thread": mock.Mock(is_alive=lambda: True)}
        with mock.patch.dict(sp._local, {"b1": entry}, clear=True), \
                mock.patch.object(sp, "printers_cfg", return_value=cfg), mock.patch.object(sp, "source", return_value="spoolman"), \
                mock.patch.object(sp, "read_codes", return_value={"spoolman:b1": "c"}), \
                mock.patch.object(sp.threading, "Thread", thread_cls), mock.patch.object(sp, "usage_mode", return_value="off"):
            self.assertTrue(sp._local_sync())
            self.assertEqual(old["name"], "New")
            self.assertIs(sp._local["b1"], entry)
            del sp._local["b1"]
            sp._local_sync()
        self.assertEqual(started[0][1], {"ip": "10.0.0.9", "serial": "S", "code": "c", "name": "New"})
        self.assertFalse(sp._live["keep"])


class WsUrl(unittest.TestCase):
    def test_userinfo_and_prefix(self):
        self.assertEqual(sp.ws_url("https://u:p@spool.example/sub/"), "wss://u:p@spool.example/sub/api/v1/spool")
        self.assertEqual(sp.ws_url("ftp://x"), "")
        self.assertEqual(sp.ws_url(None), "")


if __name__ == "__main__":
    unittest.main()
