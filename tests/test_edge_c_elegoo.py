"""Edge cases for the Centauri Carbon links: odd probe answers, garbled frames, dropped or silent sessions."""
import json
import socket
import threading
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()
el = sp._elegoo
lu = sp._live_updates

LINK = {"ip": "http://10.0.0.20", "name": "Centauri", "code": "Abc123"}
BOARD = "0123456789abcdef"


class FakeSock:
    def __init__(self):
        self.sent = []

    def settimeout(self, value):
        pass

    def sendall(self, data):
        self.sent.append(bytes(data))

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False


class LiveTest(unittest.TestCase):
    PID = "auto-edge-el"

    def setUp(self):
        self.live = {"seen": 0.0, "printers": {}, "links": {}, "keep": False}
        self.applied = []
        for patcher in (mock.patch.object(lu, "_live", self.live),
                        mock.patch.object(lu, "_live_active", return_value=True),
                        mock.patch.object(lu, "live_apply", side_effect=lambda pid, name, doc, **k: self.applied.append(doc)),
                        mock.patch.object(sp._peers, "target_for_host", return_value=""),
                        mock.patch.object(sp._peers, "location_names", return_value=()),
                        mock.patch.object(sp._core, "_report"),
                        mock.patch("socket.create_connection", return_value=FakeSock())):
            patcher.start()
            self.addCleanup(patcher.stop)
        el._cc_canvas.pop(self.PID, None)
        self.addCleanup(el._cc_canvas.pop, self.PID, None)
        self.addCleanup(el._shown.pop, self.PID, None)


class ProbeTest(unittest.TestCase):
    def probe(self, answers):
        class Sock(FakeSock):
            def connect(self, addr):
                pass

            def send(self, data):
                pass

            def recv(self, n):
                answer = answers.pop(0)
                if isinstance(answer, BaseException):
                    raise answer
                return answer
        with mock.patch("socket.socket", lambda *a: Sock()):
            return el._probe("10.0.0.20", 3000, b"M99999")

    def test_answers(self):
        self.assertEqual(self.probe([TimeoutError(), b'{"a": 1}']), {"a": 1})
        self.assertEqual(self.probe([TimeoutError(), TimeoutError()]), {})
        self.assertEqual(self.probe([b"[1]"]), {})
        self.assertEqual(self.probe([b"\xff\xfe"]), {})
        self.assertEqual(self.probe([ConnectionRefusedError()]), {})
        self.assertEqual(self.probe([b"not json"]), {})

    def test_discovery_shapes(self):
        for answer, want in (({"result": {"sn": "AB/#12"}}, None), ({"result": "x"}, None), ({"result": {"sn": 12345678}}, {"sn": 12345678})):
            with mock.patch.object(el, "_probe", return_value=answer):
                self.assertEqual(el.discover("h"), want)
        for answer, want in (({"Data": {"MainboardID": "ab cd"}}, None), ({"Data": None}, None), ({"Data": {"MainboardID": "a" * 64}}, "a" * 64)):
            with mock.patch.object(el, "_probe", return_value=answer):
                self.assertEqual(el.discover_cc("h"), want)


class JobShapeTest(unittest.TestCase):
    def test_cc2_odd_values(self):
        self.assertEqual(el.job({"machine_status": {"status": "2"}}), {})
        out = el.job({"machine_status": {"status": 2, "sub_status": "x", "progress": 1e12},
                       "print_status": {"filename": "日本.gcode", "remaining_time_sec": float("nan"), "current_layer": 3.7}})
        self.assertEqual((out["gcode_state"], out["mc_percent"], out["subtask_name"], out["layer_num"]), ("RUNNING", 0, "日本", 3))
        self.assertNotIn("mc_remaining_time", out)
        self.assertEqual(el.job({"machine_status": {"status": 14}})["gcode_state"], "FAILED")

    def test_cc_odd_values(self):
        self.assertEqual(el.cc_job({"PrintInfo": {"Status": None}}), {})
        out = el.cc_job({"CurrenStatus": [1], "PrintInfo": {"Status": 99, "CurrentTicks": 500, "TotalTicks": 100, "TotalLayer": 0}})
        self.assertEqual((out["gcode_state"], out["mc_remaining_time"]), ("RUNNING", 0))
        self.assertNotIn("total_layer_num", out)

    def test_report_odd_canvas(self):
        out = el.report({"canvas_list": [None, {"canvas_id": True}, {"canvas_id": 9}, {"canvas_id": 0, "connected": 0},
                                         {"canvas_id": 1, "tray_list": "x"}]}, {}, [])
        self.assertEqual([u["id"] for u in out["print"]["ams"]["ams"]], ["1"])
        self.assertEqual(out["print"]["ams"]["tray_now"], "255")
        self.assertEqual(el.report({"canvas_list": None}, {"gcode_state": "IDLE"}, [])["print"]["gcode_state"], "IDLE")

    def test_report_tray_id_as_text(self):
        """Firmware that sends tray_id as text ("0") or a float showed every tray empty."""
        trays = [{"tray_id": "0", "status": 1, "filament_type": "PLA", "filament_color": "#FF0000"},
                 {"tray_id": 1.0, "status": 2, "filament_type": "PETG", "filament_color": "#00FF00"},
                 {"tray_id": "x", "status": 1, "filament_type": "ABS"}, {"tray_id": True, "status": 1, "filament_type": "TPU"}]
        out = el.report({"canvas_list": [{"canvas_id": 0, "tray_list": trays}]}, {}, [])
        got = out["print"]["ams"]["ams"][0]["tray"]
        self.assertEqual([t.get("tray_type") for t in got], ["PLA", "PETG", None, None])
        self.assertEqual(out["print"]["ams"]["tray_now"], "1")

    def test_cc_message(self):
        self.assertEqual(el._cc_message(b'12{"a": 1}'), {"a": 1})
        self.assertEqual(el._cc_message(b"pong"), {})
        self.assertEqual(el._cc_message(b'xx{"a": 1}'), {})
        self.assertEqual(el._cc_message(b'{"a": '), {})
        self.assertEqual(el._cc_message(b"[1]"), {})


class ApplyTest(LiveTest):
    def test_removed_printer_not_marked(self):
        el._apply(self.PID, LINK, {}, {})
        self.assertNotIn(self.PID, self.live["printers"])
        self.assertEqual(self.live["links"][self.PID], "live")
        stop = threading.Event()
        stop.set()
        self.applied.clear()
        el._apply(self.PID, LINK, {}, {}, stop)
        self.assertEqual(self.applied, [])

    def test_redraw(self):
        el._shown.pop(self.PID, None)
        el.redraw(self.PID)
        self.assertEqual(self.applied, [])
        el._shown[self.PID] = (LINK, {}, {})
        el.redraw(self.PID)
        self.assertEqual(len(self.applied), 1)


def frame(doc, opcode=1, final=True):
    return (final, opcode, doc if isinstance(doc, bytes) else json.dumps(doc).encode())


class CcSessionTest(LiveTest):
    def session(self, frames, stop=None, **patches):
        stop = stop or threading.Event()
        queue = list(frames)

        def read(sock, who):
            if not queue:
                stop.set()
                return None
            item = queue.pop(0)
            if isinstance(item, BaseException):
                raise item
            return item
        with mock.patch.object(lu, "_ws_handshake"), mock.patch.object(lu, "_ws_read", side_effect=read), \
             mock.patch.object(el, "UPDATE_GAP", 0), \
             mock.patch.multiple(el, **patches) if patches else mock.patch.object(el, "PROBE_SECS", el.PROBE_SECS):
            el._cc_session(self.PID, LINK, BOARD, stop)
        return socket.create_connection.return_value

    def test_sixth_client_is_busy_other_refusal_raises(self):
        with mock.patch.object(lu, "_ws_handshake", side_effect=ConnectionError("The printer answered HTTP 500")), \
             self.assertRaises(el.BusyError):
            el._cc_session(self.PID, LINK, BOARD, threading.Event())
        with mock.patch.object(lu, "_ws_handshake", side_effect=ConnectionError("The printer answered HTTP 404")), \
             self.assertRaisesRegex(ConnectionError, "404"):
            el._cc_session(self.PID, LINK, BOARD, threading.Event())

    def test_silence(self):
        with self.assertRaisesRegex(ConnectionError, "stopped answering"):
            self.session([], CC_SILENT=-1)

    def test_ping_close_and_other_opcodes(self):
        sock = self.session([(True, 9, b"hi"), (True, 2, b"\x00binary"), (True, 10, b"")])
        self.assertIn(0x8A, [data[0] for data in sock.sent])   # a PONG (masked, so compared by opcode)
        with self.assertRaisesRegex(ConnectionError, "closed"):
            self.session([(True, 8, b"")])

    def test_too_large(self):
        with mock.patch.object(lu, "WS_MAX", 10), self.assertRaisesRegex(ConnectionError, "too large"):
            self.session([frame(b"x" * 6, final=False), frame(b"y" * 6, opcode=0)])

    def test_fragmented_status_and_garbage(self):
        status = json.dumps({"Status": {"PrintInfo": {"Status": 13, "Filename": "a.gcode"}, "CurrentStatus": [1]}}).encode()
        self.session([frame(status[:10], final=False), frame(status[10:], opcode=0), frame(b"pong"),
                      frame({"Data": "x"}), frame({"Status": {"PrintInfo": {"Status": 13}}})])
        self.assertTrue(self.applied)
        self.assertEqual(self.applied[-1]["print"]["gcode_state"], "RUNNING")

    def test_canvas_only_on_an_idle_printer_and_bad_replies_ignored(self):
        sent_ids = []

        def command(board, cmd, request, now_ms):
            sent_ids.append((cmd, request))
            return json.dumps({"Cmd": cmd})
        idle = frame({"Status": {"PrintInfo": {"Status": 0}, "CurrentStatus": [0]}})
        queue = [idle]

        def read(sock, who):
            if len(queue) == 1 and len(sent_ids) < 3:
                return queue.pop(0)
            if not queue and sent_ids and sent_ids[-1][0] == el.CC_GET_CANVAS and len(read.replies) == 0:
                request = sent_ids[-1][1]
                read.replies = [frame({"Data": {"RequestID": "other", "Data": {}}}),
                                frame({"Data": {"RequestID": request, "Data": {"Ack": 1}}}),
                                frame({"Data": {"RequestID": request, "Data": {"canvas_info": {"canvas_list": "x"}}}})]
            if read.replies:
                return read.replies.pop(0)
            stop.set()
            return None
        read.replies = []
        stop = threading.Event()
        with mock.patch.object(lu, "_ws_handshake"), mock.patch.object(lu, "_ws_read", side_effect=read), \
             mock.patch.object(el, "cc_command", side_effect=command), mock.patch.object(el, "UPDATE_GAP", 0):
            el._cc_session(self.PID, LINK, BOARD, stop)
        self.assertIn(el.CC_GET_CANVAS, [cmd for cmd, _ in sent_ids])
        self.assertIs(el._cc_canvas[self.PID], False)   # asked once, never answered usefully: not asked again


class CanvasAskedAgainOnRefresh(unittest.TestCase):
    def test_refresh_forgets_an_unanswered_canvas_command_only(self):
        """SPL-060 (owner): a lost CANVAS reply is asked again after Refresh (the session waits for an idle printer)."""
        with mock.patch.dict(el._cc_canvas, {"lost": False, "fine": True}, clear=True):
            sp.recheck_links()
            self.assertEqual(el._cc_canvas, {"fine": True})


class Cc2SessionTest(LiveTest):
    """_session's callbacks, driven by hand through a stand-in for the MQTT loop."""

    def session(self, script, **patches):
        def mqtt_run(sock, user, code, topics, publish, on_report, alive, client_id, tick):
            script(on_report, tick, client_id)
        defaults = {"UPDATE_GAP": 0, "CC2_LISTEN": 0}
        defaults.update(patches)
        with mock.patch.object(lu, "_mqtt_run", side_effect=mqtt_run), mock.patch.multiple(el, **defaults):
            el._session(self.PID, LINK, "SERIAL01", "Abc123", threading.Event())

    def test_status_push_merges(self):
        def script(on_report, tick, client):
            on_report("s", {"method": el.CC2_GET_CANVAS, "result": {"error_code": 0, "canvas_info": {}}})
            on_report("s", {"method": el.CC2_GET_STATUS, "result": {"machine_status": {"status": 2, "progress": 10}}})
            on_report("s", {"method": el.CC2_STATUS_PUSH, "result": {"machine_status": {"progress": 40}}})
            on_report("s", {"method": el.CC2_STATUS_PUSH, "result": {"error_code": 5}})
            on_report("s", {"method": 9999, "result": {}})
            on_report("s", ["not", "a", "dict"])
            on_report("s", {"method": {}, "result": {}})   # SPL-056: another app's odd message never drops the link
            on_report("s", {"method": [1], "result": {}})
            tick()
        self.session(script)
        self.assertEqual(self.applied[-1]["print"]["mc_percent"], 40)

    def test_silent_printer_drops(self):
        with self.assertRaisesRegex(ConnectionError, "stopped answering"):
            self.session(lambda on_report, tick, client: tick(), CC2_SILENT=-1)

    def test_registration_that_never_answers(self):
        def script(on_report, tick, client):
            out = tick()
            self.assertIn("api_register", out[0][0])
            tick()
        with self.assertRaisesRegex(ConnectionError, "stopped answering"):
            self.session(script, CC2_REGISTER_SECS=-1, CC2_RETRY=0)

    def test_unanswered_registration_retried_while_others_get_canvas(self):
        registrations = []

        def script(on_report, tick, client):
            on_report("s", {"method": el.CC2_GET_CANVAS, "result": {"error_code": 0, "canvas_info": {}}})
            for _ in range(3):
                registrations.extend(t for t, _ in tick() if t.endswith("api_register"))
        self.session(script, CC2_REGISTER_SECS=-1, CC2_RETRY=0)
        self.assertGreaterEqual(len(registrations), 2)

    def test_refusals(self):
        def busy(on_report, tick, client):
            on_report("s", {"client_id": client, "error": "too many clients"})
        with self.assertRaises(el.BusyError):
            self.session(busy)

        def odd(on_report, tick, client):
            on_report("s", {"client_id": client, "error": None})
        with self.assertRaisesRegex(ConnectionError, "no reason given"):
            self.session(odd)


class RunTest(LiveTest):
    def test_cc_busy_waits_and_answers_true(self):
        stop = mock.Mock()
        with mock.patch.object(el, "discover", return_value=None), mock.patch.object(el, "discover_cc", return_value=BOARD), \
             mock.patch.object(el, "_cc_session", side_effect=el.BusyError("full")):
            self.assertTrue(el.run(self.PID, LINK, stop))
        stop.wait.assert_called_once_with(el.BUSY_WAIT)
        self.assertEqual(self.live["links"][self.PID], "elegoo_busy")

    def test_drop_clears_shown(self):
        el._shown[self.PID] = (LINK, {}, {})
        with mock.patch.object(el, "discover", return_value={"sn": "SERIAL01"}), \
             mock.patch.object(el, "_session", side_effect=ConnectionResetError()), self.assertRaises(ConnectionResetError):
            el.run(self.PID, LINK, threading.Event())
        self.assertNotIn(self.PID, el._shown)


if __name__ == "__main__":
    unittest.main()
