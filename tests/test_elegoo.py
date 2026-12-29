"""Elegoo Centauri Carbon 2 and Centauri Carbon: discovery, replies (the CC2's recorded from firmware 02.01.01.13,
the CC's as documented; made-up serials and addresses), and whole sessions against fake printers on this computer."""

import base64
import hashlib
import json
import socket
import struct
import threading
import time
import unittest
import urllib.error
from unittest import mock

from fake_locations import location_api
from plugin_loader import load

sp, orca = load()

SERIAL = "F01TESTSERIAL00"
DISCOVERY = {"host_name": "Elegoo Centauri Carbon 2", "lan_status": 1, "machine_model": "Centauri Carbon 2",
             "protocol_version": "1.0.0", "sn": SERIAL, "token_status": 1}
STATUS = {"error_code": 0, "extruder": {"temperature": 211, "target": 210},
          "machine_status": {"exception_status": [], "progress": 49, "status": 2, "sub_status": 2075},
          "print_status": {"current_layer": 35, "filename": "Benchy _0.2_1h1m.gcode", "print_duration": 1784,
                           "remaining_time_sec": 1740, "state": "printing"}}


def tray(tray_id, colour, status=1, brand="ELEGOO", kind="PLA", name="PLA"):
    return {"brand": brand, "filament_code": "0x0000", "filament_color": colour, "filament_name": name,
            "filament_type": kind, "max_nozzle_temp": 230, "min_nozzle_temp": 190, "status": status, "tray_id": tray_id}


CANVAS = {"active_canvas_id": 0, "active_tray_id": 1, "auto_refill": True, "canvas_list": [
    {"canvas_id": 0, "connected": 1, "tray_list": [
        tray(0, "#C12E1F", name="PLA Basic"), tray(1, "#000000", status=2), tray(2, "#FFFFFF"),
        tray(3, "#F7E6DE", name="PLA Basic")]}]}


def spool(number, name, colour, vendor="Elegoo"):
    return {"id": number, "archived": False, "remaining_weight": 800, "initial_weight": 1000,
            "filament": {"id": number, "name": name, "material": "PLA", "color_hex": colour,
                         "vendor": {"name": vendor}, "weight": 1000}}


SPOOLS = [spool(1, "Black", "000000"), spool(2, "Red", "C12E1F"), spool(3, "Black Silk", "000000", "Other")]


def trays(report):
    return report["print"]["ams"]["ams"][0]["tray"]


class ReportTest(unittest.TestCase):
    def test_trays_match_spools_by_brand_material_and_colour(self):
        found = trays(sp.report(CANVAS, sp.job(STATUS), SPOOLS))
        self.assertEqual([t.get("spool_id") for t in found], [2, 1, None, None])
        self.assertEqual((found[2]["tray_type"], found[2]["tray_color"], found[2]["tray_sub_brands"]),
                         ("PLA", "FFFFFFFF", "ELEGOO PLA"))
        self.assertEqual(found[3]["tray_sub_brands"], "ELEGOO PLA Basic")

    def test_sub_type_breaks_a_tie(self):
        spools = [spool(7, "Matte", "C12E1F"), spool(8, "Basic", "C12E1F")]
        self.assertEqual(trays(sp.report(CANVAS, {}, spools))[0]["spool_id"], 8)

    def test_another_brands_spool_is_found_by_its_exact_colour(self):
        def first(*spools):
            return trays(sp.report(CANVAS, {}, list(spools)))[0].get("spool_id")

        def other(sid, colour, brand="Bambu Lab", material="PLA"):
            return {"id": sid, "remaining_weight": 500, "filament": {
                "id": sid, "name": "Red", "material": material, "color_hex": colour, "vendor": {"name": brand}}}

        self.assertEqual(first(other(1, "c12e1f")), 1)
        self.assertEqual(first(other(1, "C12E1F"), other(2, "C12E1F", "Acme", "PETG")), 1)
        # Close is not enough across brands, nor can two filaments in that colour be told apart.
        self.assertIsNone(first(other(1, "C22F20")))
        self.assertIsNone(first(other(1, "C12E1F"), other(2, "C12E1F", "Acme")))
        # A spool of the brand the tray names still comes first.
        self.assertEqual(first(other(1, "C12E1F"), other(2, "C22F20", "ELEGOO")), 2)

    def test_an_assigned_spool_wins_over_the_trays_own_reading(self):
        def assigned(sid, location, used=""):
            return {"id": sid, "remaining_weight": 500, "location": location, "last_used": used, "filament": {
                "id": sid, "name": "Teal", "material": "PETG", "color_hex": "008080", "vendor": {"name": "Acme"}}}

        spools = SPOOLS + [assigned(20, "Printer C1"), assigned(21, "printer  c4"), assigned(22, "Other C2")]
        found = trays(sp.report(CANVAS, {}, spools, names=("Printer",)))
        self.assertEqual([t.get("spool_id") for t in found], [20, 1, None, 21])
        self.assertEqual((found[0]["linked"], found[0]["tray_color"], found[0]["tray_type"]),
                         ("spooler", "008080FF", "PETG"))
        # The second CANVAS counts on from the first, and an emptied tray shows no spool.
        second = {"canvas_list": [{"canvas_id": 1, "connected": 1, "tray_list": [
            tray(0, "#C12E1F"), tray(1, "#C12E1F", status=0)]}]}
        spools = [assigned(30, "Printer C5"), assigned(31, "Printer C6")]
        self.assertEqual([t.get("spool_id") for t in trays(sp.report(second, {}, spools, names=("Printer",)))],
                         [30, None, None, None])

    def test_empty_and_missing_trays(self):
        canvas = {"canvas_list": [{"canvas_id": 0, "connected": 1, "tray_list": [
            tray(0, "#C12E1F", status=0), tray(1, "", kind="", name=""), "junk"]}]}
        self.assertEqual(trays(sp.report(canvas, {}, SPOOLS)), [{"id": str(i)} for i in range(4)])

    def test_active_tray_is_the_one_in_status_2(self):
        self.assertEqual(sp.report(CANVAS, {}, [])["print"]["ams"]["tray_now"], "1")
        second = {"canvas_list": [{"canvas_id": 1, "connected": 1, "tray_list": [tray(2, "#000000", status=2)]},
                                  {"canvas_id": 0, "connected": 1, "tray_list": []}]}
        ams = sp.report(second, {}, [])["print"]["ams"]
        self.assertEqual((ams["tray_now"], [u["id"] for u in ams["ams"]]), ("6", ["0", "1"]))

    def test_without_a_connected_canvas_the_spool_holder_is_one_slot(self):
        holder = {"ams": [{"id": "0", "source": "holder", "box": -1, "size": 1, "tray": [{"id": "0"}]}], "tray_now": "0"}
        for canvas in ({}, {"canvas_list": None}, {"canvas_list": []}, {"canvas_list": [{"canvas_id": 0, "connected": 0}]},
                       {"canvas_list": [{"canvas_id": 9, "connected": 1}, {"canvas_id": "0", "connected": 1}, 3]}):
            with self.subTest(canvas=canvas):
                self.assertEqual(sp.report(canvas, {}, SPOOLS)["print"]["ams"], holder)

    def test_a_canvas_not_known_yet_shows_no_slot(self):
        self.assertEqual(sp.report(None, sp.job(STATUS), SPOOLS)["print"]["ams"], {"ams": [], "tray_now": "255"})

    def test_the_spool_holder_shows_the_spool_assigned_to_c1(self):
        def at(sid, location, used=""):
            return dict(spool(sid, "Teal", "008080", "Acme"), location=location, last_used=used)

        spools = SPOOLS + [at(20, "Other C1"), at(21, "printer  c1", "2026-01-01"), at(22, "Printer C1"), at(23, "Printer C2")]
        found = trays(sp.report({}, {}, spools, names=("Printer",)))
        self.assertEqual(len(found), 1)
        self.assertEqual((found[0]["spool_id"], found[0]["linked"], found[0]["tray_type"], found[0]["tray_color"]),
                         (21, "spooler", "PLA", "008080FF"))
        # Nothing at C1: the slot is empty, never matched by colour against the stock.
        self.assertEqual(trays(sp.report({}, {}, SPOOLS + [at(23, "Printer C2")], names=("Printer",))), [{"id": "0"}])

    def test_job(self):
        self.assertEqual(sp.job(STATUS), {
            "gcode_state": "RUNNING", "gcode_file": "Benchy _0.2_1h1m.gcode", "subtask_name": "Benchy _0.2_1h1m",
            "mc_percent": 49, "mc_remaining_time": 29, "layer_num": 35})

    def test_job_states(self):
        for machine, sub, state, want in (
                (2, 2501, "printing", "PAUSE"), (2, 2505, "", "PAUSE"), (2, 2077, "", "FINISH"),
                (2, 2504, "", "FAILED"), (2, 1405, "", "RUNNING"), (14, 0, "printing", "FAILED"),
                (3, 1133, "printing", "RUNNING"), (1, 0, "complete", "FINISH"), (1, 0, "cancelled", "FAILED"),
                (1, 0, "standby", "IDLE"), (10, 0, "", "IDLE")):
            with self.subTest(machine=machine, sub=sub, state=state):
                status = {"machine_status": {"status": machine, "sub_status": sub}, "print_status": {"state": state}}
                self.assertEqual(sp.job(status)["gcode_state"], want)

    def test_job_ignores_unknown_and_odd_values(self):
        self.assertEqual(sp.job({}), {})
        odd = sp.job({"machine_status": {"status": 2, "progress": "half"},
                      "print_status": {"remaining_time_sec": float("nan"), "current_layer": True}})
        self.assertEqual((odd["mc_percent"], "mc_remaining_time" in odd, "layer_num" in odd), (0, False, False))

    def test_merge_changes_only_what_a_push_names(self):
        merged = sp.merge(STATUS, {"machine_status": {"progress": 50}, "print_status": {"current_layer": 36}})
        self.assertEqual((merged["machine_status"]["progress"], merged["machine_status"]["status"]), (50, 2))
        self.assertEqual(merged["print_status"]["filename"], STATUS["print_status"]["filename"])
        self.assertEqual(STATUS["machine_status"]["progress"], 49)


class FakeDiscovery:
    """Answers the UDP probe on this computer; `lost` probes go unanswered first."""

    def __init__(self, result, lost=0):
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.sock.bind(("127.0.0.1", 0))
        self.sock.settimeout(2)
        self.port = self.sock.getsockname()[1]
        self.thread = threading.Thread(target=self.serve, args=(result, lost), daemon=True)
        self.thread.start()

    def serve(self, result, lost):
        try:
            while True:
                data, peer = self.sock.recvfrom(256)
                if json.loads(data)["method"] != 7000:
                    return
                if lost:
                    lost -= 1
                    continue
                self.sock.sendto(json.dumps({"id": 0, "result": result}).encode(), peer)
                return
        except OSError:
            pass


class DiscoverTest(unittest.TestCase):
    def probe(self, result, lost=0):
        fake = FakeDiscovery(result, lost)
        self.addCleanup(fake.sock.close)
        with mock.patch.object(sp, "CC2_DISCOVERY_PORT", fake.port), mock.patch.object(sp, "PROBE_SECS", 0.3):
            return sp.discover("127.0.0.1")

    def test_answer(self):
        self.assertEqual(self.probe(DISCOVERY)["sn"], SERIAL)

    def test_lost_first_probe(self):
        self.assertEqual(self.probe(DISCOVERY, lost=1)["sn"], SERIAL)

    def test_a_serial_that_could_widen_a_topic_is_refused(self):
        for serial in ("+", "a/b/#", "", None):
            with self.subTest(serial=serial):
                self.assertIsNone(self.probe(dict(DISCOVERY, sn=serial)))

    def test_silence(self):
        self.assertIsNone(self.probe(DISCOVERY, lost=2))


class KindTest(unittest.TestCase):
    def kind(self, moonraker, answer):
        def kx(base):
            raise urllib.error.URLError("refused")

        with mock.patch.object(sp, "is_moonraker", moonraker), mock.patch.object(sp, "kx_info", kx), \
                mock.patch.object(sp, "answers", lambda host: answer):
            return sp.printer_kind("http://192.0.2.10")

    def test_centauri_answers_http_but_not_as_moonraker(self):
        self.assertEqual(self.kind(lambda base: False, True), "elegoo")
        self.assertEqual(self.kind(lambda base: False, False), "none")

    def test_only_the_probe_answers(self):
        def closed(base):
            raise urllib.error.URLError("refused")

        self.assertEqual(self.kind(closed, True), "elegoo")
        with self.assertRaises(urllib.error.URLError):
            self.kind(closed, False)


def text(value):
    raw = value.encode()
    return struct.pack("!H", len(raw)) + raw


class FakePrinter:
    """The CC2's MQTT broker on this computer, for one client. others: whether another app's replies reach it."""

    def __init__(self, code="Abc123", register="ok", others=False):
        self.code, self.register, self.others = code, register, others
        self.requests, self.client, self.disconnected = [], "", threading.Event()
        self.registrations, self.topics = 0, []
        self.server = socket.create_server(("127.0.0.1", 0))
        self.port = self.server.getsockname()[1]
        threading.Thread(target=self.serve, daemon=True).start()

    def publish(self, sock, topic, doc):
        sock.sendall(sp._mqtt_publish(topic, json.dumps(doc)))

    def serve(self):
        try:
            sock = self.server.accept()[0]
            with sock:
                sock.settimeout(5)
                connect = sp._mqtt_read(sock)[1]
                if not connect.endswith(text("elegoo") + text(self.code)):
                    sock.sendall(b"\x20\x02\x00\x05")  # not authorised
                    return
                sock.sendall(b"\x20\x02\x00\x00")
                while True:
                    packet = sp._mqtt_read(sock)
                    if not packet:
                        continue
                    if packet[0] >> 4 == 14:
                        self.disconnected.set()
                        return
                    if packet[0] >> 4 == 8:
                        self.subscribe(sock, packet[1])
                    if packet[0] >> 4 == 3:
                        self.answer(sock, *sp._mqtt_message(packet))
        except (ConnectionResetError, ConnectionAbortedError):
            # Windows resets a socket closed with replies still unread, which can drop the DISCONNECT before it is
            # read here: the client closed the connection all the same.
            self.disconnected.set()
        except (OSError, ConnectionError):
            pass

    def subscribe(self, sock, body):
        self.topics.append(body[4:-1].decode())
        sock.sendall(b"\x90\x03" + body[:2] + b"\x00")
        if self.others and self.topics[-1].endswith("api_status"):  # subscribed to everything
            for method, result in ((1002, STATUS), (2005, {"error_code": 0, "canvas_info": CANVAS})):
                self.publish(sock, f"elegoo/{SERIAL}/other/api_response", {"id": 1, "method": method, "result": result})

    def answer(self, sock, topic, payload):
        doc = json.loads(payload)
        if topic == f"elegoo/{SERIAL}/api_register":
            self.registrations += 1
            self.client = doc["client_id"]
            self.publish(sock, f"elegoo/{SERIAL}/{self.client}/register_response",
                         {"client_id": self.client, "error": self.register})
            return
        self.requests.append((time.monotonic(), doc))
        reply = f"elegoo/{SERIAL}/{self.client}/api_response"
        if doc.get("type") == "PING":
            self.publish(sock, reply, {"type": "PONG"})
            return
        result = STATUS if doc["method"] == 1002 else {"error_code": 0, "canvas_info": CANVAS}
        self.publish(sock, reply, {"id": doc["id"], "method": doc["method"], "result": result})


class SessionTest(unittest.TestCase):
    PID = "auto-192-0-2-10"
    LINK = {"ip": "http://127.0.0.1", "name": "Centauri", "kind": "moonraker", "code": "Abc123"}

    def setUp(self):
        sp._live["seen"] = time.monotonic()
        sp._live["printers"].pop(self.PID, None)
        sp._live["links"].pop(self.PID, None)
        self.addCleanup(sp._live["printers"].pop, self.PID, None)
        self.addCleanup(sp._live["links"].pop, self.PID, None)
        self.addCleanup(sp._live.update, seen=0.0)
        for name, value in (("discover", lambda host: DISCOVERY), ("UPDATE_GAP", 0.05), ("BUSY_WAIT", 0),
                            ("CC2_LISTEN", 0)):
            patch = mock.patch.object(sp, name, value)
            patch.start()
            self.addCleanup(patch.stop)

    def serve(self, **kwargs):
        fake = FakePrinter(**kwargs)
        self.addCleanup(fake.server.close)
        patch = mock.patch.object(sp, "CC2_MQTT_PORT", fake.port)
        patch.start()
        self.addCleanup(patch.stop)
        return fake

    def test_reads_trays_and_print_then_disconnects(self):
        fake, stop, events = self.serve(), threading.Event(), []
        with mock.patch.dict(sp._spool_cache, {"spools": SPOOLS}), \
                mock.patch.object(sp, "usage_event", lambda *a: events.append(a)):
            done = []
            thread = threading.Thread(target=lambda: done.append(sp.run(self.PID, self.LINK, stop)), daemon=True)
            # Each message the fake sends wakes the client, so its next request goes out without the 5 s read wait.
            thread.start()
            deadline = time.monotonic() + 20
            while time.monotonic() < deadline and sp._live["links"].get(self.PID) != "live":
                time.sleep(0.02)
            snapshot = sp.live_snapshot()
            stop.set()
            thread.join(10)
        self.assertEqual(done, [True])
        self.assertTrue(fake.disconnected.wait(2))
        printer = next(p for p in snapshot["printers"] if p["id"] == self.PID)
        self.assertEqual((printer["unit_label"], printer["spool_set"], printer["bind"]), ("CANVAS", False, "C"))
        self.assertEqual([t["spool"] for t in printer["units"][0]["trays"]], [2, 1, None, None])
        job = printer["job"]
        self.assertEqual((job["state"], job["pct"], job["left"], job["layer"], job["tray"]),
                         ("RUNNING", 49, 29, 35, {"unit": 0, "slot": 1}))
        self.assertEqual(events, [])  # shown, never tracked for booking
        methods = [doc.get("method") for _, doc in fake.requests if "method" in doc]
        self.assertEqual(methods[:2], [1002, 2005])
        self.assertTrue(set(methods) <= {1002, 2005}, "only read methods are ever sent")

    def watch(self, until, secs=20):
        """Run the link until until() holds, then stop it; what run returned."""
        stop, done = threading.Event(), []
        with mock.patch.dict(sp._spool_cache, {"spools": SPOOLS}):
            thread = threading.Thread(target=lambda: done.append(sp.run(self.PID, self.LINK, stop)), daemon=True)
            thread.start()
            deadline = time.monotonic() + secs
            while time.monotonic() < deadline and thread.is_alive() and not until():
                time.sleep(0.02)
            self.assertTrue(until())
            stop.set()
            thread.join(10)
        return done

    def shown(self):
        return next((p for p in sp.live_snapshot()["printers"] if p["id"] == self.PID), None)

    def test_another_apps_replies_are_shared_without_registering(self):
        fake = self.serve(others=True)
        with mock.patch.object(sp, "CC2_LISTEN", 60):
            self.assertEqual(self.watch(self.shown), [True])
        self.assertEqual((fake.registrations, fake.requests), (0, []))
        self.assertIn(f"elegoo/{SERIAL}/+/api_response", fake.topics)

    def test_a_full_printer_still_shows_what_other_apps_get(self):
        fake, since = self.serve(register="too many clients", others=True), []

        def refused_and_shown():
            if fake.registrations and self.shown() and not since:
                since.append(time.monotonic())
            return bool(since) and time.monotonic() - since[0] > 0.5  # long enough to read the refusal

        self.assertEqual(self.watch(refused_and_shown), [True])
        self.assertEqual((fake.registrations, fake.requests), (1, []))
        self.assertEqual(sp._live["links"][self.PID], "live")

    def test_an_already_registered_answer_is_accepted(self):
        fake = self.serve(register="already registered")
        self.assertEqual(self.watch(self.shown), [True])
        self.assertEqual(fake.registrations, 1)

    def test_wrong_code_asks_again(self):
        self.serve(code="Other1")
        self.assertFalse(sp.run(self.PID, self.LINK, threading.Event()))
        self.assertEqual(sp._live["links"][self.PID], "elegoo_auth")

    def test_no_code_asks_for_one_without_connecting(self):
        link = {k: v for k, v in self.LINK.items() if k != "code"}
        self.assertFalse(sp.run(self.PID, link, threading.Event()))
        self.assertEqual(sp._live["links"][self.PID], "elegoo_code")

    def test_a_printer_without_a_code_gets_the_default(self):
        self.serve(code="123456", register="too many clients")
        link = {k: v for k, v in self.LINK.items() if k != "code"}
        with mock.patch.object(sp, "discover", lambda host: dict(DISCOVERY, token_status=0)):
            self.assertTrue(sp.run(self.PID, link, threading.Event()))
        self.assertEqual(sp._live["links"][self.PID], "elegoo_busy")

    def test_any_other_refusal_drops_the_link(self):
        self.serve(register="fail")
        with self.assertRaisesRegex(ConnectionError, "refused to register"):
            sp.run(self.PID, self.LINK, threading.Event())

    def test_silent_printer(self):
        with mock.patch.object(sp, "discover", lambda host: None), mock.patch.object(sp, "discover_cc", lambda host: None):
            with self.assertRaisesRegex(ConnectionError, "discovery"):
                sp.run(self.PID, self.LINK, threading.Event())


BOARD = "0123456789abcdef"
CC_STATUS = {"CurrentStatus": [1], "TempOfNozzle": 210.4, "PrintInfo": {
    "Status": 13, "CurrentLayer": 34, "TotalLayer": 438, "CurrentTicks": 364.98, "TotalTicks": 4504,
    "Filename": "tower_PLA_1h15m.gcode", "Progress": 9}}
CC_IDLE = {"CurrentStatus": [0], "PrintInfo": {"Status": 0}}


class CcReportTest(unittest.TestCase):
    def test_job(self):
        self.assertEqual(sp.cc_job(CC_STATUS), {
            "gcode_state": "RUNNING", "gcode_file": "tower_PLA_1h15m.gcode", "subtask_name": "tower_PLA_1h15m",
            "mc_percent": 9, "mc_remaining_time": 69, "layer_num": 34, "total_layer_num": 438})

    def test_job_states(self):
        for current, code, want in (([1], 16, "RUNNING"), ([1], 6, "PAUSE"), ([0], 9, "FINISH"), ([0], 8, "FAILED"),
                                    ([1], 14, "FAILED"), ([0], 0, "IDLE"), ([0], 20, "IDLE")):
            with self.subTest(current=current, code=code):
                status = {"CurrentStatus": current, "PrintInfo": {"Status": code}}
                self.assertEqual(sp.cc_job(status)["gcode_state"], want)

    def test_misspelled_status_list_and_no_print_info(self):
        self.assertEqual(sp.cc_job({"CurrenStatus": [1], "PrintInfo": {"Status": 15}})["gcode_state"], "RUNNING")
        self.assertEqual(sp.cc_job({"CurrentStatus": [0]}), {})

    def test_frames(self):
        self.assertEqual(sp._cc_message(b'{"a": 1}'), {"a": 1})
        self.assertEqual(sp._cc_message(b'8{"a": 1}'), {"a": 1})
        for payload in (b"pong", b'x{"a": 1}', b"{broken", b"[1]"):
            with self.subTest(payload=payload):
                self.assertEqual(sp._cc_message(payload), {})

    def test_discovery(self):
        answer = {"Id": "x", "Data": {"Name": "Centauri Carbon", "MainboardID": BOARD}}
        with mock.patch.object(sp, "_probe", lambda host, port, message: answer):
            self.assertEqual(sp.discover_cc("192.0.2.10"), BOARD)
            self.assertIsNone(sp.discover("192.0.2.10"))
        with mock.patch.object(sp, "_probe", lambda host, port, message: {"Data": {"MainboardID": "a/b"}}):
            self.assertIsNone(sp.discover_cc("192.0.2.10"))


class FakeCentauri:
    """The CC's WebSocket on this computer. canvas None: the CANVAS command is never answered."""

    def __init__(self, canvas=None, full=False, status=CC_STATUS):
        self.canvas, self.full, self.status = canvas, full, status
        self.commands, self.closed = [], threading.Event()
        self.server = socket.create_server(("127.0.0.1", 0))
        self.port = self.server.getsockname()[1]
        threading.Thread(target=self.serve, daemon=True).start()

    def send(self, sock, doc):
        data = json.dumps(doc).encode()
        head = bytes([0x81, len(data)]) if len(data) < 126 else b"\x81\x7e" + struct.pack("!H", len(data))
        sock.sendall(head + data)

    def serve(self):
        try:
            while True:
                sock = self.server.accept()[0]
                with sock:
                    self.session(sock)
        except (OSError, ConnectionError):
            pass

    def session(self, sock):
        sock.settimeout(5)
        head = b""
        while not head.endswith(b"\r\n\r\n"):
            head += sock.recv(1)
        if self.full:
            sock.sendall(b"HTTP/1.1 500 Internal Server Error\r\n\r\ntoo many client")
            return
        key = next(line.split(b": ")[1] for line in head.split(b"\r\n") if line.startswith(b"Sec-WebSocket-Key"))
        accept = base64.b64encode(hashlib.sha1(key + sp.WS_GUID).digest())
        sock.sendall(b"HTTP/1.1 101 Switching Protocols\r\nSec-WebSocket-Accept: " + accept + b"\r\n\r\n")
        while True:
            frame = sp._ws_read(sock, "The client")
            if frame is None:
                continue
            if frame[1] == 8:
                self.closed.set()
                return
            body = json.loads(frame[2])["Data"]
            self.commands.append(body["Cmd"])
            if body["Cmd"] == 0:
                self.send(sock, {"Topic": f"sdcp/status/{BOARD}", "Status": self.status})
            elif body["Cmd"] == 324 and self.canvas is not None:
                self.send(sock, {"Topic": f"sdcp/response/{BOARD}", "Data": {
                    "Cmd": 324, "RequestID": body["RequestID"], "Data": dict(self.canvas, Ack=0)}})


class CcSessionTest(unittest.TestCase):
    PID = "auto-192-0-2-11"
    LINK = {"ip": "http://127.0.0.1", "name": "Carbon", "kind": "moonraker"}

    def setUp(self):
        sp._live["seen"] = time.monotonic()
        sp._cc_canvas.pop(self.PID, None)
        self.addCleanup(sp._live.update, seen=0.0)
        self.addCleanup(sp._live["printers"].pop, self.PID, None)
        self.addCleanup(sp._live["links"].pop, self.PID, None)
        for name, value in (("discover", lambda host: None), ("discover_cc", lambda host: BOARD), ("UPDATE_GAP", 0.05),
                            ("BUSY_WAIT", 0), ("CC_EVERY", {0: 0.05, 324: 0.05})):
            patch = mock.patch.object(sp, name, value)
            patch.start()
            self.addCleanup(patch.stop)

    def serve(self, **kwargs):
        fake = FakeCentauri(**kwargs)
        self.addCleanup(fake.server.close)
        patch = mock.patch.object(sp, "CC_PORT", fake.port)
        patch.start()
        self.addCleanup(patch.stop)
        return fake

    def read(self, fake, until):
        """Run one session until until() holds; the live printer as the page gets it."""
        sp._live["printers"].pop(self.PID, None)
        stop, done = threading.Event(), []
        with mock.patch.dict(sp._spool_cache, {"spools": SPOOLS}):
            thread = threading.Thread(target=lambda: done.append(sp.run(self.PID, self.LINK, stop)), daemon=True)
            thread.start()
            deadline = time.monotonic() + 15
            while time.monotonic() < deadline and not until():
                time.sleep(0.02)
            found = next((p for p in sp.live_snapshot()["printers"] if p["id"] == self.PID), None)
            stop.set()
            thread.join(10)
        self.assertEqual(done, [True])
        self.assertTrue(fake.closed.wait(5))   # the fake's own socket timeout: a busy Windows runner reads the close late
        return found

    def trays_shown(self):
        return bool((sp._live["printers"].get(self.PID) or {}).get("units"))

    def job_state(self):
        found = next((p for p in sp.live_snapshot()["printers"] if p["id"] == self.PID), None)
        return ((found or {}).get("job") or {}).get("state")

    def test_canvas_and_print(self):
        fake = self.serve(canvas=CANVAS, status=CC_IDLE)

        def until():
            if 324 in fake.commands:  # a print starts once the CANVAS was read
                fake.status = CC_STATUS
            return self.trays_shown() and self.job_state() == "RUNNING"
        printer = self.read(fake, until)
        self.assertEqual([t["spool"] for t in printer["units"][0]["trays"]], [2, 1, None, None])
        self.assertEqual((printer["job"]["state"], printer["job"]["pct"], printer["job"]["layers"]), ("RUNNING", 9, 438))
        self.assertTrue(set(fake.commands) <= {0, 324}, "only read commands are ever sent")

    def holder(self, printer):
        return [(u.get("source"), len(u["trays"])) for u in printer["units"]], printer["single"], printer["bind"]

    def test_no_canvas_command_while_a_print_runs(self):
        fake = self.serve(canvas=CANVAS)
        printer = self.read(fake, lambda: fake.commands.count(0) >= 5 and sp._live["links"].get(self.PID) == "live")
        # Not asked yet: the spool holder stands in until the printer is idle and can be asked (#240).
        self.assertEqual((self.holder(printer), printer["job"]["state"]), (([("holder", 1)], True, "C"), "RUNNING"))
        self.assertNotIn(324, fake.commands)

    def test_unanswered_canvas_command_is_sent_once(self):
        fake = self.serve(status=CC_IDLE)
        printer = self.read(fake, lambda: fake.commands.count(0) >= 5 and sp._live["links"].get(self.PID) == "live")
        self.assertEqual((self.holder(printer), printer["job"]["state"]), (([("holder", 1)], True, "C"), "IDLE"))
        fake.closed.clear()
        self.read(fake, lambda: fake.commands.count(0) >= 10)  # a reconnect asks for it no more
        self.assertEqual(fake.commands.count(324), 1)

    def test_a_canvas_answered_once_idle_replaces_the_spool_holder(self):
        fake = self.serve(canvas=CANVAS)   # printing: the CANVAS command waits
        seen = []

        def until():
            printer = next((p for p in sp.live_snapshot()["printers"] if p["id"] == self.PID), None)
            if printer and printer["units"]:
                seen.append(self.holder(printer))
                if printer["single"]:
                    fake.status = CC_IDLE   # the print ends: now the CANVAS is asked for
            return bool(seen) and len(seen[-1][0]) == 1 and seen[-1][0][0][1] == 4
        printer = self.read(fake, until)
        self.assertEqual(self.holder(printer), ([(None, 4)], False, "C"))
        self.assertEqual([t["spool"] for t in printer["units"][0]["trays"]], [2, 1, None, None])
        # Only the holder, then the CANVAS: never back and forth.
        kinds = [s[1] for s in seen]
        self.assertEqual(kinds, sorted(kinds, reverse=True))
        self.assertEqual(fake.commands.count(324), 1)

    def test_a_printer_that_answered_before_shows_no_holder_while_it_answers_again(self):
        sp._cc_canvas[self.PID] = True
        fake = self.serve(status=CC_IDLE)   # this time no answer comes
        printer = self.read(fake, lambda: fake.commands.count(0) >= 5 and sp._live["links"].get(self.PID) == "live")
        self.assertEqual((printer["units"], printer["single"], printer["job"]["state"]), ([], False, "IDLE"))

    def test_a_sixth_client_waits(self):
        self.serve(full=True)
        self.assertTrue(sp.run(self.PID, self.LINK, threading.Event()))
        self.assertEqual(sp._live["links"][self.PID], "elegoo_busy")


class AssignTest(unittest.TestCase):
    PID = "auto-assign"
    LINK = {"name": "Printer", "ip": "http://192.0.2.10"}

    def setUp(self):
        self.spools = [dict(s) for s in SPOOLS]
        self.calls = []
        for patch in (mock.patch.dict(sp._spool_cache, {"spools": self.spools}), mock.patch.dict(sp._ui_snap, clear=True),
                      mock.patch.object(sp, "spoolman_call", side_effect=location_api(self.spools, self.calls))):
            patch.start()
            self.addCleanup(patch.stop)
        before = list(sp._auto_printers)
        sp._auto_printers[:] = [{"id": self.PID, "units": [], "kind": "moonraker", "auto": True, **self.LINK}]
        self.addCleanup(lambda: sp._auto_printers.__setitem__(slice(None), before))
        sp._shown[self.PID] = (self.LINK, CANVAS, {})
        self.addCleanup(sp._shown.pop, self.PID, None)
        self.addCleanup(sp._live["links"].pop, self.PID, None)
        self.addCleanup(sp._live["printers"].pop, self.PID, None)
        sp.redraw(self.PID)

    def slots(self):
        printer = next(p for p in sp.live_snapshot()["printers"] if p["id"] == self.PID)
        return [(t["spool"], t["linked"]) for t in printer["units"][0]["trays"]]

    def test_assigning_and_unassigning_shows_at_once(self):
        self.assertEqual(self.slots()[2], (None, ""))
        self.assertTrue(sp.slot_bind(3, self.PID, 2, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/3", {"location": "Printer C3"})])
        self.assertEqual(self.slots()[2], (3, "spooler"))
        self.calls.clear()
        self.assertTrue(sp.slot_bind(1, self.PID, 2, True)["ok"])  # replaces the spool that was there
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Printer C3"}),
                                      ("PATCH", "spool/3", {"location": None})])
        self.assertEqual(self.slots()[2], (1, "spooler"))
        self.assertTrue(sp.slot_bind(1, self.PID, 2, False)["ok"])
        self.assertEqual(self.slots()[2], (None, ""))

    def test_the_spool_holder_takes_a_spool_as_c1(self):
        sp._shown[self.PID] = (self.LINK, {"canvas_list": []}, {})
        sp.redraw(self.PID)
        printer = next(p for p in sp.live_snapshot()["printers"] if p["id"] == self.PID)
        self.assertEqual((printer["single"], printer["units"][0]["source"], printer["units"][0]["trays"][0]["empty"]),
                         (True, "holder", True))
        self.assertTrue(sp.slot_bind(3, self.PID, 0, True)["ok"])   # an empty slot: no filament reading needed
        self.assertEqual(self.calls, [("PATCH", "spool/3", {"location": "Printer C1"})])
        tray = next(p for p in sp.live_snapshot()["printers"] if p["id"] == self.PID)["units"][0]["trays"][0]
        self.assertEqual((tray["spool"], tray["linked"], tray["empty"], tray["colour"]), (3, "spooler", False, "000000"))
        self.calls.clear()
        self.assertTrue(sp.slot_bind(2, self.PID, 0, True)["ok"])   # Change spool
        self.assertEqual(self.calls, [("PATCH", "spool/2", {"location": "Printer C1"}),
                                      ("PATCH", "spool/3", {"location": None})])
        self.assertEqual(self.slots(), [(2, "spooler")])
        sp.redraw_all()   # a refresh draws the same
        self.assertEqual(self.slots(), [(2, "spooler")])
        self.assertIn("2", sp.loaded_spool_ids())
        # A CANVAS connected later: C1 is its first tray.
        sp._shown[self.PID] = (self.LINK, CANVAS, {})
        sp.redraw(self.PID)
        self.assertEqual(self.slots()[0], (2, "spooler"))
        self.assertFalse(next(p for p in sp.live_snapshot()["printers"] if p["id"] == self.PID)["single"])
        sp._shown[self.PID] = (self.LINK, {}, {})
        sp.redraw(self.PID)
        self.assertTrue(sp.slot_bind(2, self.PID, 0, False)["ok"])   # Unassign
        self.assertEqual(self.slots(), [(None, "")])

    def test_a_dropped_printer_is_not_redrawn(self):
        sp._shown.pop(self.PID)
        sp._live["links"][self.PID] = "unreachable"
        sp.redraw(self.PID)
        self.assertEqual(sp._live["links"][self.PID], "unreachable")


class LinkTest(unittest.TestCase):
    """A saved code reaches the link and restarts it."""

    PRINTER = {"id": "auto-192-0-2-10", "name": "Centauri", "ip": "http://192.0.2.10", "kind": "moonraker", "units": []}

    def test_code_is_part_of_the_link(self):
        started = []

        def run(pid, link, stop):
            started.append(link.get("code"))
            sp._live["links"][pid] = "elegoo_code"

        self.addCleanup(sp.stop_workers)
        codes = {}
        with mock.patch.object(sp, "printers_cfg", lambda: [self.PRINTER]), mock.patch.object(sp, "_moon_run", run), \
                mock.patch.object(sp, "read_codes", lambda strict=False: codes):
            for _ in range(2):  # waiting for a code: not started again
                sp._local_sync()
                sp._local[self.PRINTER["id"]]["thread"].join(2)
            codes[sp._code_key(self.PRINTER["id"])] = "Abc123"
            sp._local_sync()
            sp._local[self.PRINTER["id"]]["thread"].join(2)
        self.assertEqual(started, [None, "Abc123"])

    def test_a_printer_save_before_the_presets_are_read_keeps_its_code(self):
        key, gone = sp._code_key(self.PRINTER["id"]), sp._code_key("p9")
        codes = {key: "Abc123", gone: "12345678", "bambu:auto-x": "other source"}

        def write(kept):
            codes.clear()
            codes.update(kept)

        with mock.patch.object(sp, "read_codes", lambda strict=False: dict(codes)), mock.patch.object(sp, "write_codes", write), \
                mock.patch.object(sp, "_auto_printers", []), mock.patch.dict(sp._moonraker._presets_read, {"done": False}):
            sp.prune_codes()
            self.assertEqual(set(codes), {key, "bambu:auto-x"})
            sp._moonraker._presets_read["done"] = True
            # Once the presets are read, a printer no longer on them takes its code with it.
            sp._auto_printers.append(dict(self.PRINTER, id="auto-192-0-2-11"))
            sp.prune_codes()
        self.assertEqual(set(codes), {"bambu:auto-x"})


if __name__ == "__main__":
    unittest.main()
