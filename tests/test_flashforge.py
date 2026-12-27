"""Flashforge printers on the LAN (GitHub #236): /detail read, states, slots, credentials and booking.

The fixtures are /detail answers from a Creator 5 Pro (firmware 2.0.0) posted on the issue: preparing, completed,
printing on slot 3, a four-colour print on toolheads 4, 3, 1 and 2, and that print cancelled."""
import io
import json
import threading
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()

DUMPS = json.loads((Path(__file__).parent / "fixtures" / "flashforge_detail.json").read_text(encoding="utf-8"))
SERIAL, CODE = "SNFFTEST1234", "c0de5ecret"
LINK = {"kind": "flashforge", "ip": "10.0.0.5", "serial": SERIAL, "code": CODE, "name": "Creator"}
SPOOLS = [
    {"id": 5, "remaining_weight": 800, "filament": {"id": 1, "name": "PLA Red", "material": "PLA", "color_hex": "FF0000",
                                                    "vendor": {"name": "Acme"}}},
]


def detail(label):
    return json.loads(json.dumps(DUMPS[label]["detail"]))


class Resp(io.BytesIO):
    status = 200


def answering(payload, calls=None):
    """A stand-in for core.lan_urlopen that answers payload (bytes, or an exception to raise)."""
    def fake(req, timeout=None, redirects=3):
        if calls is not None:
            calls.append((req, timeout, redirects))
        if isinstance(payload, BaseException):
            raise payload
        return Resp(payload)
    return fake


class StatesFromDumpsTest(unittest.TestCase):
    def test_preparing_is_prepare(self):
        job = sp.ff_job(detail("prepare"))
        # "printing" at layer 0 with no progress: heating before the first layer
        self.assertEqual((job["gcode_state"], job["mc_percent"]), ("PREPARE", 0))
        self.assertEqual((job["layer_num"], job["total_layer_num"]), (0, 10))
        self.assertEqual(job["mc_remaining_time"], 42)   # estimatedTime 2508 s
        self.assertEqual(job["subtask_name"], "flowrate_0_R3D PLA Pro Red @C5PRO 0.4_41m48s__(21,04g)_0,37")
        self.assertTrue(job["gcode_file"].endswith(".gcode.3mf"))

    def test_completed_is_finish_at_100_although_progress_drops_to_0(self):
        d = detail("completed")
        self.assertEqual(d["printProgress"], 0.0)
        job = sp.ff_job(d)
        self.assertEqual((job["gcode_state"], job["mc_percent"]), ("FINISH", 100))
        self.assertNotIn("mc_remaining_time", job)

    def test_printing_on_slot_3(self):
        job = sp.ff_job(detail("printing_slot3"))
        self.assertEqual((job["gcode_state"], job["mc_percent"], job["layer_num"], job["total_layer_num"]), ("RUNNING", 5, 2, 101))
        trays, now = sp.ff_slots(detail("printing_slot3"))
        self.assertEqual((len(trays), now), (4, 2))

    def test_four_toolheads_in_turn(self):
        nows = [sp.ff_slots(detail(f"toolhead{n}"))[1] for n in (4, 3, 1, 2)]
        self.assertEqual(nows, [3, 2, 0, 1])
        states = [sp.ff_job(detail(f"toolhead{n}"))["gcode_state"] for n in (4, 3, 1, 2)]
        self.assertEqual(states, ["RUNNING"] * 4)
        report = sp.ff_doc(detail("toolhead1"))[0]["print"]
        self.assertEqual(report["ams"]["tray_now"], "0")

    def test_cancel_is_failed_and_keeps_its_progress(self):
        job = sp.ff_job(detail("cancel"))
        self.assertEqual((job["gcode_state"], job["mc_percent"]), ("FAILED", 40))   # printProgress 0.40356
        report, *_ = sp.ff_doc(detail("cancel"))
        self.assertEqual(report["print"]["ams"]["tray_now"], "255")   # currentSlot 0: none

    def test_other_states(self):
        for raw, want in (("paused", "PAUSE"), ("pausing", "PAUSE"), ("cancelled", "FAILED"), ("error", "FAILED"),
                          ("ready", "IDLE"), ("idle", "IDLE"), ("heating", "PREPARE"), ("preparing", "PREPARE"),
                          ("READY", "IDLE")):
            self.assertEqual(sp.ff_job({"status": raw, "printProgress": 0.5, "printLayer": 3})["gcode_state"], want, raw)
        # An unknown word says nothing about the print: no state, so nothing ends for it.
        self.assertNotIn("gcode_state", sp.ff_job({"status": "calibrating"}))
        self.assertNotIn("gcode_state", sp.ff_job({}))
        # junk numbers never raise
        self.assertEqual(sp.ff_job({"status": "printing", "printProgress": "nan", "printLayer": -4, "estimatedTime": "x"})["mc_percent"], 0)
        self.assertEqual(sp.ff_job({"status": "printing", "printProgress": 7, "printLayer": 2})["mc_percent"], 100)

    def test_job_name(self):
        self.assertEqual(sp.job_name("a/b\\Part.gcode.3mf"), "Part")
        self.assertEqual(sp.job_name("Part.v2.gx"), "Part.v2")
        self.assertEqual(sp.job_name("noext"), "noext")


class SlotsTest(unittest.TestCase):
    def test_creator_5_pro_shows_four_toolheads_with_colours(self):
        report, heads, count, label = sp.ff_doc(detail("printing_slot3"))
        self.assertEqual((heads, count, label), (True, 4, ""))
        trays = report["print"]["ams"]["ams"][0]["tray"]
        self.assertEqual([t["id"] for t in trays], ["0", "1", "2", "3"])
        self.assertEqual((trays[0]["tray_type"], trays[0]["tray_color"]), ("PETG", "4CAAF8FF"))
        self.assertEqual(report["print"]["vt_tray"], {"id": "254"})   # no external spool: cleared

    def test_one_nozzle_with_a_material_station_is_a_unit_of_slots(self):
        d = {"status": "ready", "nozzleCnt": 1, "matlStationInfo": {
            "slotCnt": 4, "currentSlot": 2, "slotInfos": [
                {"slotId": 1, "hasFilament": True, "materialName": "PLA", "materialColor": "#FF0000"},
                {"slotId": 2, "hasFilament": False, "materialName": "", "materialColor": ""},
                {"slotId": 4, "hasFilament": True, "materialName": "PETG\x07", "materialColor": "#00ff00"}]}}
        report, heads, count, label = sp.ff_doc(d)
        self.assertEqual((heads, count, label), (False, 4, "IFS"))
        trays = report["print"]["ams"]["ams"][0]["tray"]
        self.assertEqual(trays[1], {"id": "1"})   # empty slot
        self.assertEqual(trays[2], {"id": "2"})   # not listed
        self.assertEqual(trays[3]["tray_type"], "PETG")   # control characters dropped
        self.assertEqual(report["print"]["ams"]["tray_now"], "1")

    def test_single_nozzle_falls_back_to_its_filament_type(self):
        trays, now = sp.ff_slots({"status": "printing", "rightFilamentType": "PETG;PLA", "leftFilamentType": "ABS"})
        self.assertEqual((trays, now), ([{"id": "0", "tray_type": "PETG", "tray_sub_brands": "PETG"}], 0))
        trays, now = sp.ff_slots({"leftFilamentType": "ABS"})
        self.assertEqual(trays[0]["tray_type"], "ABS")
        self.assertEqual(sp.ff_slots({})[0], [{"id": "0"}])
        report, heads, count, label = sp.ff_doc({"status": "idle", "rightFilamentType": "PLA"})
        self.assertEqual((heads, count, label), (True, 1, ""))

    def test_slot_ids_are_bounded(self):
        infos = [{"slotId": i, "materialName": "PLA", "materialColor": "#FFFFFF"} for i in (0, 1, 17, 999)]
        trays, now = sp.ff_slots({"matlStationInfo": {"slotCnt": 40, "currentSlot": 99, "slotInfos": infos}})
        self.assertEqual((len(trays), now), (sp.FF_SLOTS, -1))
        trays, _ = sp.ff_slots({"matlStationInfo": {"slotCnt": "x", "slotInfos": "nope"}, "rightFilamentType": "PLA"})
        self.assertEqual(len(trays), 1)


class DetailRequestTest(unittest.TestCase):
    def test_posts_credentials_to_port_8898_without_redirects(self):
        calls = []
        with mock.patch.object(sp, "lan_urlopen", answering(json.dumps(DUMPS["toolhead3"]).encode(), calls)):
            out = sp.ff_detail(LINK)
        self.assertEqual(out["status"], "printing")
        req, timeout, redirects = calls[0]
        self.assertEqual((req.full_url, req.get_method(), redirects), ("http://10.0.0.5:8898/detail", "POST", 0))
        self.assertEqual(json.loads(req.data), {"serialNumber": SERIAL, "checkCode": CODE})
        self.assertEqual(req.get_header("Content-type"), "application/json")

    def test_refused_credentials(self):
        refusals = [json.dumps({"code": 1, "message": f"bad {SERIAL} {CODE}"}).encode(),
                    json.dumps({"code": "401"}).encode(),
                    sp.urllib.error.HTTPError("http://10.0.0.5:8898/detail", 401, "no", {}, None),
                    sp.urllib.error.HTTPError("http://10.0.0.5:8898/detail", 403, "no", {}, None)]
        for answer in refusals:
            with mock.patch.object(sp, "lan_urlopen", answering(answer)), self.assertRaises(sp.FlashforgeAuthError) as caught:
                sp.ff_detail(LINK)
            self.assertNotIn(SERIAL, str(caught.exception))
            self.assertNotIn(CODE, str(caught.exception))

    def test_other_failures(self):
        cases = [(sp.urllib.error.HTTPError("http://10.0.0.5:8898/detail", 500, "x", {}, io.BytesIO(CODE.encode())), sp.urllib.error.URLError),
                 (b"<html>", ValueError), (b"[1]", ValueError), (b'{"code": 0}', ValueError), (b'{"code": 0, "detail": []}', ValueError)]
        for answer, error in cases:
            with mock.patch.object(sp, "lan_urlopen", answering(answer)), self.assertRaises(error) as caught:
                sp.ff_detail(LINK)
            self.assertNotIn(CODE, str(caught.exception))

    def test_answer_size_is_capped(self):
        with mock.patch.object(sp, "lan_urlopen", answering(b" " * (sp.FF_MAX + 1))), self.assertRaises(sp.urllib.error.URLError):
            sp.ff_detail(LINK)

    def test_only_a_plain_host_is_ever_asked(self):
        self.assertEqual(sp.ff_base("printer.lan"), "http://printer.lan:8898")
        self.assertEqual(sp.ff_base("10.0.0.5"), "http://10.0.0.5:8898")
        for bad in ("", None, "a b", "10.0.0.5/../x", "http://evil.example/x", "user@10.0.0.5", "10.0.0.5:80",
                    "10.0.0.5#x", "x" * 300, ["10.0.0.5"]):
            self.assertEqual(sp.ff_base(bad), "", bad)
        with self.assertRaises(ValueError), mock.patch.object(sp, "lan_urlopen", side_effect=AssertionError("asked")):
            sp.ff_detail(dict(LINK, ip="10.0.0.5/admin"))


class SavedPrinterTest(unittest.TestCase):
    def test_parse_keeps_serial_and_a_plain_host(self):
        out = sp.parse_printers([{"id": "f", "name": "C5", "type": "flashforge", "ip": "http://10.0.0.5:8898/",
                                  "serial": "SN-FF 123!", "user": "x", "units": []}])[0]
        self.assertEqual((out["type"], out["ip"], out["serial"], out["user"]), ("flashforge", "", "SNFF123", ""))
        out = sp.parse_printers([{"id": "f", "type": "flashforge", "ip": "10.0.0.5", "serial": "SN1"}])[0]
        self.assertEqual((out["ip"], out["serial"]), ("10.0.0.5", "SN1"))

    def test_asked_before_booking_and_never_fetched(self):
        self.assertIn("flashforge", sp.PRINTER_TYPES)
        self.assertIn("flashforge", sp.ASK_ONLY)
        with mock.patch.dict(sp._local, {"f": {"link": dict(LINK)}}, clear=True), \
             mock.patch.object(sp, "net_fetch_job", side_effect=AssertionError("fetched")):
            self.assertEqual(sp._link_kind("f"), "flashforge")
            self.assertIsNone(sp._try_fetch("f", {"gcode_file": "x.gcode.3mf"}))

    def test_sync_starts_a_link_only_with_ip_serial_and_code(self):
        started = []
        cfg = [{"id": "f", "type": "flashforge", "ip": "10.0.0.5", "serial": SERIAL, "name": "C5", "units": []},
               {"id": "g", "type": "flashforge", "ip": "10.0.0.6", "serial": "", "name": "NoSerial", "units": []},
               {"id": "h", "type": "flashforge", "ip": "10.0.0.7", "serial": "SN2", "name": "NoCode", "units": []}]
        codes = {sp._code_key("f"): CODE, sp._code_key("g"): CODE}
        with mock.patch.object(sp, "printers_cfg", return_value=cfg), mock.patch.object(sp, "read_codes", return_value=codes), \
             mock.patch.object(sp, "_ff_run", lambda pid, link, stop: started.append((pid, link))), mock.patch.dict(sp._local, clear=True):
            sp._local_sync()
            for e in sp._local.values():
                e["thread"].join(2)
        self.assertEqual(started, [("f", {"kind": "flashforge", "ip": "10.0.0.5", "serial": SERIAL, "code": CODE, "name": "C5"})])

    def test_hand_added_printer_takes_its_host_from_a_found_one(self):
        auto = [{"id": "auto-x", "ip": "10.0.0.5:8898", "name": "Found"}, {"id": "auto-y", "ip": "10.0.0.9", "name": "Other"}]
        saved = [{"id": "f", "type": "flashforge", "ip": "10.0.0.5", "serial": SERIAL, "name": "C5", "units": []}]
        settings = {"printers": {"spoolman": saved}}
        with mock.patch.object(sp, "_auto_printers", auto), mock.patch.object(sp, "get_settings", return_value=settings), \
             mock.patch.object(sp, "source", return_value="spoolman"), \
             mock.patch.object(sp, "moon_entry", side_effect=lambda p, _: dict(p, kind="moonraker", units=[])):
            ids = [p["id"] for p in sp.printers_cfg()]
        self.assertIn("f", ids)
        self.assertNotIn("auto-x", ids)
        self.assertIn("auto-y", ids)


class PollTest(unittest.TestCase):
    def run_once(self, effect):
        reports, applied = [], []
        stop = threading.Event()

        def apply(pid, name, doc, link=None, full=False):
            applied.append(doc)
            sp._live["printers"][pid] = {"name": name}
            stop.set()
        with mock.patch.object(sp, "_live_active", return_value=True), mock.patch.object(sp, "ff_detail", side_effect=effect), \
             mock.patch.object(sp, "live_apply", apply), mock.patch.object(sp, "_report", side_effect=lambda *a, **k: reports.append(a)), \
             mock.patch.object(sp, "_link_done"), mock.patch.object(sp, "drop_stopped"), \
             mock.patch.dict(sp._live["printers"], clear=True), mock.patch.dict(sp._live["links"], clear=True):
            sp._ff_run("f", dict(LINK), stop)
            return applied, reports, dict(sp._live["links"]), dict(sp._live["printers"])

    def test_live_printer_takes_spools_by_hand(self):
        applied, reports, links, printers = self.run_once([detail("toolhead3")])
        self.assertEqual(applied[0]["print"]["ams"]["tray_now"], "2")
        self.assertEqual(links, {"f": "live"})
        # stopped during the poll: the state is dropped, not updated
        self.assertEqual(reports, [("Printer Creator", None)])

    def test_bind_and_toolheads_set_while_running(self):
        stop = threading.Event()
        calls = {"n": 0}

        def apply(pid, name, doc, link=None, full=False):
            sp._live["printers"].setdefault(pid, {"name": name})
            calls["n"] += 1
            if calls["n"] > 1:
                stop.set()
        with mock.patch.object(sp, "_live_active", return_value=True), mock.patch.object(sp, "ff_detail", return_value=detail("toolhead3")), \
             mock.patch.object(sp, "live_apply", apply), mock.patch.object(sp, "_report"), mock.patch.object(sp, "_link_done"), \
             mock.patch.object(sp, "drop_stopped"), mock.patch.object(sp, "FF_POLL", 0), mock.patch.dict(sp._live["printers"], clear=True), mock.patch.dict(sp._live["links"], clear=True):
            sp._ff_run("f", dict(LINK), stop)
            state = dict(sp._live["printers"]["f"])
        self.assertEqual((state["bind"], state["heads"], state["head_count"], state["unit_label"]), ("A", True, 4, ""))

    def test_refused_credentials_stop_the_link_and_never_reach_the_log(self):
        with self.assertLogs(sp.log, level="DEBUG") as logs:
            sp.log.debug("start")
            applied, reports, links, _ = self.run_once(sp.FlashforgeAuthError("the printer refused the serial number or check code"))
        self.assertEqual((applied, links), ([], {"f": "auth"}))
        text = repr(reports) + "\n".join(logs.output)
        self.assertNotIn(SERIAL, text)
        self.assertNotIn(CODE, text)

    def test_unreachable(self):
        stop = threading.Event()
        with mock.patch.object(sp, "_live_active", side_effect=[True, False]), \
             mock.patch.object(sp, "ff_detail", side_effect=sp.urllib.error.URLError("down")), \
             mock.patch.object(sp, "_report") as report, mock.patch.object(sp, "_link_done"), \
             mock.patch.object(sp, "LIVE_RETRY", (0,)), mock.patch.dict(sp._live["links"], clear=True):
            sp._ff_run("f", dict(LINK), stop)
            self.assertEqual(sp._live["links"]["f"], "unreachable")
        report.assert_called_with("Printer Creator", "not reachable")


class BookingTest(unittest.TestCase):
    def test_finished_print_waits_for_the_user(self):
        cfg = [{"id": "f", "type": "flashforge", "ip": "10.0.0.5", "serial": SERIAL, "name": "C5", "units": []}]
        items = [{"n": 1, "grams": 10.0, "preset": "", "material": "PLA", "colour": "FF0000"}]
        run = {"id": "r-ff", "file": items, "plan": None, "job": {}, "pct": 100, "result": "finished", "printer": "C5",
               "printer_id": "f", "name": "x", "late": False, "trays": [{"key": 0, "spool_id": 5}], "ask": True}
        store = {"prints": [], "active": {}, "last": {}, "done": []}
        booked = []
        with mock.patch.object(sp, "printers_cfg", return_value=cfg), mock.patch.dict(sp._local, {"f": {"link": dict(LINK)}}, clear=True), \
             mock.patch.object(sp, "usage_load", return_value=store), mock.patch.object(sp, "usage_save"), \
             mock.patch.object(sp, "current_origin", return_value=("http://sm", 1)), \
             mock.patch.object(sp, "plate_spools", return_value=SPOOLS), mock.patch.object(sp, "usage_mode", return_value="auto"), \
             mock.patch.object(sp, "usage_book", side_effect=lambda *a: booked.append(a) or ""):
            sp.usage_finish(run, "f")
        self.assertEqual(booked, [])
        self.assertEqual(store["prints"][0]["rows"][0]["spool"], 5)

    def test_track_marks_a_flashforge_print_ask_only(self):
        state = {"name": "C5", "link": "f", "units": {}, "ext": {},
                 "job": {"gcode_state": "RUNNING", "mc_percent": 1, "subtask_name": "cube", "gcode_file": "cube.gcode.3mf"}}
        store = {"prints": [], "active": {}, "last": {}, "done": []}
        with mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(sp, "usage_mode", return_value="auto"), \
             mock.patch.object(sp, "usage_load", return_value=store), mock.patch.object(sp, "usage_save"), \
             mock.patch.dict(sp._local, {"f": {"link": dict(LINK)}}, clear=True):
            events = sp.usage_track("f", state, True)
        start = [e for e in events if e[0] == "start"]
        self.assertEqual(len(start), 1)
        self.assertTrue(start[0][2]["ask"])


if __name__ == "__main__":
    unittest.main()
