"""Edge cases for PrusaLink, OctoPrint and Klipper job reads: refused keys, redirects, odd answers, dropped links."""
import io
import json
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.request
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()


class Resp:
    def __init__(self, body=b"", status=200, chunks=None):
        self.status = status
        self.stream = io.BytesIO(body)
        self.chunks = list(chunks) if chunks is not None else None

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False

    def read(self, n=-1):
        if self.chunks is not None:
            return self.chunks.pop(0) if self.chunks else b""
        return self.stream.read(n)


PRUSA = {"kind": "prusalink", "ip": "10.0.0.5", "user": "maker", "code": "pw", "name": "MK4"}
OCTO = {"kind": "octoprint", "ip": "10.0.0.6:5000", "code": "KEY", "name": "Octo"}


class Opener:
    def __init__(self, answer):
        self.answer, self.requests = answer, []

    def open(self, req, timeout=None):
        self.requests.append(req)
        if isinstance(self.answer, BaseException):
            raise self.answer
        return self.answer


class NetRequestTest(unittest.TestCase):
    def open(self, link, answer, path="/api/job"):
        opener = Opener(answer)
        with mock.patch.object(sp.urllib.request, "build_opener", return_value=opener) as build:
            out = sp._net_request(link, path)
        return out, opener.requests, build.call_args[0]

    def test_no_system_proxy(self):
        """SPL-048: the printer is asked directly, never through a system proxy."""
        with mock.patch.dict("os.environ", {"http_proxy": "http://proxy.invalid:3128"}):
            handlers = self.open(OCTO, Resp(b"{}"))[2]
        proxies = [h for h in handlers if isinstance(h, urllib.request.ProxyHandler)]
        self.assertEqual([h.proxies for h in proxies], [{}])

    def test_paths_off_the_printer_refused(self):
        for path in ("api/job", "//evil.example/x", "http://evil/x"):
            with self.assertRaises(ValueError, msg=path):
                sp._net_request(OCTO, path)
        with self.assertRaises(ValueError):
            sp._net_request({"ip": "a b"}, "/x")

    def test_api_key_header_and_quoting(self):
        _, reqs, handlers = self.open(OCTO, Resp(b"{}"), "/downloads/files/local/peça 1#.gcode")
        self.assertEqual(reqs[0].get_header("X-api-key"), "KEY")
        self.assertEqual(reqs[0].full_url, "http://10.0.0.6:5000/downloads/files/local/pe%C3%A7a%201%23.gcode")
        self.assertEqual(handlers[1:], (sp._SameHostRedirect,))

    def test_digest_for_prusalink_user(self):
        _, reqs, handlers = self.open(PRUSA, Resp(b"{}"))
        self.assertIsNone(reqs[0].get_header("X-api-key"))
        self.assertIsInstance(handlers[1], urllib.request.HTTPDigestAuthHandler)
        _, reqs, _ = self.open(dict(PRUSA, user=""), Resp(b"{}"))   # PrusaLink with an API key instead
        self.assertEqual(reqs[0].get_header("X-api-key"), "pw")

    def test_auth_refusals(self):
        for link, word in ((PRUSA, "password"), (OCTO, "API key")):
            for code in (401, 403):
                with self.assertRaises(sp.NetAuthError) as ctx:
                    self.open(link, urllib.error.HTTPError("u", code, "no", {}, None))
                self.assertIn(word, str(ctx.exception))

    def test_other_http_errors_pass(self):
        with self.assertRaises(urllib.error.HTTPError):
            self.open(OCTO, urllib.error.HTTPError("u", 500, "boom", {}, None))


class RedirectTest(unittest.TestCase):
    def test_other_host_refused_same_host_followed(self):
        handler = sp._SameHostRedirect()
        req = urllib.request.Request("http://10.0.0.6:5000/api/job", headers={"X-Api-Key": "KEY"})
        with self.assertRaises(urllib.error.HTTPError):
            handler.redirect_request(req, io.BytesIO(), 302, "Found", {}, "http://evil.example/steal")
        with self.assertRaises(urllib.error.HTTPError):   # another port is another server
            handler.redirect_request(req, io.BytesIO(), 302, "Found", {}, "http://10.0.0.6:80/api/job")
        new = handler.redirect_request(req, io.BytesIO(), 302, "Found", {}, "http://10.0.0.6:5000/api/job/")
        self.assertEqual(new.full_url, "http://10.0.0.6:5000/api/job/")


class NetJsonTest(unittest.TestCase):
    def json(self, resp):
        with mock.patch.object(sp, "_net_request", return_value=resp):
            return sp.net_json(OCTO, "/api/job")

    def test_shapes(self):
        self.assertEqual(self.json(Resp(b"ignored", status=204)), {})
        self.assertEqual(self.json(Resp(b"")), {})
        self.assertEqual(self.json(Resp(b"[1]")), {})
        self.assertEqual(self.json(Resp('{"a": "ü"}'.encode())), {"a": "ü"})

    def test_too_large_and_garbage(self):
        with self.assertRaises(ValueError):
            self.json(Resp(b" " * (4 * 1024 * 1024 + 1)))
        for body in (b"<html>", b"\xff\xfe"):
            with self.assertRaises(ValueError):
                self.json(Resp(body))


class JobShapeTest(unittest.TestCase):
    def test_prusalink_odd_fields(self):
        out = sp.prusalink_job({"printer": "x", "job": [1]}, None)
        self.assertEqual(out["gcode_state"], "IDLE")
        out = sp.prusalink_job({"printer": {"state": "printing"}, "job": {"progress": 1e308, "time_remaining": -5}},
                               {"file": {"name": "a.gcode", "refs": {"download": 5}}})
        self.assertEqual(out["mc_percent"], 100)
        self.assertNotIn("mc_remaining_time", out)
        self.assertNotIn("download", out)
        self.assertEqual(out["gcode_file"], "/a.gcode")

    def test_octoprint_odd_fields(self):
        out = sp.octoprint_job({"state": None, "job": "x", "progress": [1]})
        self.assertNotIn("gcode_state", out)
        self.assertEqual((out["mc_percent"], out["task_id"]), (0, ""))
        out = sp.octoprint_job({"state": "Printing", "progress": {"completion": float("nan"), "printTimeLeft": 120},
                                "job": {"file": {"path": "/sub/日本.gcode", "origin": "sdcard", "date": 17}}})
        self.assertEqual(out["mc_remaining_time"], 2)
        self.assertNotIn("download", out)
        self.assertEqual(out["task_id"], "/sub/日本.gcode@17")


class NetDocTest(unittest.TestCase):
    def test_ext_only(self):
        doc, heads = sp.net_doc({"download": "/x"}, {"units": [{"kind": "ext", "slots": [None]}]}, [])
        self.assertFalse(heads)
        self.assertEqual(doc["print"]["ams"], {"tray_now": "254"})
        self.assertNotIn("download", doc["print"])

    def test_two_heads_no_tray_now(self):
        doc, heads = sp.net_doc({}, {"units": [{"kind": "tool", "slots": [None]}, {"kind": "tool", "slots": [None]}]}, [])
        self.assertTrue(heads)
        self.assertNotIn("tray_now", doc["print"]["ams"])


class NetPollTest(unittest.TestCase):
    def test_prusalink_reads_job_only_when_status_has_one(self):
        answers = {"/api/v1/status": {"printer": {"state": "IDLE"}, "job": {}}}
        with mock.patch.object(sp, "net_json", side_effect=lambda link, path: answers[path]) as nj:
            self.assertEqual(sp.net_poll(PRUSA)["gcode_state"], "IDLE")
        self.assertEqual(nj.call_count, 1)
        answers = {"/api/v1/status": {"printer": {"state": "PRINTING"}, "job": {"id": 3}},
                   "/api/v1/job": {"id": 3, "progress": 50}}
        with mock.patch.object(sp, "net_json", side_effect=lambda link, path: answers[path]):
            self.assertEqual(sp.net_poll(PRUSA)["mc_percent"], 50)

    def test_octoprint(self):
        with mock.patch.object(sp, "net_json", return_value={"state": "Operational"}):
            self.assertEqual(sp.net_poll(OCTO)["gcode_state"], "IDLE")


class OnceStop(threading.Event):
    """Stops the poll loop at its first wait."""

    def wait(self, timeout=None):
        self.waited = timeout
        self.set()
        return True


class NetRunTest(unittest.TestCase):
    def setUp(self):
        self.live = {"seen": 0.0, "printers": {}, "links": {}, "keep": False}
        for patcher in (mock.patch.object(sp._live_updates, "_live", self.live),
                        mock.patch.object(sp._live_updates, "_live_active", return_value=True),
                        mock.patch.object(sp._live_updates, "_link_done"),
                        mock.patch.object(sp._live_updates, "live_apply"),
                        mock.patch.object(sp._printers, "printers_cfg",
                                          return_value=[{"id": "p1", "units": [{"kind": "tool", "slots": [None]}]}]),
                        mock.patch.object(sp._peers, "target_for_host", return_value=""),
                        mock.patch.object(sp._core, "_report")):
            patcher.start()
            self.addCleanup(patcher.stop)

    def run_once(self, poll):
        stop = OnceStop()
        with mock.patch.object(sp, "net_poll", side_effect=poll):
            sp._net_run("p1", OCTO, stop)
        return stop

    def test_good_poll_marks_live_and_heads(self):
        self.live["printers"]["p1"] = {"name": "Octo", "units": {}}
        stop = self.run_once(lambda link: {"gcode_state": "RUNNING", "download": "/dl/a.gcode"})
        self.assertEqual(self.live["links"]["p1"], "live")
        self.assertEqual(self.live["printers"]["p1"]["head_count"], 1)
        self.assertEqual(self.live["printers"]["p1"]["download"], "/dl/a.gcode")
        self.assertEqual(stop.waited, sp.NET_POLL)

    def test_auth_refusal_stops_the_link(self):
        stop = OnceStop()
        with mock.patch.object(sp, "net_poll", side_effect=sp.NetAuthError("refused")):
            sp._net_run("p1", OCTO, stop)
        self.assertEqual(self.live["links"]["p1"], "auth")
        self.assertFalse(stop.is_set())   # returned at once, no wait

    def test_dropped_link_retries(self):
        for exc, reason in ((urllib.error.URLError("down"), "not reachable"), (TimeoutError(), "not reachable"),
                            (ValueError("answer too large"), "answer too large")):
            stop = self.run_once(exc)
            self.assertEqual(self.live["links"]["p1"], "unreachable")
            self.assertEqual(stop.waited, sp._live_updates.LIVE_RETRY[0])
            self.assertEqual(sp._core._report.call_args[0][1], reason)

    def test_stop_during_poll_drops_state(self):
        stop = threading.Event()

        def poll(link):
            stop.set()
            return {}
        with mock.patch.object(sp, "net_poll", side_effect=poll):
            sp._net_run("p1", OCTO, stop)
        self.assertNotIn("p1", self.live["links"])

    def test_stopped_after_apply_pops_printer(self):
        stop = threading.Event()

        def apply(*a, **k):
            stop.set()
        with mock.patch.object(sp._live_updates, "live_apply", side_effect=apply), \
             mock.patch.object(sp, "net_poll", return_value={"gcode_state": "IDLE"}):
            sp._net_run("p1", OCTO, stop)
        self.assertNotIn("p1", self.live["printers"])


class TailTest(unittest.TestCase):
    def test_206_and_200(self):
        self.assertEqual(sp.read_http_tail(Resp(b"6789", status=206), size=4), b"6789")
        chunks = [b"a" * 5, b"b" * 5, b"c" * 5]
        self.assertEqual(sp.read_http_tail(Resp(chunks=chunks), size=4), b"cccc")

    def test_cap(self):
        self.assertIsNone(sp.read_http_tail(Resp(chunks=[b"x" * 10, b"y" * 10]), size=4, cap=15))

    def test_gcode_tail_items(self):
        opener = mock.Mock(side_effect=AssertionError("opened"))
        self.assertIsNone(sp._gcode_tail_items(OCTO, "/a.BGCODE", opener))
        gcode = b"; filament used [g] = 1.5, 0, 2.25\n; filament_colour = #FF0000;#00ff00;zz\n; filament_type = PLA;PETG\n"
        out = sp._gcode_tail_items(OCTO, "/a.gcode", lambda link, path, headers: Resp(gcode, status=206))
        self.assertEqual([(i["n"], i["grams"], i["colour"], i["material"]) for i in out],
                         [(1, 1.5, "FF0000", "PLA"), (3, 2.25, "", "")])
        self.assertIsNone(sp._gcode_tail_items(OCTO, "/a.gcode", lambda *a: Resp(b"GCDE\x01\x00", status=206)))
        self.assertIsNone(sp._gcode_tail_items(OCTO, "/a.gcode", lambda *a: Resp(b"\xff\xfe; nothing", status=206)))

    def test_parse_tail_bytes_and_none(self):
        self.assertIsNone(sp.parse_gcode_tail([b"; filament used [g] = 0", b"G1 X0"]))
        self.assertEqual(sp.parse_gcode_tail([b"; filament used [g] = 3", b"; comment \xff"])[0]["grams"], 3.0)
        self.assertIsNone(sp.parse_gcode_tail([b"; filament used [g] = 3\xff"]))


class FetchJobTest(unittest.TestCase):
    def setUp(self):
        patcher = mock.patch.object(sp._live_updates, "_live", {"printers": {}, "links": {}})
        self.live = patcher.start()
        self.addCleanup(patcher.stop)

    def test_net_fetch_paths(self):
        self.assertIsNone(sp.net_fetch_job(PRUSA, {"file": "a.gcode"}, "p1"))   # PrusaLink needs its download ref
        self.assertIsNone(sp.net_fetch_job(OCTO, {"file": ""}, "p1"))
        with mock.patch.object(sp, "_gcode_tail_items", return_value=[{"n": 1}]) as tail:
            self.assertIsNone(sp.net_fetch_job(OCTO, sp.job_ident({"gcode_file": "/sub/a.gcode"}), "p1"))   # no live path
            self.live["printers"]["p1"] = {"download": "/usb/A.GCO", "download_job": sp.job_ident({"gcode_file": "A.GCO"})}
            sp.net_fetch_job(PRUSA, sp.job_ident({"gcode_file": "A.GCO"}), "p1")
            self.assertEqual(tail.call_args[0][1], "/usb/A.GCO")
            tail.reset_mock()
            # Another file selected since the print: never its weights; an SD-card job has no path at all.
            self.assertIsNone(sp.net_fetch_job(PRUSA, sp.job_ident({"gcode_file": "B.GCO"}), "p1"))
            self.live["printers"]["p1"] = {"download": "", "download_job": sp.job_ident({"gcode_file": "sd.gcode"})}
            self.assertIsNone(sp.net_fetch_job(OCTO, sp.job_ident({"gcode_file": "sd.gcode"}), "p1"))
            tail.assert_not_called()

    def test_moon_fetch(self):
        link = {"ip": "10.0.0.7:7125"}
        self.assertIsNone(sp.moon_fetch_job(link, {"file": ""}))
        meta = {"filament_weights": [1.25, "x", None, -1, 2], "filament_type": "PLA;PETG", "filament_colors": ["#FF0000"],
                "filament_name": '"Generic PLA";"日本"'}
        with mock.patch.object(sp._moonraker, "_moon_get", return_value=meta) as get:
            out = sp.moon_fetch_job(link, {"file": "/a b.gcode"})
        self.assertIn("filename=a%20b.gcode", get.call_args[0][1])
        self.assertEqual([(i["n"], i["preset"], i["colour"]) for i in out], [(1, "Generic PLA", "FF0000"), (5, "", "")])
        for exc in (urllib.error.HTTPError("u", 404, "no", {}, None), ValueError("bad json")):
            with mock.patch.object(sp._moonraker, "_moon_get", side_effect=exc), \
                 mock.patch.object(sp, "_gcode_tail_items", return_value=None) as tail:
                self.assertIsNone(sp.moon_fetch_job(link, {"file": "a.gcode"}))
            self.assertEqual(tail.call_args[0][1], "/server/files/gcodes/a.gcode")

    def test_a_multi_filament_total_is_not_put_on_filament_1(self):
        """SPL-049: an older Moonraker's total of a two-filament print: the G-code's per-filament figures win."""
        meta = {"filament_weight_total": 30.0, "filament_type": "PLA;PETG", "filament_name": "A;B"}
        self.assertIsNone(sp.moon_items(meta))
        tail = [{"n": 1, "grams": 10.0}, {"n": 2, "grams": 20.0}]
        with mock.patch.object(sp._moonraker, "_moon_get", return_value=meta), \
                mock.patch.object(sp._netprinters, "_gcode_tail_items", return_value=tail):
            self.assertEqual(sp.moon_fetch_job({"ip": "10.0.0.9"}, {"file": "a.gcode"}), tail)
        with mock.patch.object(sp._moonraker, "_moon_get", return_value=meta), \
                mock.patch.object(sp._netprinters, "_gcode_tail_items", return_value=None):
            # No per-slot evidence. Keep the slice plan or manual choice instead of charging slot one.
            self.assertIsNone(sp.moon_fetch_job({"ip": "10.0.0.9"}, {"file": "a.gcode"}))
            self.assertIsNone(sp.moon_items(meta, any_total=True))

    def test_moon_items_total_only(self):
        self.assertEqual(sp.moon_items({"filament_weight_total": 12.5})[0]["grams"], 12.5)
        self.assertIsNone(sp.moon_items({"filament_weight_total": 0}))
        self.assertIsNone(sp.moon_items({}))

    def test_moon_open_quotes_path(self):
        with mock.patch.object(sp, "lan_urlopen", return_value="R") as urlopen:
            self.assertEqual(sp._moon_open({"ip": "10.0.0.7"}, "/server/files/gcodes/ü.gcode", {"Range": "bytes=-1"}), "R")
        req = urlopen.call_args[0][0]
        self.assertEqual(req.full_url, "http://10.0.0.7/server/files/gcodes/%C3%BC.gcode")
        self.assertEqual(req.get_header("Range"), "bytes=-1")


class SliceFillTest(unittest.TestCase):
    def test_no_target(self):
        with mock.patch.object(sp._sources, "source", return_value="spoolman"):
            self.assertFalse(sp.slice_fill([{"n": 1, "grams": 0}], "h"))
            self.assertFalse(sp.slice_fill([{"n": 1, "grams": 2}], "", preset=""))
        with mock.patch.object(sp._sources, "source", return_value="bambu"):
            self.assertFalse(sp.slice_fill([{"n": 1, "grams": 2}], "h"))

    def test_spools_read_from_origin_when_not_given(self):
        printer = {"id": "p", "name": "P", "type": "octoprint", "ip": "10.0.0.6", "units": [{"kind": "tool", "slots": [None]}]}
        with mock.patch.object(sp._printers, "printers_cfg", return_value=[printer]), \
             mock.patch.object(sp._sources, "source", return_value="spoolman"), \
             mock.patch.object(sp._spoolman_sync, "current_origin", return_value=("bambu", 1)), \
             mock.patch.object(sp._plate_check, "plate_spools") as plate, \
             mock.patch.object(sp._plate_check, "match_spools", return_value=[]):
            self.assertFalse(sp.slice_fill([{"n": 1, "grams": 3}], "10.0.0.6"))
        plate.assert_not_called()

    def test_apply_pick_printer_gone(self):
        pick = {"printer": "gone", "spools": [5], "unit": 0, "slot": 0}
        with mock.patch.object(sp._printers, "printers_cfg", return_value=[]):
            self.assertFalse(sp.apply_pick(pick, {"spool": 5}))
        self.assertFalse(sp.apply_pick(pick, {"spool": 6}))
        self.assertFalse(sp.apply_pick(pick, "junk"))

    def test_slice_dest_config_raising(self):
        ctx = mock.Mock(config_value=mock.Mock(side_effect=RuntimeError("no such key")))
        with mock.patch.dict(sp._filament_profiles._ui_snap, {"host": "", "preset": ""}, clear=False):
            self.assertEqual(sp.slice_dest(ctx), ("", ""))

    def test_slice_fill_ctx_nothing_to_fill(self):
        with mock.patch.object(sp, "slice_dest", return_value=("h", "")), \
             mock.patch.object(sp._filament_profiles, "spawn") as spawn:
            sp.slice_fill_ctx(None, [{"grams": 0}])
        spawn.assert_not_called()


class UsageFileTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        patcher = mock.patch.object(sp, "USAGE_FILE", Path(self.tmp.name) / "usage.json")
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_unreadable_kept_aside(self):
        sp.USAGE_FILE.write_bytes(b"\xff{not json")
        with mock.patch.object(sp._filament_profiles, "_keep_unreadable") as keep:
            self.assertEqual(sp.usage_load()["prints"], [])
        keep.assert_called_once()

    def test_os_error(self):
        sp.USAGE_FILE.mkdir()   # a folder where the file should be
        self.assertEqual(sp.usage_load(), {"prints": [], "active": {}, "last": {}, "done": []})

    def test_old_pending_and_odd_rows(self):
        sp.USAGE_FILE.write_text(json.dumps({"pending": [{"a": 1}, "junk"] * 6, "active": [], "done": {}}))
        out = sp.usage_load()
        self.assertEqual(len(out["prints"]), 6)   # every old pending print is still owed: none dropped
        self.assertEqual((out["active"], out["done"]), ({}, []))
        sp.USAGE_FILE.write_text(json.dumps({"prints": ["junk", {"rows": "x"}, {"rows": ["r", {"state": "sending"}]}]}))
        out = sp.usage_load()
        # Not a print: left out (SPL-029). A row that isn't one is dropped; a print keeps its owed rows.
        self.assertEqual(len(out["prints"]), 2)
        self.assertEqual(out["prints"][1]["state"], "unknown")
        self.assertTrue(out["prints"][1]["rows"][0]["error"])


class TakePlanTest(unittest.TestCase):
    def test_plan_for_preset_printer(self):
        local = {"a": {"link": {"ip": "10.0.0.1"}}, "b": {"link": {"ip": "10.0.0.2"}}}
        with mock.patch.dict(sp._usage, {"plan": {"slots": [1], "printer": "b", "host": "10.0.0.1", "time": time.time()}}), \
             mock.patch.object(sp._live_updates, "_local", local):
            self.assertIsNone(sp.take_plan("a"))
            self.assertEqual(sp.take_plan("b"), [1])


class TagIdsTest(unittest.TestCase):
    def test_odd_tag_values(self):
        self.assertEqual(sp._tag_ids({"uid": "04:63:12:0E"}), {"0463120E"})
        self.assertEqual(sp._tag_ids('"04a1b2c3d4"'), {"04A1B2C3D4"})
        self.assertEqual(sp._tag_ids('["04a1b2c3", "04a1b2c4"]'), {"04A1B2C3", "04A1B2C4"})
        self.assertEqual(sp._tag_ids("[not json 04A1B2C3"), set())
        self.assertEqual(sp._tag_ids(["00000000", "short", None, 10 ** 40, "日本語テキスト"]),
                         {str(10 ** 40)})

    def test_match_spool_by_id_archived_falls_back_to_tag(self):
        spools = [{"id": 5, "archived": True, "extra": {"tag": '"04A1B2C3"'}},
                  {"id": 6, "extra": {"tag": '"04A1B2C3"'}}]
        self.assertEqual(sp.match_spool({"spool_id": 5, "tag_uid": "04A1B2C3"}, spools)["id"], 6)
        self.assertIsNone(sp.match_spool({"spool_id": 99}, spools))


if __name__ == "__main__":
    unittest.main()
