"""Edge cases for rfid.py: garbage printer reports, broken job files, missing state, None everywhere.
Nothing reaches the network or a printer: sockets, FTP and Spoolman are stand-ins."""

import http.client
import io
import socket
import tempfile
import unittest
import urllib.error
import urllib.request
import zipfile
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()

SLICE = ('<config><plate><metadata key="index" value="1"/>'
         '<filament id="1" used_g="12.5" type="PLA" color="#FF0000" tray_info_idx="GFL99"/></plate></config>')


def _zip(files: dict, method=zipfile.ZIP_STORED) -> bytes:
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", method) as box:
        for name, data in files.items():
            box.writestr(name, data)
    return buf.getvalue()


def _corrupt_deflate(name: str, data: bytes) -> bytes:
    """A zip whose member's deflate stream is broken: reading it raises zlib.error, not BadZipFile."""
    raw = bytearray(_zip({name: data}, zipfile.ZIP_DEFLATED))
    raw[30 + len(name)] = 0x00   # first byte of the deflate data: a stored block with bad lengths
    return bytes(raw)


class FakeFtp:
    def __init__(self, files: dict, fail=()):
        self.files, self.fail, self.closed = files, fail, False

    def pull(self, cmd, out, limit):
        verb, path = cmd.split(" ", 1)
        if path in self.fail:
            raise OSError("listing refused")
        if verb == "NLST":
            out.write("\n".join(p for p in self.files if p.rsplit("/", 1)[0] == path.rstrip("/")).encode())
        else:
            out.write(self.files[path])

    def quit(self):
        raise OSError("gone")

    def close(self):
        self.closed = True


class ReportNumbersTest(unittest.TestCase):
    def test_garbage_values_are_none(self):
        for value in (None, True, False, "abc", "", "nan", "inf", "-inf", [1], {"a": 1}, float("nan"), b"12"):
            self.assertIsNone(sp._report_num(value, 0, 100), value)

    def test_range_is_open_below_closed_above(self):
        self.assertIsNone(sp._report_num("0", 0, 100))
        self.assertEqual(sp._report_num("100", 0, 100), 100.0)
        self.assertIsNone(sp._report_num(100.0001, 0, 100))
        self.assertEqual(sp._report_num(" 42 ", 0, 100), 42.0)
        self.assertEqual(sp._report_num("４２", 0, 100), 42.0)   # full-width digits still read


class TrayTagTest(unittest.TestCase):
    def test_tags(self):
        self.assertEqual(sp.tray_tag({}), "")
        self.assertEqual(sp.tray_tag({"tray_uuid": None, "tag_uid": None}), "")
        self.assertEqual(sp.tray_tag({"tag_uid": "5E2A41C900000100"}), "5E2A41C900000100")
        self.assertEqual(sp.tray_tag({"tray_uuid": "0" * 32, "tag_uid": "0" * 16}), "")


class OfferEdgeTest(unittest.TestCase):
    BASE = {"tray_uuid": "A" * 32, "tray_type": "PLA", "tray_info_idx": "GFA00"}

    def test_minimal_tray(self):
        self.assertEqual(sp.rfid_offer(self.BASE, set()), {"tag": "A" * 32, "type": "PLA", "name": "PLA", "colours": [],
                                                          "remain": None, "weight": None, "diameter": None, "nozzle": None})

    def test_garbage_fields(self):
        tray = {**self.BASE, "tray_type": "  PETG  ", "cols": [None, 5, "zz", "FF0000FF"], "tray_sub_brands": "é" * 100,
                "tray_color": "00FF00FF", "nozzle_temp_min": "nan", "nozzle_temp_max": "220", "remain": "0"}
        offer = sp.rfid_offer(tray, set())
        self.assertEqual(offer["type"], "PETG")
        self.assertEqual(offer["name"], "é" * 64)
        self.assertEqual(offer["colours"], ["00FF00"])   # one colour from cols: the tray colour wins
        self.assertEqual(offer["remain"], 0.0)
        self.assertIsNone(offer["nozzle"])

    def test_whitespace_type_and_spool_id(self):
        self.assertIsNone(sp.rfid_offer({**self.BASE, "tray_type": "   "}, set()))
        self.assertIsNone(sp.rfid_offer({**self.BASE, "tray_type": None}, set()))
        self.assertIsNotNone(sp.rfid_offer({**self.BASE, "spool_id": ""}, set()))


class SkipEdgeTest(unittest.TestCase):
    def test_refused_inputs(self):
        for pid, tag in ((None, "A" * 32), ("", "A" * 32), ("x" * 65, "A" * 32), ("p", None), ("p", 12), ("p", ""),
                         ("p", "0" * 32)):
            with mock.patch.object(sp, "update_settings") as update:
                self.assertFalse(sp.rfid_skip(pid, tag), (pid, tag))
            update.assert_not_called()

    def test_keeps_the_newest_per_printer(self):
        settings = {sp.RFID_SKIP: {"p": [f"{i:032X}" for i in range(1, sp.RFID_SKIP_MAX + 1)], "q": "junk", 5: ["B" * 32, 7]}}
        with mock.patch.object(sp, "update_settings", side_effect=lambda fn: fn(settings)) as update:
            out = sp.rfid_skip("p", f"{1:032X}")
        update.assert_called_once()
        kept = out[sp.RFID_SKIP]
        self.assertEqual(len(kept["p"]), sp.RFID_SKIP_MAX)
        self.assertEqual(kept["p"][-1], f"{1:032X}")
        self.assertEqual(kept["5"], ["B" * 32])
        self.assertNotIn("q", kept)

    def test_garbage_settings(self):
        for raw in (None, [], "x", 5):
            self.assertEqual(sp._rfid_skipped({sp.RFID_SKIP: raw}), {})
        with mock.patch.object(sp, "get_settings", return_value={sp.RFID_SKIP: {"p": ["A", "B"], "q": ["C"]}}):
            self.assertEqual(sp.rfid_skipped_count(), 3)


def _state(units=None, ext=None, **extra):
    return {"units": units or {}, "ext": ext or {}, **extra}


TRAY = {"tray_uuid": "A" * 32, "tag_uid": "1234567890ABCDEF", "tray_type": "PLA", "tray_info_idx": "GFA00"}


class KnownAndOffersTest(unittest.TestCase):
    def setUp(self):
        patch = mock.patch.dict(sp._live, {"printers": {"p": _state({0: {0: TRAY, 1: {}}}, ext=dict(TRAY))}})
        patch.start()
        self.addCleanup(patch.stop)
        sp._archived_tags.update(url="", time=0.0, tags=set())

    def test_with_archived_reads_nothing_more(self):
        with mock.patch.object(sp, "get_settings", return_value={}), mock.patch.object(sp, "_spoolman_open") as open_:
            out = sp.rfid_known("http://sm", [], True)
        open_.assert_not_called()
        self.assertEqual(out["rfid_checked"], {"A" * 32})

    def test_archived_spools_are_read_once_and_kept(self):
        archived = [{"id": 1, "archived": True, "extra": {"tag": '"' + "A" * 32 + '"'}}, "junk", {"id": 2, "archived": False}]
        with mock.patch.object(sp, "get_settings", return_value={}), \
             mock.patch.object(sp, "_spoolman_open", return_value=archived) as open_, mock.patch.object(sp, "_report") as report:
            first = sp.rfid_known("http://sm", [], False)
            sp.rfid_known("http://sm", [], False)
        self.assertIn("A" * 32, first["rfid_known"])
        self.assertEqual(open_.call_count, 1)
        report.assert_called_with("Archived spool tags", None)

    def test_archived_read_failing_offers_nothing(self):
        with mock.patch.object(sp, "get_settings", return_value={}), \
             mock.patch.object(sp, "_spoolman_open", side_effect=OSError("down")), mock.patch.object(sp, "_report") as report:
            out = sp.rfid_known("http://sm", [], False)
        self.assertEqual(out["rfid_checked"], set())
        report.assert_called_with("Archived spool tags", "down")

    def test_archived_none_answer(self):
        with mock.patch.object(sp, "get_settings", return_value={}), \
             mock.patch.object(sp, "_spoolman_open", return_value=None), mock.patch.object(sp, "_report"):
            self.assertEqual(sp.rfid_known("http://sm", [], False)["rfid_checked"], {"A" * 32})

    def test_skipped_by_chip_uid(self):
        with mock.patch.object(sp, "get_settings", return_value={sp.RFID_SKIP: {"p": ["1234567890ABCDEF"]}}), \
             mock.patch.object(sp, "_spoolman_open") as open_:
            self.assertEqual(sp.rfid_known("http://sm", [], False)["rfid_checked"], set())
        open_.assert_not_called()

    def offers(self, source="spoolman", origin="http://sm", cache=None, settings=None):
        cache = cache if cache is not None else {"url": "http://sm", "time": 1.0, "rfid_known": set(), "rfid_checked": {"A" * 32}}
        with mock.patch.object(sp, "source", return_value=source), \
             mock.patch.object(sp, "current_origin", return_value=(origin, 1)), \
             mock.patch.dict(sp._spool_cache, cache), mock.patch.object(sp, "get_settings", return_value=settings or {}):
            return sp.rfid_offers()

    def test_offers_once_per_tag(self):
        out = self.offers()
        self.assertEqual([(o["unit"], o["slot"]) for o in out], [(0, 0)])

    def test_no_offers_without_a_fresh_list(self):
        self.assertEqual(self.offers(source="bambu"), [])
        self.assertEqual(self.offers(origin=""), [])
        self.assertEqual(self.offers(cache={"url": "http://other", "time": 1.0}), [])
        self.assertEqual(self.offers(cache={"url": "http://sm", "time": 0.0}), [])
        self.assertEqual(self.offers(cache={"url": "http://sm", "time": 1.0, "rfid_known": None, "rfid_checked": None}), [])
        self.assertEqual(self.offers(settings={sp.RFID_SKIP: {"p": ["A" * 32]}}), [])


class LoadedAndTrayTest(unittest.TestCase):
    def test_loaded_orders_ams_then_ht_then_external(self):
        state = _state({129: {0: {"tray_type": "PETG"}}, 0: {2: {"tray_type": "PLA"}}}, ext={"tray_type": "TPU"})
        trays = sp._loaded(state)
        self.assertEqual([t["key"] for t in trays], [0, 1, 2, 3, 129, 254])
        self.assertTrue(trays[-1]["spare"])
        self.assertEqual(sp._loaded(_state(ext={"tray_type": "PLA"}))[0]["spare"], False)
        self.assertEqual(sp._loaded(_state()), [])

    def test_note_tray(self):
        run = {"trays": [{"key": 0}]}
        state = _state({0: {1: {"tray_type": "PLA"}}}, run=run,
                       prog={"tray_now": "1", "gcode_state": "running", "layer_num": "3"})
        events = sp._note_tray("d", state)
        self.assertEqual(events[0][0], "save")
        self.assertEqual(run["used"], [1])
        self.assertEqual(len(run["trays"]), 4)   # tray 1 wasn't in the start list: read again
        self.assertEqual(sp._note_tray("d", state), [])   # already noted

    def test_note_tray_ignores(self):
        for state in (_state(), _state(run={"trays": []}, prog=None),
                      _state(run={"trays": []}, prog={"tray_now": "255", "gcode_state": "RUNNING", "layer_num": 5}),
                      _state(run={"trays": []}, prog={"tray_now": "0", "gcode_state": "PAUSE", "layer_num": 5}),
                      _state(run={"trays": []}, prog={"tray_now": "0", "gcode_state": "RUNNING", "layer_num": "x"})):
            self.assertEqual(sp._note_tray("d", state), [])

    def test_run_tray(self):
        red = {"key": 0, "tray_type": "PLA", "tray_color": "FF0000FF"}
        blue = {"key": 1, "tray_type": "PLA", "tray_color": "0000FFFF"}
        item = {"n": 2, "material": "PLA", "colour": "0000FF"}
        self.assertIs(sp.run_tray({"trays": [red, blue], "used": [0]}, item, 1), red)   # the one tray seen feeding
        self.assertIs(sp.run_tray({"trays": [red, blue]}, item, 2), blue)              # the one fitting colour
        self.assertIsNone(sp.run_tray({"trays": [red, dict(red, key=1)]}, dict(item, colour="FF0000"), 2))  # a tie: never guessed
        self.assertEqual(sp.run_tray({"trays": [red, dict(red, key=1)]}, dict(item, material="ABS"), 2)["key"], 1)  # none fits: by position
        self.assertIsNone(sp.run_tray({"trays": [red, dict(red, key=1)]}, dict(item, n=5, colour="FF0000"), 2))
        self.assertIsNone(sp.run_tray({}, dict(item, n=0), 1))
        self.assertIsNone(sp.run_tray({"trays": [red, blue], "used": [0, 9]}, dict(item, material="ABS"), 2))
        self.assertTrue(sp._fits({"material": "PLA", "colour": None}, {"tray_type": "PLA", "tray_color": None}))


class JobIdentTest(unittest.TestCase):
    def test_ident_from_garbage(self):
        self.assertEqual(sp.job_ident({"task_id": 0, "subtask_name": None}),
                         {"task_id": "", "subtask_id": "", "gcode_start_time": "", "name": "", "file": ""})

    def test_same_job(self):
        a = sp.job_ident({"task_id": "1", "subtask_name": "cube"})
        self.assertFalse(sp.same_job(None, a))
        self.assertFalse(sp.same_job(a, {}))
        self.assertTrue(sp.same_job(a, dict(a, task_id="0")))
        self.assertFalse(sp.same_job(a, dict(a, task_id="2")))
        self.assertFalse(sp.same_job(a, dict(a, name="other")))


class UsageTrackTest(unittest.TestCase):
    def track(self, state, store=None, has_state=True, source="spoolman", mode="auto"):
        store = store or {"active": {}, "last": {}, "prints": [], "done": []}
        with mock.patch.object(sp, "source", return_value=source), mock.patch.object(sp, "usage_mode", return_value=mode), \
             mock.patch.object(sp, "usage_load", return_value=store), mock.patch.object(sp, "take_plan", return_value=None):
            return sp.usage_track("p1", state, has_state)

    def state(self, gcode, pct=0, name="cube", **extra):
        return {"name": "X1", "link": {"kind": "bambu"}, "units": {}, "ext": {},
                "job": {"gcode_state": gcode, "mc_percent": pct, "subtask_name": name}, **extra}

    def test_nothing_without_a_state_or_source(self):
        self.assertEqual(self.track({"job": {}}), [])
        self.assertEqual(self.track(self.state("RUNNING"), source="bambu"), [])
        self.assertEqual(self.track(self.state("RUNNING"), mode="off"), [])
        self.assertEqual(self.track(dict(self.state("RUNNING"), link=None)), [])

    def test_saved_run_without_file_is_fetched_and_a_different_job_ends(self):
        run = {"id": "r", "job": sp.job_ident({"subtask_name": "old"}), "pct": 40, "file": None, "trays": []}
        events = self.track(self.state("RUNNING", 10), {"active": {"p1": run}, "last": {}, "prints": [], "done": []})
        kinds = [e[0] for e in events]
        self.assertEqual(kinds[:2], ["fetch", "end"])
        self.assertEqual(events[1][2]["result"], "unknown")
        self.assertIn("start", kinds)

    def test_missed_finish_while_away(self):
        last = sp.job_ident({"subtask_name": "before"})
        events = self.track(self.state("FINISH", 100), {"active": {}, "last": {"p1": last}, "prints": [], "done": []})
        self.assertEqual([e[0] for e in events], ["missed"], "its last print is noted by _missed, after its check")
        self.assertEqual(events[0][2]["result"], "finished")

    def test_live_steps_and_unknown_states(self):
        state = self.state("PREPARE", 0)
        self.track(state)
        state["job"] = dict(state["job"], gcode_state="RUNNING", mc_percent="7")
        self.assertEqual([e[0] for e in self.track(state)], ["save"])
        self.assertEqual(self.track(state), [])   # same 5% step
        state["job"] = dict(state["job"], gcode_state="SLICING")
        self.assertEqual(self.track(state), [])
        state["job"] = dict(state["job"], gcode_state="FAILED", mc_percent=None)
        end = self.track(state)
        self.assertEqual(end[0][2]["result"], "cancelled")
        self.assertEqual(end[0][2]["pct"], 7)

    def test_mid_print_join_is_late(self):
        state = self.state("RUNNING", 50, loaded=True)
        self.assertEqual(self.track(state, has_state=False), [("last", "p1", sp.job_ident(state["job"]))])
        state = self.state("RUNNING", 50)
        start = self.track(state)
        self.assertTrue(start[0][2]["late"])


class FtpsTest(unittest.TestCase):
    def test_connect_wraps_the_socket(self):
        raw, wrapped = mock.Mock(family=socket.AF_INET), mock.Mock()
        context = mock.Mock(wrap_socket=mock.Mock(return_value=wrapped))
        ftp = sp._Ftps(context=context)
        with mock.patch.object(sp.socket, "create_connection", return_value=raw) as create, \
             mock.patch.object(sp._Ftps, "getresp", return_value="220 hi"):
            self.assertEqual(ftp.connect("10.0.0.2", 990, 5), "220 hi")
        create.assert_called_once_with(("10.0.0.2", 990), timeout=5)
        context.wrap_socket.assert_called_once_with(raw, server_hostname="10.0.0.2")

    def test_data_connection_reuses_the_session(self):
        context = mock.Mock(wrap_socket=mock.Mock(return_value="tls"))
        ftp = sp._Ftps(context=context)
        ftp.host, ftp.sock, ftp._prot_p = "h", mock.Mock(session="S"), True
        with mock.patch.object(sp.ftplib.FTP, "ntransfercmd", return_value=("conn", 5)):
            self.assertEqual(ftp.ntransfercmd("RETR x"), ("tls", 5))
            ftp._prot_p = False
            self.assertEqual(ftp.ntransfercmd("RETR x"), ("conn", 5))
        context.wrap_socket.assert_called_once_with("conn", server_hostname="h", session="S")

    def pull(self, chunks, limit):
        ftp = sp._Ftps(context=mock.Mock())
        conn = mock.MagicMock()
        conn.__enter__.return_value.recv.side_effect = chunks + [b""]
        out = io.BytesIO()
        with mock.patch.object(ftp, "voidcmd"), mock.patch.object(ftp, "voidresp") as resp, \
             mock.patch.object(ftp, "transfercmd", return_value=conn):
            ftp.pull("RETR a", out, limit)
        resp.assert_called_once()
        return out.getvalue()

    def test_pull(self):
        self.assertEqual(self.pull([b"ab", b"cd"], 4), b"abcd")
        with self.assertRaises(ValueError):
            self.pull([b"ab", b"cde"], 4)

    def test_failed_login_or_prot_p_closes_the_socket(self):
        """A wrong access code (login) or a TLS failure (prot_p) must close the connection, not leave the
        socket open until garbage collection."""
        for step in ("login", "prot_p"):
            with self.subTest(step), mock.patch.object(sp._Ftps, "connect"), mock.patch.object(sp._Ftps, "login"), \
                 mock.patch.object(sp._Ftps, "prot_p"), mock.patch.object(sp._Ftps, "close") as close, \
                 mock.patch.object(sp._Ftps, step, side_effect=sp.ftplib.error_perm("530 Login incorrect")):
                with self.assertRaises(sp.ftplib.error_perm):
                    sp._ftp_open({"ip": "10.0.0.2", "code": "bad"}, "p")
                close.assert_called_once()

    def test_open_logs_in(self):
        with mock.patch.object(sp._Ftps, "connect") as connect, mock.patch.object(sp._Ftps, "login") as login, \
             mock.patch.object(sp._Ftps, "prot_p") as prot:
            sp._ftp_open({"ip": "10.0.0.2", "code": "1234"}, "p")
        connect.assert_called_once_with("10.0.0.2", sp.FTP_PORT, 15)
        login.assert_called_once_with("bblp", "1234")
        prot.assert_called_once()


class JobFileTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def fetch(self, ftp, job):
        with mock.patch.object(sp, "_ftp_open", return_value=ftp), mock.patch.object(sp, "DATA_DIR", Path(self.tmp.name) / "d"):
            return sp.fetch_job({}, job, "p")

    def test_job_names(self):
        self.assertEqual(sp.job_names({}), [])
        self.assertEqual(sp.job_names({"file": None, "name": None}), [])
        self.assertEqual(sp.job_names({"file": "/sdcard/A.GCODE.3MF", "name": "Würfel"}),
                         ["a.gcode.3mf", "würfel.gcode.3mf", "würfel.3mf"])
        self.assertEqual(sp.job_names({"file": "/x/a.gcode"}), [])

    def test_find_job_skips_failing_folders_and_lists_others(self):
        ftp = FakeFtp({"/cache/other.3mf": b"", "/model/Cube.3MF": b""}, fail=("/",))
        self.assertEqual(sp._find_job(ftp, {"name": "cube"}), "/model/Cube.3MF")
        self.assertIsNone(sp._find_job(ftp, {"name": "none"}))
        self.assertIsNone(sp._find_job(ftp, {}))

    def test_not_found(self):
        ftp = FakeFtp({})
        self.assertIsNone(self.fetch(ftp, {"name": "cube"}))
        self.assertTrue(ftp.closed)   # quit failed: closed instead

    def test_found_with_waste(self):
        gcode = "M83\nG1 E5\n;TYPE:Support\nG1 E5\n"
        data = _zip({"Metadata/slice_info.config": SLICE, "Metadata/plate_1.gcode": gcode})
        items = self.fetch(FakeFtp({"/cache/cube.gcode.3mf": data}), {"name": "cube", "file": "cube.gcode.3mf"})
        self.assertEqual((items[0]["ws"], items[0]["wp"]), (0.5, 0.0))
        self.assertEqual(list((Path(self.tmp.name) / "d").iterdir()), [])

    def test_huge_slice_info(self):
        class Info:
            file_size = 5 * 1024 * 1024
        data = _zip({"Metadata/slice_info.config": SLICE})
        with mock.patch.object(sp.zipfile.ZipFile, "getinfo", return_value=Info()):
            self.assertIsNone(self.fetch(FakeFtp({"/cube.3mf": data}), {"name": "cube"}))

    def test_corrupt_slice_info_is_no_file(self):
        """A job file damaged in transfer: the broken deflate stream raises zlib.error, which must not
        escape _try_fetch (it killed the fetch thread and the print's booking)."""
        data = _corrupt_deflate("Metadata/slice_info.config", SLICE.encode() * 50)
        with mock.patch.dict(sp._local, {"p": {"link": {"kind": "bambu"}}}), \
             mock.patch.object(sp, "_ftp_open", return_value=FakeFtp({"/cube.3mf": data})), \
             mock.patch.object(sp, "DATA_DIR", Path(self.tmp.name)):
            self.assertIsNone(sp._try_fetch("p", {"name": "cube"}))

    def test_corrupt_gcode_keeps_the_grams(self):
        data = _zip({"Metadata/slice_info.config": SLICE})
        with zipfile.ZipFile(io.BytesIO(data)) as box:
            items = sp.parse_slice(box.read("Metadata/slice_info.config"))
        bad = _corrupt_deflate("Metadata/plate_1.gcode", b"G1 E5\n" * 2000)
        with zipfile.ZipFile(io.BytesIO(bad)) as box:
            sp.add_waste(items, box, "")
        self.assertNotIn("ws", items[0])

    def test_try_fetch_routes(self):
        self.assertIsNone(sp._try_fetch("none", {}))
        with mock.patch.dict(sp._local, {"n": {"link": {"kind": "octoprint"}}, "m": {"link": {"kind": "moonraker"}},
                                          "b": {"link": {"kind": "bambu"}}}), \
             mock.patch.object(sp, "net_fetch_job", return_value=["n"]), mock.patch.object(sp, "moon_fetch_job", return_value=["m"]), \
             mock.patch.object(sp, "fetch_job", side_effect=sp.ET.ParseError("bad xml")):
            self.assertEqual(sp._try_fetch("n", {}), ["n"])
            self.assertEqual(sp._try_fetch("m", {}), ["m"])
            self.assertIsNone(sp._try_fetch("b", {}))

    def test_refused_key_or_cut_off_download_is_no_file(self):
        """A PrusaLink/OctoPrint key changed mid-print (NetAuthError) or a download that broke off
        (IncompleteRead) must not escape _try_fetch: it ended the fetch thread and the print's booking."""
        errors = (sp.NetAuthError("the printer refused the API key"), http.client.IncompleteRead(b"x", 10))
        with mock.patch.dict(sp._local, {"n": {"link": {"kind": "octoprint"}}}):
            for exc in errors:
                with self.subTest(type(exc).__name__), mock.patch.object(sp, "net_fetch_job", side_effect=exc):
                    self.assertIsNone(sp._try_fetch("n", {}))

    def test_link_kind(self):
        with mock.patch.dict(sp._local, {"x": {"link": None}}):
            self.assertEqual(sp._link_kind("x"), "bambu")
            self.assertEqual(sp._link_kind("auto-1"), "moonraker")


class ParseSliceTest(unittest.TestCase):
    def test_garbage_xml_raises_parse_error(self):
        for data in (b"", b"<config", b"\xff\xfe garbage"):
            with self.assertRaises(sp.ET.ParseError):
                sp.parse_slice(data)

    def test_rows_and_plates(self):
        xml = ('<config><plate><metadata key="index" value="1"/>'
               '<filament id="1" used_g="nan"/><filament id="2" used_g="inf"/><filament id="x" used_g="5"/>'
               '<filament id="3" used_g="abc"/><filament id="-1" used_g="5"/><filament id="4" used_g="1.234"/></plate>'
               '<plate><metadata key="index" value="2"/><filament id="1" used_g="7"/></plate>'
               '<plate><filament id="1" used_g="0"/></plate></config>')
        self.assertIsNone(sp.parse_slice(xml))                      # two plates, no hint
        self.assertEqual(sp.parse_slice(xml, "/plate_2.gcode")[0]["grams"], 7.0)
        self.assertIsNone(sp.parse_slice(xml, "plate_9.gcode"))
        one = sp.parse_slice('<config><plate><filament id="4" used_g="1.234" color="garbage" type="é"/></plate></config>')
        self.assertEqual(one, [{"n": 4, "grams": 1.23, "preset": "", "colour": "", "material": "é"}])

    def test_plate_gcode(self):
        with zipfile.ZipFile(io.BytesIO(_zip({"Metadata/plate_1.gcode": "", "Metadata/plate_2.gcode": ""}))) as box:
            self.assertEqual(sp._plate_gcode(box, "plate_2"), "Metadata/plate_2.gcode")
            self.assertIsNone(sp._plate_gcode(box, ""))
            sp.add_waste([], box, "")   # nothing to pick: nothing read


class ParseWasteTest(unittest.TestCase):
    def test_absolute_extrusion_tools_and_garbage(self):
        lines = ["M82", "G92 E0", "G1 E10", "G1 E8", "G1 E12", "T300", "T1", "G92 E0", "G1 X5", ";TYPE:Prime tower",
                 "G1 E4", b"\xff\xfe;garbage\n", "; FLUSH_START", "G1 E1 ; comment", "; FLUSH_END", "", "   ", "G2 E-1"]
        self.assertEqual(sp.parse_waste(lines), {1: (0.0, 0.0), 2: (0.0, 1.0)})

    def test_empty(self):
        self.assertEqual(sp.parse_waste([]), {})
        self.assertEqual(sp.parse_waste(["M83", "G1 E-5"]), {})


def _store(**data):
    return {"active": {}, "last": {}, "prints": [], "done": [], **data}


class StoreAndEventsTest(unittest.TestCase):
    def test_store_write_failure_is_logged(self):
        with mock.patch.object(sp, "usage_load", return_value=_store()), \
             mock.patch.object(sp, "usage_save", side_effect=OSError("full")), mock.patch.object(sp.log, "exception") as log:
            sp._store(lambda d: d["active"].__setitem__("p", 1))
        log.assert_called_once()

    def test_events(self):
        store = _store()
        with mock.patch.object(sp, "usage_load", return_value=store), mock.patch.object(sp, "usage_save"), \
             mock.patch.object(sp, "spawn") as spawn:
            sp.usage_event("start", "p", {"id": "r"})
            sp.usage_event("fetch", "p", {"id": "r"})
            sp.usage_event("last", "p", {"name": "x"})
            sp.usage_event("end", "p", {"id": "r"})
            sp.usage_event("missed", "p", {"job": {}})
            sp.usage_event("other", "p", {})
        self.assertEqual(store["active"]["p"], {"id": "r"})
        self.assertEqual(store["last"]["p"], {"name": "x"})
        self.assertEqual([c[0][0] for c in spawn.call_args_list], [sp._job_fetch, sp._job_fetch, sp._end, sp._missed])

    def test_job_fetch(self):
        run = {"id": "r", "job": {"name": "cube"}}
        store = _store(active={"p": {"id": "r"}})   # the run is saved while it lasts; the file is added to it
        with mock.patch.dict(sp._live, {"printers": {"p": {"run": run}}}), \
             mock.patch.object(sp, "_try_fetch", side_effect=[None, [{"n": 1}]]), mock.patch.object(sp.time, "sleep") as sleep, \
             mock.patch.object(sp, "usage_load", return_value=store), mock.patch.object(sp, "usage_save"):
            sp._job_fetch("p", "r")
            self.assertEqual(sleep.call_count, 1)
            self.assertEqual(store["active"]["p"]["file"], [{"n": 1}])
            sp._job_fetch("p", "other")   # a later print: nothing fetched

    def test_job_fetch_run_gone_meanwhile(self):
        live = {"printers": {"p": {"run": {"id": "r", "job": {}}}}}

        def fetch(*_):
            live["printers"]["p"]["run"] = None
            return [{"n": 1}]
        with mock.patch.dict(sp._live, live), mock.patch.object(sp, "_try_fetch", side_effect=fetch), \
             mock.patch.object(sp, "_store") as store:
            sp._job_fetch("p", "r")
        store.assert_not_called()

    def test_job_fetch_gives_up(self):
        with mock.patch.dict(sp._live, {"printers": {"p": {"run": {"id": "r", "job": {}}}}}), \
             mock.patch.object(sp, "_try_fetch", return_value=None), mock.patch.object(sp.time, "sleep") as sleep:
            sp._job_fetch("p", "r")
        self.assertEqual(sleep.call_count, sp.JOB_TRIES)

    def test_missed(self):
        info = {"job": sp.job_ident({"subtask_name": "cübe/1"}), "printer": "X1", "result": "finished", "pct": 100}
        run_id = "p-cbe1"
        with mock.patch.object(sp, "usage_load", return_value=_store(done=[run_id])), mock.patch.object(sp, "_try_fetch") as fetch:
            sp._missed("p", info)
        fetch.assert_not_called()
        with mock.patch.object(sp, "usage_load", return_value=_store()), mock.patch.object(sp, "_try_fetch", return_value=None), \
             mock.patch.object(sp, "usage_finish") as finish:
            sp._missed("p", info)
        finish.assert_not_called()
        with mock.patch.object(sp, "usage_load", return_value=_store()), \
             mock.patch.object(sp, "_try_fetch", return_value=[{"n": 1}]), mock.patch.dict(sp._live, {"printers": {}}), \
             mock.patch.object(sp, "usage_finish") as finish:
            sp._missed("p", info)
        run = finish.call_args[0][0]
        self.assertEqual((run["id"], run["name"], run["trays"], run["late"]), (run_id, "cübe/1", [], True))

    def test_end_drops_the_run(self):
        store = _store(active={"p": {"id": "r"}})
        with mock.patch.object(sp, "usage_finish"), mock.patch.object(sp, "usage_load", return_value=store), \
             mock.patch.object(sp, "usage_save"):
            sp._end("p", {"id": "r", "result": "unknown", "job": {"name": "x"}})
            self.assertEqual((store["active"], store["last"]), ({}, {}))
            store["active"]["p"] = {"id": "newer"}
            sp._end("p", {"id": "r", "result": "finished", "job": {"name": "x"}})
        self.assertEqual((store["active"], store["last"]), ({"p": {"id": "newer"}}, {"p": {"name": "x"}}))

    def test_orphan(self):
        with mock.patch.object(sp, "usage_load", return_value=_store()), mock.patch.object(sp, "usage_finish") as finish:
            sp.usage_orphan("p", "X1", False)
        finish.assert_not_called()
        store = _store(active={"p": {"id": "r", "pct": 30, "file": None, "plan": None}})
        with mock.patch.object(sp, "usage_load", return_value=store), mock.patch.object(sp, "usage_save"), \
             mock.patch.object(sp, "usage_finish") as finish, mock.patch.object(sp, "push_notice") as notice:
            sp.usage_orphan("p", "X1", False)
        notice.assert_called_once()
        self.assertEqual(finish.call_args[0][0]["result"], "unknown")
        self.assertEqual(store["active"], {})


SPOOL = {"id": 5, "filament": {"name": "PLA Basic", "material": "PLA", "vendor": {"name": "Bambu"}}}


class UsageFinishTest(unittest.TestCase):
    RUN = {"id": "r", "file": [{"n": 1, "grams": 10.0, "preset": "", "material": "PLA", "colour": "FF0000", "ws": 0.1}],
           "plan": None, "job": {}, "pct": 50, "result": "finished", "printer": "X1", "name": "x", "late": False,
           "trays": [{"key": 0, "spool_id": 5}]}

    def finish(self, run, store=None, save=None, mode="auto", url="http://sm", book=""):
        store = store if store is not None else _store()
        with mock.patch.object(sp, "usage_load", return_value=store), mock.patch.object(sp, "usage_save", side_effect=save), \
             mock.patch.object(sp, "current_origin", return_value=(url, 1)), mock.patch.object(sp, "plate_spools", return_value=[SPOOL]), \
             mock.patch.object(sp, "usage_mode", return_value=mode), \
             mock.patch.object(sp, "usage_book", return_value=book) as booked, mock.patch.object(sp, "hist_note") as noted:
            sp.usage_finish(run)
        return store, booked, noted

    def test_books_with_waste_and_label(self):
        store, booked, _ = self.finish(self.RUN, book="refused")
        row = store["prints"][0]["rows"][0]
        self.assertEqual((row["spool"], row["label"], row["ws"]), (5, "Bambu PLA Basic", 0.1))
        booked.assert_called_once()

    def test_done_or_unknown_use(self):
        store, booked, _ = self.finish(self.RUN, _store(done=["r"]))
        self.assertEqual(store["prints"], [])
        store, _, _ = self.finish({**self.RUN, "file": None, "job": None})
        # Use unknown: listed to book by hand, one slot with no grams (owner, SPL-009).
        self.assertEqual((store["done"], store["prints"][0]["src"], store["prints"][0]["rows"][0]["grams"]), (["r"], "none", None))

    def test_cancelled_at_zero_books_nothing(self):
        store, booked, _ = self.finish({**self.RUN, "result": "cancelled", "pct": 0}, url="")
        self.assertEqual((store["prints"], store["done"]), ([], ["r"]))
        booked.assert_not_called()

    def test_save_failure_books_nothing(self):
        _, booked, _ = self.finish(self.RUN, save=OSError("full"))
        booked.assert_not_called()

    def test_record_only(self):
        store, booked, noted = self.finish({**self.RUN, "record": True})
        self.assertEqual(store["done"], ["r"])
        self.assertEqual(noted.call_args[0][0]["rows"][0]["state"], "booked")
        booked.assert_not_called()
        store, _, noted = self.finish({**self.RUN, "record": True}, _store(done=["r"]))
        noted.assert_not_called()
        _, _, noted = self.finish({**self.RUN, "record": True}, save=OSError("full"))
        noted.assert_not_called()

    def test_record_twice_in_a_race(self):
        store = _store()
        entry = {"rows": [], "id": "r"}
        loads = iter([_store(), _store(done=["r"])])
        with mock.patch.object(sp, "usage_load", side_effect=lambda **_: next(loads)), mock.patch.object(sp, "usage_save") as save:
            sp._record({"id": "r", "result": "finished", "pct": 100}, entry, {})
            sp._record({"id": "r", "result": "finished", "pct": 100}, entry, {})
        self.assertEqual(save.call_count, 1)
        self.assertEqual(store["done"], [])

    def test_race_in_finish(self):
        loads = iter([_store(), _store(done=["r"])])
        with mock.patch.object(sp, "usage_load", side_effect=lambda **_: next(loads)), mock.patch.object(sp, "usage_save") as save, \
             mock.patch.object(sp, "current_origin", return_value=("", 1)):
            sp.usage_finish(self.RUN)
        save.assert_not_called()


class SpoolWordsTest(unittest.TestCase):
    def test_spool_word(self):
        self.assertEqual(sp.spool_word(5, SPOOL), "Bambu PLA Basic")
        self.assertEqual(sp.spool_word(5, {"filament": {"vendor": "junk", "material": "PETG"}}), "PETG")
        self.assertEqual(sp.spool_word(None, {"id": 9}), "(no name)")   # never its Spoolman id
        self.assertEqual(sp.spool_word(None, None), "(no name)")
        with mock.patch.dict(sp._spool_cache, {"spools": None}):
            self.assertEqual(sp.spool_word(7), "(no name)")
        self.assertEqual(sp._spool_label({"id": 3}), "Spool without a name")

    def test_spoolman_use(self):
        with mock.patch.object(sp, "spoolman_call") as call, mock.patch.dict(sp._spool_cache, {"time": 5.0}):
            sp.spoolman_use("4", 1.26)
            sp.spoolman_unuse(4, 1.26)
            self.assertEqual(sp._spool_cache["time"], float("-inf"))
        self.assertEqual([c[0] for c in call.call_args_list],
                         [("PUT", "spool/4/use", {"use_weight": 1.3}), ("PUT", "spool/4/use", {"use_weight": -1.3})])


def _http(code):
    return urllib.error.HTTPError("http://x", code, "x", {}, None)


class ErrorsTest(unittest.TestCase):
    def test_maybe_applied(self):
        self.assertFalse(sp.maybe_applied(sp.NotSent("no")))
        self.assertFalse(sp.maybe_applied(_http(404)))
        self.assertTrue(sp.maybe_applied(_http(502)))
        self.assertFalse(sp.maybe_applied(urllib.error.URLError(ConnectionRefusedError())))
        # SPL-054: a connection that never opened (machine off, no route) sent nothing, whatever the cause.
        with mock.patch("http.client.HTTPConnection.connect", side_effect=TimeoutError("timed out")), \
                self.assertRaises(urllib.error.URLError) as caught:
            sp.lan_urlopen(urllib.request.Request("http://192.0.2.1:7912/api/v1/spool/1/use", data=b"{}", method="PUT"))
        self.assertFalse(sp.maybe_applied(caught.exception))
        self.assertTrue(sp.maybe_applied(urllib.error.URLError(TimeoutError("read timed out"))))
        self.assertFalse(sp.maybe_applied(urllib.error.URLError(socket.gaierror())))
        self.assertTrue(sp.maybe_applied(urllib.error.URLError(TimeoutError())))
        self.assertTrue(sp.maybe_applied(ValueError()))

    def test_spoolman_error(self):
        self.assertIn("409", sp._spoolman_error(_http(409)))
        self.assertTrue(sp._spoolman_error(ConnectionResetError()))
        self.assertEqual(sp._spoolman_error(RuntimeError("Nope.")), "Nope.")
        self.assertEqual(sp._spoolman_error(KeyError("x")), "Spoolman didn't answer as expected.")


class U1BoundTest(unittest.TestCase):
    def test_bound(self):
        for location in (None, "", "Shelf", "T1", 5):
            self.assertFalse(sp.u1_bound(location), location)
        with mock.patch.object(sp, "_bound_here", return_value=1) as bound:
            self.assertTrue(sp.u1_bound("U1 t2 "))
        self.assertEqual(bound.call_args[0][2], 2)


if __name__ == "__main__":
    unittest.main()
