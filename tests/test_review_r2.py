"""Review round 2 (Neon and Astra, 2026-12-09) and the owner's decisions of that day: each test fails on the code before."""
import json
import ssl
import tempfile
import threading
import time
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_review_fixes import Settings

sp, orca = load()

URL = "http://store.invalid:7912"
LOST = urllib.error.URLError(TimeoutError("timed out"))
REFUSED = urllib.error.URLError(ConnectionRefusedError())


class Tmp(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def patch(self, target, name, value):
        patcher = mock.patch.object(target, name, value)
        patcher.start()
        self.addCleanup(patcher.stop)


def unreadable(path):
    """read_json_kept that can't read path (a Windows lock, a sandbox refusal); every other file reads as usual."""
    real = sp._filament_profiles.read_json_kept

    def read(p, *a, **k):
        if Path(p) == Path(path):
            raise PermissionError("locked")
        return real(p, *a, **k)
    return mock.patch.object(sp._filament_profiles, "read_json_kept", side_effect=read)


# --- a store that is there but can't be read is never written over with empty or default data ------------------


class SettingsReadFailsTest(Tmp):
    def setUp(self):
        super().setUp()
        self.patch(sp, "SETTINGS_FILE", self.root / "spooler_settings.json")
        self.addCleanup(sp._denied_reads.clear)
        sp.SETTINGS_FILE.write_text(json.dumps({"spoolman_url": URL, "low_stock_grams": 77}), encoding="utf-8")

    def test_update_refused_when_the_file_cant_be_read(self):
        before = sp.SETTINGS_FILE.read_text(encoding="utf-8")
        with unreadable(sp.SETTINGS_FILE):
            self.assertFalse(sp.update_settings({"book_usage": "auto"}))
            self.assertFalse(sp.update_settings({"book_usage": "auto"}), "a refusal remembered for the session stops it too")
        self.assertEqual(sp.SETTINGS_FILE.read_text(encoding="utf-8"), before)
        self.assertFalse(sp.SETTINGS_FILE.with_name("spooler_settings.json.bak").exists())

    def test_update_still_works(self):
        self.assertTrue(sp.update_settings({"book_usage": "auto"}))
        saved = json.loads(sp.SETTINGS_FILE.read_text(encoding="utf-8"))
        self.assertEqual((saved["spoolman_url"], saved["low_stock_grams"], saved["book_usage"]), (URL, 77, "auto"))
        sp.SETTINGS_FILE.unlink()   # no file yet: the first save makes one
        self.patch(sp, "OLD_SETTINGS", self.root / "none.json")
        self.assertTrue(sp.update_settings({"book_usage": "ask"}))


class HistoryReadFailsTest(Tmp):
    def check_unreadable_history(self, filename):
        self.patch(sp, "HISTORY_FILE", self.root / "history.json")
        old = [{"id": "old", "time": 1.0, "rows": [{"spool": 1, "grams": 5.0}]}]
        path = self.root / filename
        before = json.dumps(old).encode()
        path.write_bytes(before)
        entry = {"id": "new", "rows": [{"spool": 2, "grams": 3.0, "state": "booked"}]}
        # The history decoder reads the primary and mirror separately. Deny just the real read.
        original = Path.open

        def locked(file, mode="r", *args, **kwargs):
            if file == path and "r" in mode:
                raise PermissionError("locked")
            return original(file, mode, *args, **kwargs)

        with mock.patch.object(Path, "open", locked):
            self.assertEqual(sp.hist_load(), [])   # a reader: empty
            with self.assertRaisesRegex(PermissionError, "locked"):
                sp.hist_note(entry, {})
        self.assertEqual(path.read_bytes(), before)

    def test_note_keeps_the_history(self):
        self.check_unreadable_history("history.json")
        self.assertFalse((self.root / "history.json.bak").exists())

    def test_note_keeps_the_only_remaining_backup(self):
        self.check_unreadable_history("history.json.bak")
        self.assertFalse(sp.HISTORY_FILE.exists())


class CodesReadFailsTest(Tmp):
    def test_saving_a_code_keeps_the_others(self):
        self.patch(sp, "CODES_FILE", self.root / "printer_codes.json")
        sp.CODES_FILE.write_text(json.dumps({"spoolman:a": "11111111"}), encoding="utf-8")
        before = sp.CODES_FILE.read_text(encoding="utf-8")
        printers = [{"id": "a", "ip": "printer-a.invalid"}, {"id": "b", "ip": "printer-b.invalid"}]
        with mock.patch.object(sp._printers, "printers_cfg", return_value=printers), \
                mock.patch.object(sp._sources, "source", return_value="spoolman"), unreadable(sp.CODES_FILE):
            sp.save_printer_code("b", "22222222")
            sp.prune_codes()
        self.assertEqual(sp.CODES_FILE.read_text(encoding="utf-8"), before)

    def test_prune_keeps_codes_when_the_settings_cant_be_read(self):
        self.patch(sp, "CODES_FILE", self.root / "printer_codes.json")
        self.patch(sp, "SETTINGS_FILE", self.root / "spooler_settings.json")
        self.addCleanup(sp._denied_reads.clear)
        sp.SETTINGS_FILE.write_text(json.dumps({"printers": {"spoolman": [{"id": "a", "ip": "printer-a.invalid"}]}}), encoding="utf-8")
        sp.CODES_FILE.write_text(json.dumps({"spoolman:a": "11111111"}), encoding="utf-8")
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), unreadable(sp.SETTINGS_FILE):
            sp.prune_codes()   # the saved printers unknown: no code is taken for a removed printer's
        self.assertEqual(json.loads(sp.CODES_FILE.read_text(encoding="utf-8")), {"spoolman:a": "11111111"})


# --- a print whose end couldn't be saved is finished again, not lost to the next print -------------------------


class EndRetriedTest(unittest.TestCase):
    def test_end_tries_again_until_saved(self):
        run = {"id": "r-1", "result": "finished", "job": {"name": "cube"}}
        stored = []
        with mock.patch.object(sp, "usage_finish", side_effect=[False, False, None]) as finish, \
                mock.patch.object(sp._rfid.time, "sleep") as slept, mock.patch.object(sp._rfid, "_store", stored.append):
            sp._end("p1", run)
        self.assertEqual(finish.call_count, 3)
        self.assertEqual(slept.call_count, 2)
        self.assertEqual(len(stored), 1, "dropped from active once finished")

    def test_job_file_read_once_for_every_try(self):
        with mock.patch.object(sp, "usage_finish", side_effect=[False, None]) as finish, \
                mock.patch.object(sp._rfid, "_try_fetch", return_value=[{"n": 1}]) as fetched, \
                mock.patch.object(sp._rfid.time, "sleep"), mock.patch.object(sp._rfid, "_store"):
            sp._end("p1", {"id": "r-1", "result": "finished", "job": {"name": "cube"}})
        fetched.assert_called_once()
        self.assertEqual(finish.call_args.args[0]["file"], [{"n": 1}])

    def test_end_gives_up_after_its_tries(self):
        with mock.patch.object(sp, "usage_finish", return_value=False) as finish, \
                mock.patch.object(sp._rfid.time, "sleep"), mock.patch.object(sp._rfid, "_store") as store:
            sp._end("p1", {"id": "r-1", "result": "finished", "job": {}})
        self.assertEqual(finish.call_count, sp._rfid.END_TRIES)
        store.assert_not_called()


# --- every owed booking is kept; the page gets a bounded list ---------------------------------------------------


class OwedNeverDroppedTest(unittest.TestCase):
    def test_106th_owed_print_is_kept(self):
        owed = [{"id": f"o{i}", "state": "pending" if i % 2 else "unknown", "rows": []} for i in range(200)]
        self.assertEqual(len(sp.keep_prints(owed)), 200)

    def test_page_list_is_bounded(self):
        many = [{"id": f"o{i}", "state": "pending", "rows": []} for i in range(300)]
        with mock.patch.object(sp, "usage_load", return_value={"prints": many}), \
                mock.patch.object(sp._sources, "source", return_value="spoolman"):
            out = sp.usage_state()
        self.assertEqual(len(out["prints"]), sp.USAGE_PRINTS + sp.USAGE_OWED_MAX)


# --- the live lock is never held while waiting for a booking ----------------------------------------------------


class TrackNeverWaitsTest(unittest.TestCase):
    def test_usage_track_does_not_wait_for_a_booking(self):
        state = {"name": "X1", "link": "p1", "job": {"gcode_state": "RUNNING", "mc_percent": 1, "subtask_name": "cube"}}
        held, release = threading.Event(), threading.Event()

        def booking():
            with sp._usage_lock.thread:
                held.set()
                release.wait(5)
        worker = threading.Thread(target=booking)
        worker.start()
        held.wait(5)
        try:
            with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                    mock.patch.object(sp._netprinters, "usage_mode", return_value="ask"):
                start = time.monotonic()
                out = []
                done = threading.Thread(target=lambda: out.append(sp.usage_track("p1", state, True)))
                done.start()
                done.join(2)
                self.assertFalse(done.is_alive(), "usage_track waited for the booking's lock")
                self.assertLess(time.monotonic() - start, 2)
                self.assertEqual(out, [[]])
                self.assertFalse(state.get("loaded"), "loaded on a later report, once the booking is done")
                done = threading.Thread(target=sp._netprinters.take_plan, args=("p1",))
                done.start()
                done.join(2)
                self.assertFalse(done.is_alive(), "take_plan waited for the booking's lock")
        finally:
            release.set()
            worker.join(5)


# --- Add spool and a batch Add: an answer lost after Spoolman may have created it says so -----------------------


class CreateMaybeAppliedTest(unittest.TestCase):
    def setUp(self):
        for p in (mock.patch.object(sp, "get_settings", Settings(URL)), mock.patch.object(sp, "stale_list", return_value=False)):
            p.start()
            self.addCleanup(p.stop)

    def server(self, fail_on):
        def call(method, path, body=None):
            if method == "GET":
                return []
            if path == fail_on:
                raise LOST
            return {"id": 21}
        return call

    def test_create_timeout(self):
        with mock.patch.object(sp, "spoolman_call", side_effect=self.server("spool")):
            out = sp.spool_action({"action": "create", "filament_id": 9, "spool": {}})
        self.assertFalse(out["ok"])
        self.assertIn("before you try again", out["text"])

    def test_create_timeout_after_a_new_filament(self):
        with mock.patch.object(sp, "spoolman_call", side_effect=self.server("spool")):
            out = sp.spool_action({"action": "create", "spool": {}, "filament": {"density": 1.2, "diameter": 1.75}})
        self.assertNotIn("refused", out["text"])
        self.assertIn("may have added the spool anyway", out["text"])
        self.assertEqual(out["filament"], 21)

    def test_batch_add_timeout_after_some(self):
        calls = []

        def call(method, path, body=None):
            calls.append(path)
            if len(calls) == 2:
                raise LOST
            return {"id": 30 + len(calls)}
        with mock.patch.object(sp, "spoolman_call", side_effect=call):
            out = sp.spool_action({"action": "add", "id": 3, "filament": 5, "count": 3})
        self.assertNotIn("refused", out["text"])
        self.assertIn("may have added the next one anyway", out["text"])

    def test_new_texts_translated(self):
        for text in (sp._editor.CREATE_MAYBE, sp._editor.ADD_MAYBE):
            self.assertIn(text, sp._i18n._TEXT_ROWS)
            self.assertEqual(len(sp._i18n._TEXT_ROWS[text]), len(sp._i18n._TEXT_LANGS))


# --- a spool picked by hand keeps its name; a resolved booking keeps its cost -----------------------------------


class PickedRowTest(Tmp):
    SPOOL = {"id": 4, "price": 20.0, "initial_weight": 1000, "filament": {"name": "Galaxy", "material": "PLA",
                                                                          "vendor": {"name": "Acme"}}}

    def setUp(self):
        super().setUp()
        self.patch(sp, "USAGE_FILE", self.root / "usage.json")
        self.patch(sp, "HISTORY_FILE", self.root / "history.json")
        self.patch(sp, "get_settings", Settings(URL))

    def save(self, rows):
        sp.USAGE_FILE.write_text(json.dumps({"prints": [{"id": "p-1", "state": "pending", "origin": URL, "time": 1.0,
                                                          "name": "cube", "rows": rows}]}), encoding="utf-8")

    def row(self):
        return sp.usage_load()["prints"][0]["rows"][0]

    def blank(self):
        return {"slot": 1, "state": "open", "spool": None, "grams": 10.0, "label": "", "error": ""}

    def test_refused_pick_is_undone(self):
        self.save([self.blank()])
        with mock.patch.object(sp, "plate_spools", return_value=[self.SPOOL]), mock.patch.object(sp, "spoolman_use", side_effect=REFUSED):
            sp.usage_book("p-1", [{"slot": 1, "spool": 4, "grams": 10.0}])
        row = self.row()
        self.assertEqual((row["state"], row["spool"], row["label"]), ("open", None, ""), "the picker comes back")
        self.assertTrue(row["error"])

    def test_lost_answer_keeps_the_name(self):
        self.save([self.blank()])
        with mock.patch.object(sp, "plate_spools", return_value=[self.SPOOL]), mock.patch.object(sp, "spoolman_use", side_effect=LOST):
            sp.usage_book("p-1", [{"slot": 1, "spool": 4, "grams": 10.0}])
        row = self.row()
        self.assertEqual((row["state"], row["spool"]), ("unknown", 4))
        self.assertEqual(row["label"], "Acme Galaxy")

    def test_resolved_booking_keeps_its_cost(self):
        self.save([dict(self.blank(), state="unknown", spool=4, label="Acme Galaxy", op="book")])
        with mock.patch.dict(sp._core._spool_cache, {"url": URL, "spools": [self.SPOOL]}):
            sp.usage_resolve("p-1", 1, "applied")
        hist = json.loads(sp.HISTORY_FILE.read_text(encoding="utf-8"))
        self.assertEqual(hist[0]["rows"][0]["cost"], 0.2)


# --- plugin unload: no link is started after it, and none races it ---------------------------------------------


class UnloadStopsLinksTest(unittest.TestCase):
    def test_no_link_starts_after_stop_workers(self):
        printers = [{"id": "x", "ip": "printer.invalid", "serial": "S", "name": "X1"}]
        self.addCleanup(sp.resume_workers)
        with mock.patch.object(sp._printers, "printers_cfg", return_value=printers), \
                mock.patch.object(sp, "read_codes", return_value={"spoolman:x": "12345678"}), \
                mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp.threading, "Thread") as thread:
            sp.stop_workers()
            sp._local_sync()
        thread.assert_not_called()
        self.assertEqual(sp._local, {})
        self.assertFalse(sp._live["keep"])


# --- PrusaLink and OctoPrint: their address is asked for on the UI thread when saved -------------------------------


class NetOriginAskedTest(unittest.TestCase):
    def test_new_net_printer_address_asked_once(self):
        printers = [{"id": "n1", "type": "prusalink", "ip": "prusa.invalid"}, {"id": "b1", "type": "bambu", "ip": "bambu.invalid"}]
        sp._printers._asked.clear()
        with mock.patch.object(sp._printers, "printers_cfg", return_value=printers), \
                mock.patch.object(sp._core, "ask_origin", return_value=True) as asked:
            sp._printers.ask_net_origins()
            sp._printers.ask_net_origins()
        asked.assert_called_once_with("http://prusa.invalid")

    def test_settings_window_asks_after_saving(self):
        window = sp.SpoolerWindow()
        with mock.patch.object(sp._printers, "save_printers") as save:
            window.on_message({"type": "printers", "printers": []})
        save.assert_called_once_with([], ask=True, stale=False, origin=mock.ANY)   # asked inside, before the link starts (review r3)


# --- Bambu MQTT and FTPS, Anycubic MQTT: the printer's certificate is trusted on first use --------------------------


def tls(der):
    sock = mock.Mock(spec=ssl.SSLSocket)
    sock.getpeercert.return_value = der
    return sock


class TrustOnFirstUseTest(Tmp):
    def setUp(self):
        super().setUp()
        self.patch(sp, "PINS_FILE", self.root / "printer_pins.json")

    def test_first_pins_later_must_match(self):
        sp.check_pin("p1", 8883, tls(b"cert-a"))
        sp.check_pin("p1", 8883, tls(b"cert-a"))
        with self.assertRaises(sp.CertChanged) as caught:
            sp.check_pin("p1", 8883, tls(b"cert-b"))
        self.assertIn("certificate", str(caught.exception))
        sp.check_pin("p1", 990, tls(b"cert-b"))   # each port its own pin
        sp.check_pin("p2", 8883, tls(b"cert-b"))  # each printer its own pin
        saved = json.loads(sp.PINS_FILE.read_text(encoding="utf-8"))
        self.assertEqual(len(saved["p1"]["8883"]), 64, "a SHA-256, in hex")

    def test_replaced_printer_trusts_the_new_certificate(self):
        sp.check_pin("p1", 8883, tls(b"cert-a"))
        sp.check_pin("p1", 990, tls(b"cert-a"))
        sp.check_pin("p2", 8883, tls(b"cert-z"))
        sp.forget_pin("p1")
        sp.check_pin("p1", 8883, tls(b"cert-b"))
        with self.assertRaises(sp.CertChanged):
            sp.check_pin("p2", 8883, tls(b"cert-b"))

    def test_unreadable_pins_refuse(self):
        sp.check_pin("p1", 8883, tls(b"cert-a"))
        with unreadable(sp.PINS_FILE), self.assertRaises(OSError):
            sp.check_pin("p1", 8883, tls(b"cert-b"))

    def test_unwritable_pins_trust_for_the_session(self):
        self.addCleanup(sp._live_updates._session_pins.clear)
        with mock.patch.object(sp._filament_profiles, "_write_json", side_effect=OSError("read-only")):
            sp.check_pin("p1", 8883, tls(b"cert-a"))
            sp.check_pin("p1", 8883, tls(b"cert-a"))
            with self.assertRaises(sp.CertChanged):
                sp.check_pin("p1", 8883, tls(b"cert-b"))
        sp.forget_pin("p1")
        sp.check_pin("p1", 8883, tls(b"cert-b"))

    def test_refresh_tries_a_refused_link_again(self):
        sp._live["links"]["p9"] = "cert"
        self.addCleanup(lambda: sp._live["links"].pop("p9", None))
        sp.recheck_links()
        self.assertNotIn("p9", sp._live["links"])

    def test_resumed_ftps_data_channel_not_checked_again(self):
        ftp = sp._Ftps.__new__(sp._Ftps)
        ftp.pin, ftp.host, ftp._prot_p = "bx", "printer.invalid", True
        conn = tls(None)
        conn.session_reused = True
        ftp.sock = mock.Mock(session=object())
        ftp.context = mock.Mock(wrap_socket=mock.Mock(return_value=conn))
        with mock.patch.object(sp._rfid.ftplib.FTP, "ntransfercmd", return_value=(mock.Mock(), 5)):
            self.assertEqual(ftp.ntransfercmd("RETR x"), (conn, 5))
        conn.session_reused = False
        with mock.patch.object(sp._rfid.ftplib.FTP, "ntransfercmd", return_value=(mock.Mock(), 5)), self.assertRaises(sp.CertChanged):
            ftp.ntransfercmd("RETR x")

    def test_no_certificate_refused(self):
        with self.assertRaises(sp.CertChanged):
            sp.check_pin("p1", 8883, tls(None))

    def test_bambu_link_checks_before_sending_the_code(self):
        sent = []
        wrapped = tls(b"cert-b")
        wrapped.__enter__ = lambda self: self
        wrapped.__exit__ = lambda self, *a: None
        sp.check_pin("bx", sp.LOCAL_PORT, tls(b"cert-a"))
        context = mock.Mock(wrap_socket=mock.Mock(return_value=wrapped))
        with mock.patch.object(sp.socket, "create_connection", return_value=mock.MagicMock()), \
                mock.patch.object(sp.ssl, "create_default_context", return_value=context), \
                mock.patch.object(sp, "_mqtt_run", lambda *a, **k: sent.append(a)), self.assertRaises(sp.CertChanged):
            sp._local_session("bx", {"ip": "printer.invalid", "serial": "S", "code": "12345678", "name": "X1"}, threading.Event())
        self.assertEqual(sent, [], "the access code never went out")

    def test_bambu_link_stops_on_a_changed_certificate(self):
        self.addCleanup(lambda: sp._live["links"].pop("bx", None))
        with mock.patch.object(sp, "_local_session", side_effect=sp.CertChanged("changed")), \
                mock.patch.object(sp, "_live_active", return_value=True):
            sp._local_run("bx", {"ip": "printer.invalid"}, threading.Event())
        self.assertEqual(sp._live["links"]["bx"], "cert")

    def test_ftps_checks_before_login(self):
        sp.check_pin("bx", sp.FTP_PORT, tls(b"cert-a"))
        logins = []

        class Ftp:
            def __init__(self, **kw):
                self.sock = None

            def connect(self, host, port, timeout):
                self.sock = tls(b"cert-b")

            def login(self, user, code):
                logins.append(code)

            def close(self):
                pass
        with mock.patch.object(sp, "_Ftps", Ftp), self.assertRaises(sp.CertChanged):
            sp._ftp_open({"ip": "printer.invalid", "code": "12345678"}, "bx")
        self.assertEqual(logins, [])

    def test_anycubic_link_stops_on_a_changed_certificate(self):
        self.addCleanup(lambda: sp._live["links"].pop("ac", None))
        stop = threading.Event()
        with mock.patch.object(sp, "printer_kind", return_value="anycubic"), \
                mock.patch.object(sp._peers, "kobra_holds", return_value=None), \
                mock.patch.object(sp, "_kx_session", side_effect=sp.CertChanged("changed")), \
                mock.patch.object(sp, "_live_active", return_value=True), mock.patch.object(sp._moonraker, "moon_found"):
            sp._moon_run("ac", {"ip": "anycubic.invalid", "name": "Kobra"}, stop)
        self.assertEqual(sp._live["links"]["ac"], "cert")

    def test_anycubic_session_checks_the_pin(self):
        sp.check_pin("ac", sp.KX_MQTT_PORT, tls(b"cert-a"))
        sock = tls(b"cert-b")
        sock.__enter__ = lambda self: self
        sock.__exit__ = lambda self, *a: None
        bundle = {"modelId": "20025", "deviceId": "dev1", "devicecrt": "C", "devicepk": "K"}
        with mock.patch.object(sp, "kx_credentials", return_value=bundle), mock.patch.object(sp, "_kx_socket", return_value=sock), \
                mock.patch.object(sp, "get_settings", Settings(URL)), self.assertRaises(sp.CertChanged):
            sp._kx_session("ac", {"ip": "anycubic.invalid", "name": "Kobra"}, threading.Event())
        sock.sendall.assert_not_called()

    def test_trust_action_resets_and_reconnects(self):
        sp.check_pin("p1", 8883, tls(b"cert-a"))
        sp._live["links"]["p1"] = "cert"
        self.addCleanup(lambda: sp._live["links"].pop("p1", None))
        with mock.patch.object(sp, "_local_sync") as synced:
            sp.trust_printer("p1")
        self.assertNotIn("p1", sp._live["links"])
        synced.assert_called_once()
        sp.check_pin("p1", 8883, tls(b"cert-b"))

    def test_page_message_runs_the_trust_action(self):
        window = sp.SpoolerWindow()
        with mock.patch.object(sp._live_updates, "trust_printer") as trust, \
                mock.patch.object(sp._printers, "live_message", return_value={"type": "live"}):
            window.on_message({"type": "printer_trust", "id": "p1"})
        trust.assert_called_once_with("p1")

    def test_a_link_waiting_for_trust_is_not_restarted(self):
        dead = mock.Mock(is_alive=lambda: False)
        link = {"ip": "printer.invalid", "serial": "S", "code": "12345678", "name": "X1"}
        sp._local["x"] = {"link": link, "stop": threading.Event(), "thread": dead}
        sp._live["links"]["x"] = "cert"
        self.addCleanup(lambda: (sp._local.pop("x", None), sp._live["links"].pop("x", None)))
        with mock.patch.object(sp._printers, "printers_cfg", return_value=[{"id": "x", "ip": "printer.invalid", "serial": "S", "name": "X1"}]), \
                mock.patch.object(sp, "read_codes", return_value={"spoolman:x": "12345678"}), \
                mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp.threading, "Thread") as thread:
            sp._local_sync()
        thread.assert_not_called()

    def _waiting(self, state):
        dead = mock.Mock(is_alive=lambda: False)
        link = {"ip": "printer.invalid", "serial": "S", "code": "12345678", "name": "X1"}
        sp._local["x"] = {"link": link, "stop": threading.Event(), "thread": dead}
        sp._live["links"]["x"] = state
        self.addCleanup(lambda: (sp._local.pop("x", None), sp._live["links"].pop("x", None)))
        return mock.patch.object(sp._printers, "printers_cfg", return_value=[{"id": "x", "ip": "printer.invalid", "serial": "S", "name": "X1"}])

    def test_refresh_tries_a_refused_code_or_serial_once_more(self):
        """SPL-041: Refresh asks again a printer that refused its code or serial (the cause may have been the printer)."""
        for state in ("auth", "serial"):
            with self._waiting(state), mock.patch.object(sp, "read_codes", return_value={"spoolman:x": "12345678"}), \
                    mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                    mock.patch.object(sp.threading, "Thread") as thread:
                sp._local_sync()
                thread.assert_not_called()
                sp.recheck_links()
                sp._local_sync()
                thread.assert_called_once()

    def test_an_unreadable_codes_file_stops_no_link(self):
        """SPL-040: a refused read of printer_codes.json leaves every link as it is."""
        alive = mock.Mock(is_alive=lambda: True)
        stop = threading.Event()
        link = {"ip": "printer.invalid", "serial": "S", "code": "12345678", "name": "X1"}
        sp._local["x"] = {"link": link, "stop": stop, "thread": alive}
        self.addCleanup(lambda: sp._local.pop("x", None))
        real = sp._filament_profiles.read_json_kept

        def refused(path, *a, **k):
            if path == sp.CODES_FILE:
                raise PermissionError(32, "sharing violation")
            return real(path, *a, **k)
        with mock.patch.object(sp._printers, "printers_cfg", return_value=[{"id": "x", "ip": "printer.invalid", "serial": "S", "name": "X1"}]), \
                mock.patch.object(sp._filament_profiles, "read_json_kept", refused):
            sp._local_sync()
        self.assertFalse(stop.is_set())
        self.assertIn("x", sp._local)

    def test_a_printer_that_stays_off_is_logged_once(self):
        """SPL-042"""
        stop = threading.Event()
        calls = []

        def session(*a):
            calls.append(1)
            if len(calls) >= 3:
                stop.set()
            raise OSError("No route to host")
        sp._core._reported.pop("Live link to printer off", None)
        with mock.patch.object(sp._live_updates, "_local_session", session), \
                mock.patch.object(sp._live_updates, "_live_active", return_value=True), \
                mock.patch.object(sp._live_updates, "LIVE_RETRY", (0, 0)), self.assertLogs(sp.log, "WARNING") as logs:
            sp._live_updates._local_run("off", {"name": "X"}, stop)
        self.assertEqual(len([r for r in logs.output if "Live link to printer off" in r]), 1)


# --- foundation 5.25.0: the guide's companion links open in the system browser, through Spooler's own opener -------------


class GuideLinksTest(unittest.TestCase):
    def test_guide_opens_links_with_spoolers_browser_command(self):
        self.assertNotIn('target="_blank"', sp._wizard.html_for({"steps": []}))
        with mock.patch.object(sp._plate_check, "open_url", return_value=True) as opened:
            w = sp._guide._make()
            w.open_url(sp._wizard.LISTING + "abc")
        opened.assert_called_once_with(sp._wizard.LISTING + "abc", notify=False)

    def test_unopened_link_is_reported(self):
        with mock.patch.object(sp._plate_check, "open_url", return_value=False):
            with self.assertRaises(OSError):
                sp._guide._make().open_url(sp._wizard.LISTING + "abc")


# --- Open in Spoolman: the plain address, the browser asks for the login --------------------------------------------


class OpenPlainAddressTest(unittest.TestCase):
    def test_open_in_spoolman_has_no_password(self):
        with mock.patch.object(sp, "get_settings", Settings("http://alice:s3cret@store.invalid:7912")), \
                mock.patch.object(sp._plate_check, "open_url", return_value=True) as opened:
            out = sp._spool_write("open", 3, {})
        self.assertTrue(out["ok"])
        self.assertEqual(opened.call_args.args[0], "http://store.invalid:7912/spool/show/3")

    def test_open_url_never_launches_a_password(self):
        with mock.patch.object(sp._plate_check.webbrowser, "open", return_value=True) as browser, \
                mock.patch.object(sp._plate_check.sys, "platform", "linux"):
            sp.open_url("http://alice:s3cret@store.invalid:7912/spool/show/1")
        browser.assert_called_once_with("http://store.invalid:7912/spool/show/1")


if __name__ == "__main__":
    unittest.main()
