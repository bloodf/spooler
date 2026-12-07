"""Neon review findings left after 0.39.27: each test fails on 0.39.28."""
import json
import socket
import ssl
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.request
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_review_fixes import Settings

sp, orca = load()


class Files(unittest.TestCase):
    """usage.json and history.json in a temp folder."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        for patcher in (mock.patch.object(sp, "USAGE_FILE", root / "usage.json"),
                        mock.patch.object(sp, "HISTORY_FILE", root / "history.json"),
                        mock.patch.object(sp, "get_settings", Settings("http://user:secret@store.invalid:7912"))):
            patcher.start()
            self.addCleanup(patcher.stop)
        self.addCleanup(self.tmp.cleanup)


# --- #2: a redirect takes credentials only to the same scheme, host and port --------------------------------------


class RedirectTest(unittest.TestCase):
    def test_same_place(self):
        self.assertTrue(sp.same_place("http://printer.invalid/a", "http://printer.invalid:80/b"))
        self.assertTrue(sp.same_place("https://Printer.invalid/a", "https://printer.invalid:443/b"))
        self.assertFalse(sp.same_place("http://printer.invalid:8080/a", "http://printer.invalid/a"))
        self.assertFalse(sp.same_place("http://printer.invalid/a", "https://printer.invalid/a"))
        self.assertFalse(sp.same_place("http://other.invalid/a", "http://printer.invalid/a"))
        self.assertFalse(sp.same_place("http://printer.invalid:99999/a", "http://printer.invalid/a"))

    def test_net_redirect_to_another_port_is_refused(self):
        handler = sp._SameHostRedirect()
        req = urllib.request.Request("http://printer.invalid/api/job", headers={"X-Api-Key": "k"})
        with self.assertRaises(urllib.error.HTTPError):
            handler.redirect_request(req, None, 302, "Found", {}, "http://printer.invalid:8080/api/job")
        with self.assertRaises(urllib.error.HTTPError):
            handler.redirect_request(req, None, 302, "Found", {}, "https://printer.invalid/api/job")
        self.assertIsNotNone(handler.redirect_request(req, None, 302, "Found", {}, "http://printer.invalid/api/files"))


# --- #10: a password holding @ is hidden whole; an address without a host is never echoed ------------------------


class RedactTest(unittest.TestCase):
    def test_password_with_at_sign(self):
        text = sp.redact("could not reach http://user:p@ss@store.invalid:7912/api")
        self.assertNotIn("ss@", text.replace("***@", ""))
        self.assertIn("store.invalid:7912", text)

    def test_public_url_without_a_host(self):
        self.assertEqual(sp.public_url("http://user:secret@"), "")


# --- #16: plate check compares material families, not name prefixes ----------------------------------------------


class MaterialTest(unittest.TestCase):
    def test_other_polymers_differ(self):
        for a, b in (("PE", "PETG"), ("PC", "PCTG"), ("PP", "PPA-CF"), ("PLA", "PLA-CF"), ("ABS", "ASA")):
            self.assertFalse(sp._same_mat(a, b), (a, b))
            self.assertFalse(sp._same_mat(b, a), (b, a))

    def test_variants_match(self):
        for a, b in (("PLA", "PLA Matte"), ("PLA", "PLA+"), ("PLA", "Silk PLA"), ("PETG", "PETG HF"),
                     ("PA", "Nylon"), ("PLA-CF", "PLA CF")):
            self.assertTrue(sp._same_mat(a, b), (a, b))
        self.assertFalse(sp._same_mat("", "PLA"))


# --- #19: printer codes and keys follow the printers ---------------------------------------------------------------


class CodesTest(unittest.TestCase):
    def test_codes_of_auto_printers_pruned_once_presets_read_with_none(self):
        source = f"{sp.source()}:"
        codes = {source + "auto-gone": "1234"}
        written = []
        with mock.patch.object(sp, "printers_cfg", return_value=[]), \
                mock.patch.object(sp, "read_codes", return_value=codes), \
                mock.patch.object(sp, "write_codes", side_effect=written.append), \
                mock.patch.dict(sp._moonraker._presets_read, {"done": True}), \
                mock.patch.object(sp._moonraker, "_auto_printers", []):
            sp._prune_codes()
        self.assertEqual(written, [{}])

    def test_codes_kept_until_presets_read(self):
        source = f"{sp.source()}:"
        written = []
        with mock.patch.object(sp, "printers_cfg", return_value=[]), \
                mock.patch.object(sp, "read_codes", return_value={source + "auto-x": "1"}), \
                mock.patch.object(sp, "write_codes", side_effect=written.append), \
                mock.patch.dict(sp._moonraker._presets_read, {"done": False}):
            sp._prune_codes()
        self.assertEqual(written, [])

    def test_removed_preset_key_is_forgotten(self):
        base = "http://printer.invalid"
        sp.note_preset_key(base, "abc123")
        host = sp._moonraker._key_host(base)
        self.assertEqual(sp._moonraker._preset_keys.get(host), "abc123")
        sp.note_preset_key(base, "")
        self.assertNotIn(host, sp._moonraker._preset_keys)

    def test_removed_printer_key_is_forgotten(self):
        base = "http://printer.invalid"
        sp.set_saved_key(base, "abc123")
        sp.forget_key(base)
        self.assertNotIn(sp._moonraker._key_host(base), sp._moonraker._keys)


# --- #21: a Moonraker login error is never read as "no lanes" ------------------------------------------------------


class MoonAuthTest(unittest.TestCase):
    def test_lanes_raise_auth(self):
        with mock.patch.object(sp, "_moon_get", side_effect=sp.MoonAuthError("http://printer.invalid", 401)):
            with self.assertRaises(sp.MoonAuthError):
                sp.moon_lanes("http://printer.invalid")


# --- #23: Spooler's own presets show without their _local/spooler/ folder ------------------------------------------


class PresetLabelTest(unittest.TestCase):
    def test_label(self):
        self.assertEqual(sp.preset_label("_local/spooler/Sunlu PLA Black @U1"), "Sunlu PLA Black")
        self.assertEqual(sp.preset_label("Generic PLA @System"), "Generic PLA")

    def test_plate_rows(self):
        slot = {"preset": "_local/spooler/Sunlu PLA Black", "vendor": "", "material": "PLA", "colour": "000000"}
        rows = sp.plate_rows([{"slot": slot, "slots": [1], "status": "unknown", "need": 10.0, "pool": 0, "matches": 0,
                               "ids": []}])
        self.assertNotIn("_local", json.dumps(rows))


# --- #28: no booking to spool 0 or a negative id, no weight from true -----------------------------------------------


class BookIdsTest(Files):
    def test_bad_ids_book_nothing(self):
        url = "http://store.invalid:7912"
        entry = {"id": "p-1", "state": "pending", "origin": url, "time": 1.0, "name": "cube",
                 "rows": [{"state": "open", "slot": 1, "spool": None, "grams": 10.0, "label": ""}]}
        for pick in ({"slot": 1, "spool": 0}, {"slot": 1, "spool": -5}, {"slot": 1, "spool": 3, "grams": True}):
            sp.USAGE_FILE.write_text(json.dumps({"prints": [entry]}), encoding="utf-8")
            with mock.patch.object(sp, "plate_spools", return_value=[]), \
                    mock.patch.object(sp, "spoolman_use") as use:
                sp.usage_book("p-1", [pick])
            use.assert_not_called()
        sp.USAGE_FILE.write_text(json.dumps({"prints": [entry]}), encoding="utf-8")
        with mock.patch.object(sp, "plate_spools", return_value=[]), mock.patch.object(sp, "spoolman_use") as use:
            sp.usage_book("p-1", [{"slot": 1, "spool": 3}])
        use.assert_called_once_with(3, 10.0)   # a real id is booked


# --- #32: ports from 1 to 65535 only -------------------------------------------------------------------------------


class PortTest(unittest.TestCase):
    def test_out_of_range(self):
        self.assertEqual(sp.moon_base("http://printer.invalid:99999"), "")
        self.assertEqual(sp.moon_base("printer.invalid:0"), "")
        self.assertEqual(sp.clean_host("printer.invalid:70000", port=True), "")
        self.assertEqual(sp.moon_base("printer.invalid:7125"), "http://printer.invalid:7125")

    def test_ping_says_the_address_is_wrong(self):
        with mock.patch.object(sp, "_spoolman_open") as opened:
            result = sp.ping("http://store.invalid:99999")
        opened.assert_not_called()
        self.assertFalse(result["ok"])
        self.assertNotIn("answered", result["error"])


# --- #33: an IPv6 printer address goes in brackets --------------------------------------------------------------


class Ipv6Test(unittest.TestCase):
    def test_kx_info_url(self):
        with mock.patch.object(sp, "_kx_http", return_value={}) as got:
            with self.assertRaises(ValueError):
                sp.kx_info("http://[fd00::1]")
        self.assertEqual(got.call_args[0][0], "http://[fd00::1]:18910/info")


# --- #34: % ? & stay in the G-code file name ---------------------------------------------------------------------


class FileNameTest(unittest.TestCase):
    def test_octoprint_download(self):
        seen = []
        with mock.patch.object(sp, "_gcode_tail_items", side_effect=lambda link, path, op: seen.append(path)):
            sp.net_fetch_job({"kind": "octoprint"}, {"file": "benchy 50%&test?v=2.gcode"}, "")
        self.assertEqual(seen, ["/downloads/files/local/benchy%2050%25%26test%3Fv%3D2.gcode"])


# --- #37: an odd Bambu frame reads nothing and keeps the link -----------------------------------------------------


class OddFrameTest(unittest.TestCase):
    def test_non_list_values(self):
        for doc in ({"print": {"ams": {"ams": 1}}}, {"print": {"ams": {"ams": [{"id": 0, "tray": 5}]}}},
                    {"print": {"device": {"extruder": {"info": 3}}}}):
            sp.live_apply("odd-frame", "Odd", doc)
        with sp._live_lock:
            sp._live["printers"].pop("odd-frame", None)


# --- #39: two slots on one spool keep a history row each ------------------------------------------------------------


class HistRowsTest(Files):
    def test_duplicate_spool_rows(self):
        old = {"id": "job", "time": 1.0, "rows": [{"spool": 7, "grams": 4.0, "label": "Slot0", "cost": 1.0},
                                                  {"spool": 7, "grams": 10.0, "label": "Slot1", "cost": 2.5}]}
        sp.HISTORY_FILE.write_text(json.dumps([old]), encoding="utf-8")
        entry = {"id": "job", "time": 1.0, "rows": [{"state": "booked", "spool": 7, "grams": 4.0},
                                                    {"state": "booked", "spool": 7, "grams": 10.0}]}
        sp.hist_note(entry, {})
        rows = json.loads(sp.HISTORY_FILE.read_text(encoding="utf-8"))[0]["rows"]
        self.assertEqual([(r["label"], r["cost"]) for r in rows], [("Slot0", 1.0), ("Slot1", 2.5)])


# --- #42: a huge number is no number, not a crash ------------------------------------------------------------------


class OverflowTest(unittest.TestCase):
    def test_drying(self):
        self.assertEqual(sp.parse_drying({"PLA": 10 ** 400})["PLA"], 0)

    def test_jwt(self):
        import base64
        body = base64.urlsafe_b64encode(b'{"exp": 1' + b"0" * 400 + b"}").decode().rstrip("=")
        self.assertIsNone(sp.jwt_expiry(f"x.{body}.y"))


# --- #43: a failed TLS handshake closes its socket --------------------------------------------------------------


class HandshakeLeakTest(unittest.TestCase):
    def test_kx_socket(self):
        raw, context = mock.Mock(), mock.Mock()
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        files = (Path(tmp.name) / "a.pem", Path(tmp.name) / "b.pem")
        context.wrap_socket.side_effect = ssl.SSLError("handshake")
        with mock.patch.object(socket, "create_connection", return_value=raw), \
                mock.patch.object(ssl, "create_default_context", return_value=context):
            with self.assertRaises(ssl.SSLError):
                sp._kx_socket("printer.invalid", {"devicecrt": "", "devicepk": ""}, files)
        raw.close.assert_called_once()


# --- #18: the WebSocket upgrade answer has one overall time limit --------------------------------------------------


class WsDeadlineTest(unittest.TestCase):
    def test_trickle(self):
        sock = mock.Mock()
        clock = iter(range(0, 10 ** 6, 5))   # 5 s a byte: past the limit long before 16 KiB
        with mock.patch.object(sp, "_mqtt_exact", side_effect=[b"x"] * 20 + [AssertionError("read on")] * 10 ** 5), \
                mock.patch.object(time, "monotonic", side_effect=lambda: next(clock)):
            with self.assertRaises(ConnectionError):
                sp._ws_handshake(sock, "ws://store.invalid/api/v1/", "Spoolman")


# --- #36: printer ids that would be MQTT wildcards are refused ------------------------------------------------------


class KxTopicTest(unittest.TestCase):
    def test_wildcard_device(self):
        stop = threading.Event()
        bundle = {"modelId": "20030", "deviceId": "#", "devicecrt": "", "devicepk": ""}
        with mock.patch.object(sp, "kx_credentials", return_value=bundle), \
                mock.patch.object(sp, "_kx_socket") as opened:
            with self.assertRaises(ValueError):
                sp._kx_session("kx", {"ip": "http://printer.invalid", "name": "K"}, stop)
        opened.assert_not_called()


# --- #38: a refresh asked for as the last one ends is not lost --------------------------------------------------------


class RefreshRaceTest(unittest.TestCase):
    def test_again_taken(self):
        view = mock.Mock(_refreshing=True, _again=True)
        self.assertTrue(sp._again_taken(view))
        self.assertFalse(view._again)
        self.assertTrue(view._refreshing)
        self.assertFalse(sp._again_taken(view))
        self.assertFalse(view._refreshing)

    def test_keep_slots_not_wedged_when_no_thread(self):
        with mock.patch.object(sp, "auto_keep_on", return_value=True), \
                mock.patch.dict(sp._keep, {"run": None, "auto_off": False, "unloaded": False}), \
                mock.patch.object(sp._filament_profiles, "_ui_snap", {"printers": []}), \
                mock.patch.object(sp._filament_profiles, "spawn", side_effect=RuntimeError("no thread")):
            sp.auto_keep_check()
            self.assertIsNone(sp._keep["run"])


# --- #40: a printer removed since it was drawn is not drawn back --------------------------------------------------


class RedrawTest(unittest.TestCase):
    def test_removed_printer(self):
        stop = threading.Event()
        link = {"ip": "http://printer.invalid", "name": "CC"}
        with mock.patch.dict(sp._elegoo._shown), mock.patch.object(sp._elegoo, "report", return_value={}), \
                mock.patch.object(sp._live_updates, "live_apply") as drawn:
            sp._elegoo._apply("cc-gone", link, {}, {}, stop)
            drawn.reset_mock()
            stop.set()   # removed: its link stops
            sp._elegoo.redraw("cc-gone")
            drawn.assert_not_called()


# --- #14: settings changes are built from the settings as saved, under the lock -----------------------------------


class SettingsRaceTest(unittest.TestCase):
    def test_presets_keep_consent_given_meanwhile(self):
        saved = {"presets": {"ofd": True}}
        with mock.patch.object(sp, "get_settings", side_effect=lambda: saved), \
                mock.patch.object(sp, "save_settings", side_effect=lambda s: saved.update(s) or True):
            with mock.patch.object(sp, "presets_settings", return_value={"ofd": False}):  # read before the lock
                sp.save_presets({"per_spool": True})
        self.assertTrue(saved["presets"]["ofd"])


# --- #46: a new Bambu sign-in starts without an older two-step key ---------------------------------------------------


class BambuTfaTest(unittest.TestCase):
    def test_fresh_login_clears_tfa_key(self):
        with mock.patch.dict(sp._pending, {"tfa_key": "old"}), mock.patch.object(sp, "_send_code"):
            sp._after_login("global", "a@b.invalid", {"loginType": "verifyCode"}, [])
            self.assertEqual(sp._pending.get("tfa_key"), "")


if __name__ == "__main__":
    unittest.main()
