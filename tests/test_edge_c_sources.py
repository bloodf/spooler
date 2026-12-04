"""Edge cases for the spool sources: Spoolman and Bambu Cloud answers that break, lie or never come."""
import base64
import http.client
import io
import json
import socket
import tempfile
import time
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()


class Resp:
    """What urlopen hands back: a context manager with read() and headers."""

    def __init__(self, body=b"", cookies=None, fail=None):
        self.body, self.fail = body, fail
        self.headers = mock.Mock(get_all=lambda name: cookies)

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False

    def read(self, *a):
        if self.fail:
            raise self.fail
        return self.body


def http_error(code, body=b"", url="https://api.bambulab.com/x"):
    return urllib.error.HTTPError(url, code, "err", {}, io.BytesIO(body))


def jwt(payload):
    part = base64.urlsafe_b64encode(json.dumps(payload).encode()).decode().rstrip("=")
    return f"h.{part}.s"


def opener(*answers):
    """urlopen that hands out answers in order; an exception answer is raised."""
    queue = list(answers)
    calls = []

    def urlopen(request, timeout=None):
        calls.append(request)
        answer = queue.pop(0)
        if isinstance(answer, BaseException):
            raise answer
        return answer

    urlopen.calls = calls
    return urlopen


class SpoolmanOpenTest(unittest.TestCase):
    def test_non_http_schemes_refused_before_any_request(self):
        with mock.patch.object(sp.urllib.request, "urlopen", side_effect=AssertionError("opened")):
            for base in ("file:///etc", "ftp://host", "javascript:alert(1)", ""):
                with self.assertRaises(sp.BadAddress, msg=base):
                    sp._spoolman_open(base, "info")

    def test_empty_body_is_none_and_write_marks_own_write(self):
        sp._core._own_write["at"] = 0.0
        with mock.patch.object(sp.urllib.request, "urlopen", return_value=Resp(b"")):
            self.assertIsNone(sp._spoolman_open("http://h:7912", "spool/1", "DELETE"))
        self.assertGreater(sp._core._own_write["at"], 0.0)

    def test_failed_write_still_marks_own_write(self):
        sp._core._own_write["at"] = 0.0
        with mock.patch.object(sp.urllib.request, "urlopen", side_effect=urllib.error.URLError("x")):
            with self.assertRaises(urllib.error.URLError):
                sp._spoolman_open("http://h:7912", "spool", "POST", {"a": "ü"})
        self.assertGreater(sp._core._own_write["at"], 0.0)

    def test_unicode_body_sent_as_utf8_json(self):
        seen = opener(Resp(b'{"ok": true}'))
        with mock.patch.object(sp.urllib.request, "urlopen", seen):
            sp._spoolman_open("http://h/", "spool", "PATCH", {"comment": "Bobina 日本 ✓"})
        self.assertEqual(json.loads(seen.calls[0].data.decode("utf-8")), {"comment": "Bobina 日本 ✓"})
        self.assertEqual(seen.calls[0].full_url, "http://h/api/v1/spool")


class PingTest(unittest.TestCase):
    def ping(self, answer):
        side = {"side_effect": answer} if isinstance(answer, BaseException) else {"return_value": answer}
        with mock.patch.object(sp.urllib.request, "urlopen", **side):
            return sp.ping("http://spoolman:7912")

    def test_empty_url(self):
        self.assertFalse(sp.ping("")["ok"])

    def test_good_and_missing_version(self):
        self.assertEqual(self.ping(Resp(b'{"version": "0.22"}')), {"ok": True, "version": "0.22"})
        self.assertEqual(self.ping(Resp(b"{}"))["version"], "unknown")

    def test_wrong_shapes_say_not_spoolman(self):
        for body in (b"<html>nginx</html>", b"[]", b"null", b'"text"', b"\xff\xfe\x00", b'{"version": 1'):
            out = self.ping(Resp(body))
            self.assertFalse(out["ok"], body)
            self.assertIn("not like Spoolman", out["error"], body)

    def test_network_failures_are_sentences(self):
        cases = [
            (urllib.error.URLError(ConnectionRefusedError(61, "refused")), "isn't answering"),
            (urllib.error.URLError(socket.timeout("timed out")), "too long"),
            (urllib.error.URLError(socket.gaierror(8, "nodename")), "wasn't found"),
            (urllib.error.URLError("ssl handshake"), "couldn't reach"),
            (http_error(502, url="http://spoolman:7912/api/v1/info"), "HTTP 502"),
            (TimeoutError("timed out"), "too long"),          # broke off while reading
            (ConnectionResetError(54, "reset"), "couldn't reach"),
        ]
        for exc, want in cases:
            out = self.ping(exc)
            self.assertFalse(out["ok"], exc)
            self.assertIn(want, out["error"], exc)

    def test_read_breaking_off_mid_body(self):
        out = self.ping(Resp(fail=TimeoutError("timed out")))
        self.assertIn("too long", out["error"])

    def test_incomplete_read_is_unread_with_detail(self):
        out = self.ping(Resp(fail=http.client.IncompleteRead(b"{")))
        self.assertFalse(out["ok"])
        self.assertTrue(out["detail"])

    def test_password_never_in_the_sentence(self):
        with mock.patch.object(sp.urllib.request, "urlopen", side_effect=urllib.error.URLError(ConnectionRefusedError())):
            out = sp.ping("http://user:secret@spoolman:7912")
        self.assertNotIn("secret", out["error"])

    def test_bad_scheme_message(self):
        self.assertIn("http://", sp.ping("ftp://x")["error"])


class NoAnswerTest(unittest.TestCase):
    def test_causes(self):
        self.assertIn("refused", sp.no_answer(urllib.error.URLError(ConnectionRefusedError()), "GitHub"))
        self.assertIn("too long", sp.no_answer(TimeoutError(), "GitHub"))
        self.assertIn("wasn't found", sp.no_answer(urllib.error.URLError(socket.gaierror()), "GitHub"))
        self.assertIn("no connection", sp.no_answer(OSError("x"), "GitHub"))

    def test_unread_without_text_names_the_type(self):
        self.assertEqual(sp.unread(KeyError())["detail"], "KeyError")

    def test_unreachable_falls_back_to_saved_address(self):
        with mock.patch.object(sp._core, "get_settings", return_value={"spoolman_url": "http://saved:1"}):
            self.assertIn("http://saved:1", sp.unreachable(urllib.error.URLError(ConnectionRefusedError())))
        with mock.patch.object(sp._core, "get_settings", return_value={}):
            self.assertTrue(sp.unreachable(OSError("x")))


class SourceKeysTest(unittest.TestCase):
    def test_source_names(self):
        with mock.patch.object(sp._core, "get_settings", return_value={"spool_source": "bambu"}):
            self.assertEqual((sp.source_name(), sp.spool_key()), ("Bambu Cloud", "bambu"))
        with mock.patch.object(sp._core, "get_settings", return_value={"spool_source": ["bambu"]}):
            self.assertEqual(sp.source_name(), "Spoolman")


class JwtTest(unittest.TestCase):
    def test_bad_tokens_have_no_expiry(self):
        for token in ("", "abc", "a.!!!.c", "a.é.c", jwt([1, 2]), jwt({"exp": "soon"}), jwt({"exp": None}),
                      jwt({}), "a." + base64.urlsafe_b64encode(b"\xff\xfe").decode() + ".c"):
            self.assertIsNone(sp.jwt_expiry(token), token)

    def test_huge_exp(self):
        self.assertEqual(sp.jwt_expiry(jwt({"exp": 1e300})), 1e300)


class AuthFileTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        patcher = mock.patch.object(sp, "AUTH_FILE", Path(self.tmp.name) / "bambu_auth.json")
        patcher.start()
        self.addCleanup(patcher.stop)

    def write(self, text):
        sp.AUTH_FILE.write_text(text, encoding="utf-8")

    def test_missing(self):
        out = sp.read_auth()
        self.assertEqual((out["ok"], out["signin"]), (False, True))

    def test_unreadable_shapes(self):
        for text in ("", "not json", "[]", '"tok"', "{}", "{,}"):
            self.write(text)
            out = sp.read_auth()
            self.assertFalse(out["ok"], text)
            self.assertIn("unreadable", out["error"], text)

    def test_token_that_is_not_text_is_unreadable_not_a_crash(self):
        for token in ("null", "123", "[1]", '{"a": 1}'):
            self.write('{"access_token": %s}' % token)
            out = sp.read_auth()
            self.assertFalse(out["ok"], token)
            self.assertTrue(out["signin"], token)

    def test_expired_and_valid(self):
        self.write(json.dumps({"access_token": jwt({"exp": time.time() - 5}), "region": "china", "account": "me"}))
        out = sp.read_auth()
        self.assertFalse(out["ok"])
        self.assertIn("expired", out["error"])
        self.write(json.dumps({"access_token": jwt({"exp": time.time() + 500}), "region": "mars", "account": "José 日本"}))
        out = sp.read_auth()
        self.assertTrue(out["ok"])
        self.assertEqual(out["region"], "global")
        self.assertIn("José 日本", out["account"])

    def test_account_text_without_user(self):
        self.assertIn("China", sp.account_text({"region": "china"}))
        self.assertIn("Global", sp.account_text({}))


class BambuMessageTest(unittest.TestCase):
    def test_messages(self):
        self.assertEqual(sp._bambu_message(400, '{"message": "Incorrect password"}'), "Incorrect password")
        self.assertIn("403", sp._bambu_message(403, '{"message": "success"}'))
        self.assertIn("HTTP 500", sp._bambu_message(500, "<html>"))
        self.assertIn("HTTP 500", sp._bambu_message(500, "[1]"))
        self.assertIn("HTTP 500", sp._bambu_message(500, "null"))
        self.assertEqual(sp._bambu_message(400, '{"message": 42}'), "42")


class BambuSignInTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        for patcher in (mock.patch.object(sp, "AUTH_FILE", Path(self.tmp.name) / "bambu_auth.json"),):
            patcher.start()
            self.addCleanup(patcher.stop)
        sp._pending.clear()
        self.addCleanup(sp._pending.clear)

    def sign_in(self, data, *answers):
        urlopen = opener(*answers)
        with mock.patch.object(sp.urllib.request, "urlopen", urlopen):
            return sp.bambu_sign_in(data), urlopen.calls

    def password(self, *answers):
        return self.sign_in({"action": "password", "account": " me@x.com ", "password": "pw"}, *answers)

    def test_missing_fields(self):
        out, calls = self.sign_in({"action": "password", "account": "", "password": "pw"})
        self.assertFalse(out["ok"])
        self.assertEqual(calls, [])

    def test_token_in_reply_saves_and_signs_in(self):
        out, calls = self.password(Resp(b'{"accessToken": "tok"}'))
        self.assertEqual(out, {"ok": True, "step": "done"})
        self.assertEqual(json.loads(calls[0].data)["account"], "me@x.com")
        self.assertEqual(json.loads(sp.AUTH_FILE.read_text())["access_token"], "tok")

    def test_token_from_cookie(self):
        out, _ = self.password(Resp(b"", cookies=["other=1", "token=cookie-tok; Path=/; HttpOnly"]))
        self.assertEqual(out["step"], "done")
        self.assertEqual(json.loads(sp.AUTH_FILE.read_text())["access_token"], "cookie-tok")

    def test_save_failure_is_a_sentence(self):
        with mock.patch.object(sp._filament_profiles, "_write_json", side_effect=PermissionError("denied")):
            out, _ = self.password(Resp(b'{"accessToken": "tok"}'))
        self.assertFalse(out["ok"])
        self.assertIn("could not save", out["error"])

    def test_code_then_resend_then_code(self):
        out, calls = self.password(Resp(b'{"loginType": "verifyCode"}'), Resp(b"{}"))
        self.assertEqual(out["step"], "code")
        self.assertEqual(len(calls), 2)
        out, calls = self.sign_in({"action": "resend"}, Resp(b""))
        self.assertEqual(out["step"], "code")
        out, _ = self.sign_in({"action": "code", "code": " "})
        self.assertIn("verification code", out["error"])
        out, calls = self.sign_in({"action": "code", "code": "123456"}, Resp(b'{"accessToken": "t2"}'))
        self.assertEqual(out["step"], "done")
        self.assertEqual(json.loads(calls[0].data), {"account": "me@x.com", "code": "123456"})
        self.assertEqual(sp._pending, {})

    def test_tfa(self):
        out, _ = self.password(Resp(b'{"tfaKey": "K1"}'))
        self.assertEqual(out["step"], "tfa")
        out, calls = self.sign_in({"action": "tfa", "code": "999"}, Resp(b'{"accessToken": "t"}'))
        self.assertEqual(out["step"], "done")
        self.assertTrue(calls[0].full_url.startswith("https://bambulab.com"))
        self.assertEqual(json.loads(calls[0].data), {"tfaKey": "K1", "tfaCode": "999"})

    def test_no_pending(self):
        out, _ = self.sign_in({"action": "code", "code": "1"})
        self.assertIn("timed out", out["error"])

    def test_reply_without_token_or_step(self):
        for body in (b"{}", b"[1, 2]", b"", b'{"loginType": "weird"}'):
            out, _ = self.password(Resp(body))
            self.assertFalse(out["ok"], body)
            self.assertIn("didn't sign you in", out["error"], body)

    def test_non_json_reply(self):
        out, _ = self.password(Resp(b"<html>"))
        self.assertIn("doesn't understand", out["error"])

    def test_http_errors(self):
        out, _ = self.password(http_error(400, b'{"message": "Wrong password"}'))
        self.assertEqual(out, {"ok": False, "error": "Wrong password"})
        out, _ = self.password(http_error(403, b"<html>cloudflare</html>"))
        self.assertIn("403", out["error"])

    def test_network_failures_answer_the_page(self):
        # A timeout or reset while the cloud answers is no URLError; the sign-in must still answer, or the
        # page waits on "Signing in" for ever.
        for exc in (urllib.error.URLError(ConnectionRefusedError()), TimeoutError("timed out"),
                    ConnectionResetError(54, "reset"), http.client.RemoteDisconnected("closed")):
            out, _ = self.password(exc)
            self.assertFalse(out["ok"], exc)
            self.assertIn("Could not reach Bambu Cloud", out["error"], exc)

    def test_read_breaking_off(self):
        for exc in (TimeoutError("timed out"), http.client.IncompleteRead(b"{")):
            out, _ = self.password(Resp(fail=exc))
            self.assertFalse(out["ok"], exc)
            self.assertIn("Could not reach Bambu Cloud", out["error"], exc)

    def test_sign_out(self):
        sp.AUTH_FILE.write_text("{}")
        sp._pending["region"] = "global"
        out, _ = self.sign_in({"action": "sign_out"})
        self.assertEqual(out["step"], "out")
        self.assertFalse(sp.AUTH_FILE.exists())
        self.assertEqual(sp._pending, {})
        out, _ = self.sign_in({"action": "sign_out"})   # twice: nothing to remove is fine
        self.assertTrue(out["ok"])


    def test_sign_out_file_locked(self):
        """Windows can refuse to delete a file another program holds open: the page must still get an answer."""
        sp.AUTH_FILE.write_text("{}")
        with mock.patch.object(type(sp.AUTH_FILE), "unlink", side_effect=PermissionError(13, "in use")):
            out, _ = self.sign_in({"action": "sign_out"})
        self.assertFalse(out["ok"])
        self.assertIn("couldn't remove your saved Bambu sign-in", out["error"])

AUTH = {"ok": True, "token": "t", "region": "global", "user": "me", "account": "Signed in as me (Global)"}


def page(hits, total=None, wrap=False):
    doc = {"hits": hits, **({} if total is None else {"total": total})}
    return Resp(json.dumps({"data": doc} if wrap else doc).encode())


class FetchBambuTest(unittest.TestCase):
    def fetch(self, *answers):
        urlopen = opener(*answers)
        with mock.patch.object(sp.urllib.request, "urlopen", urlopen):
            return sp.fetch_bambu(AUTH), urlopen.calls

    def test_pages_by_items_sent_including_non_objects(self):
        hits, calls = self.fetch(page([{"a": 1}, "junk", None], total=5), page([{"b": 2}, {"c": 3}], total=5))
        self.assertEqual(hits, [{"a": 1}, {"b": 2}, {"c": 3}])
        self.assertIn("offset=3", calls[1].full_url)
        self.assertEqual(calls[0].headers["Authorization"], "Bearer t")

    def test_wrapped_in_data_and_no_total(self):
        hits, calls = self.fetch(page([{"a": 1}], wrap=True))
        self.assertEqual((hits, len(calls)), ([{"a": 1}], 1))

    def test_total_not_an_int_stops(self):
        hits, calls = self.fetch(page([{"a": 1}], total="9"))
        self.assertEqual(len(calls), 1)

    def test_empty_page_stops_even_below_total(self):
        hits, calls = self.fetch(page([{"a": 1}], total=10 ** 30), page([], total=10 ** 30))
        self.assertEqual((len(hits), len(calls)), (1, 2))

    def test_page_cap(self):
        answers = [page([{"i": i}], total=10 ** 9) for i in range(sp.BAMBU_PAGES)]
        hits, calls = self.fetch(*answers)
        self.assertEqual(len(calls), sp.BAMBU_PAGES)

    def test_wrong_shapes(self):
        for body in (b"[]", b'{"hits": {}}', b'{"data": []}', b"null"):
            with self.assertRaises(ValueError, msg=body):
                self.fetch(Resp(body))
        with self.assertRaises(ValueError):
            self.fetch(Resp(b"\xff"))


class MapBambuTest(unittest.TestCase):
    def test_no_weight_or_bad_weight(self):
        for w in (None, "500", True, float("nan"), float("inf")):
            self.assertIsNone(sp.map_bambu({"netWeight": w}), w)

    def test_full_item(self):
        out = sp.map_bambu({"id": 9, "netWeight": 300, "totalNetWeight": 1000, "colors": ["#ff8800FF"],
                            "filamentType": " PLA ", "filamentName": "", "RFID": "0000", "inPrinter": True,
                            "deviceName": " X1 ", "amsId": 0, "slotId": 2, "status": "ARCHIVED",
                            "filamentVendor": "Bambu", "filamentId": None})
        self.assertEqual(out["filament"]["color_hex"], "FF8800")
        self.assertEqual(out["filament"]["name"], "PLA")
        self.assertEqual(out["filament"]["id"], "PLA|FF8800")
        self.assertEqual(out["tags"], [])
        self.assertTrue(out["archived"])
        self.assertEqual(out["location"], "X1 AMS 0 slot 2")
        self.assertEqual(out["ams"], {"printer": "X1", "unit": 0, "slot": 2})
        self.assertEqual((out["initial_weight"], out["used_weight"]), (1000.0, 700.0))

    def test_odd_fields(self):
        out = sp.map_bambu({"netWeight": 1200, "totalNetWeight": 1000, "color": "zzzzzz", "colors": [{"x": 1}],
                            "RFID": "A1B2", "inPrinter": True, "deviceName": None, "amsId": "", "slotId": None})
        self.assertEqual(out["filament"]["color_hex"], "")
        self.assertEqual(out["used_weight"], 0.0)
        self.assertEqual(out["tags"], ["A1B2"])
        self.assertIsNone(out["location"])
        self.assertNotIn("ams", out)
        out = sp.map_bambu({"netWeight": 0, "totalNetWeight": 0, "colors": []})
        self.assertNotIn("initial_weight", out)
        self.assertEqual(out["remaining_weight"], 0.0)


class BambuFetchTest(unittest.TestCase):
    def setUp(self):
        for patcher in (mock.patch.object(sp, "read_auth", return_value=dict(AUTH)),):
            patcher.start()
            self.addCleanup(patcher.stop)
        sp._ams_logged.clear()

    def fetch(self, *answers):
        with mock.patch.object(sp.urllib.request, "urlopen", opener(*answers)):
            return sp.bambu_fetch()

    def test_signed_out_passes_through(self):
        with mock.patch.object(sp, "read_auth", return_value={"ok": False, "error": "Signed out", "account": "x"}):
            self.assertEqual(sp.bambu_fetch()["error"], "Signed out")

    def test_http_401_asks_to_sign_in(self):
        out = self.fetch(http_error(401, b"expired"))
        self.assertEqual((out["ok"], out.get("signin")), (False, True))

    def test_http_500_and_unreadable_error_body(self):
        out = self.fetch(http_error(500))
        self.assertIn("HTTP 500", out["error"])
        exc = http_error(502)
        exc.read = mock.Mock(side_effect=TimeoutError())
        self.assertIn("HTTP 502", self.fetch(exc)["error"])

    def test_no_answer_and_other(self):
        self.assertIn("Could not reach", self.fetch(urllib.error.URLError(socket.gaierror()))["error"])
        out = self.fetch(Resp(b"[]"))
        self.assertFalse(out["ok"])
        self.assertIn("doesn't understand", out["error"])

    def test_spools_mapped_and_skipped(self):
        hits = [{"id": 1, "netWeight": 100, "inPrinter": True, "deviceName": "P", "amsId": 1, "slotId": 0},
                {"id": 2}]
        with self.assertLogs(sp._core.log, "INFO") as logs:
            out = self.fetch(page(hits, total=2))
        self.assertEqual([s["id"] for s in out["spools"]], [1])
        self.assertEqual(sp._ams_logged, [("P", "1", "0")])
        self.assertTrue(any("Skipped 1" in line for line in logs.output))

    def test_none_with_weight_warns(self):
        with self.assertLogs(sp._core.log, "WARNING") as logs:
            out = self.fetch(page([{"id": 1, "weight": 5}], total=1))
        self.assertEqual(out["spools"], [])
        self.assertTrue(any("netWeight" in line for line in logs.output))


class BambuPingTest(unittest.TestCase):
    def test_failure_and_success(self):
        with mock.patch.object(sp, "bambu_fetch", return_value={"ok": False, "error": "nope", "signin": 1}):
            self.assertEqual(sp.bambu_ping(), {"ok": False, "error": "nope", "account": "", "signin": True})
        with mock.patch.object(sp, "bambu_fetch", return_value={"ok": True, "auth": AUTH, "spools": [{}, {}]}):
            self.assertEqual(sp.bambu_ping(), {"ok": True, "count": 2, "account": AUTH["account"]})

    def test_get_bambu_spools_failure_with_signin(self):
        with mock.patch.object(sp, "bambu_fetch", return_value={"ok": False, "error": "Expired", "signin": True}), \
             mock.patch.object(sp._core, "_report"):
            out = sp.get_bambu_spools()
        self.assertFalse(out["ok"])
        self.assertIn("sign in to Bambu Cloud", out["error"])


class ListedTest(unittest.TestCase):
    def test_write_failure_never_raises(self):
        with mock.patch.object(sp._filament_profiles, "_write_json", side_effect=OSError("disk full")), \
             mock.patch.object(sp._core, "display_settings", return_value={"archived": False}):
            sp.listed_put("edge-c-key", [{"id": 1, "name": "ü"}])
            self.assertEqual(sp.listed_get("edge-c-key"), [{"id": 1, "name": "ü"}])


if __name__ == "__main__":
    unittest.main()
