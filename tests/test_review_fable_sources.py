"""Fable review, Bambu Cloud: sign-out leaves no filament list behind (SPL-033), read errors are worded, not
Python's own text (SPL-034)."""

import json
import socket
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()
AUTH = {"ok": True, "region": "global", "token": "t", "account": "me@example.com"}


class SignOutForgetsTheList(unittest.TestCase):
    def test_the_bambu_list_is_gone_from_memory_and_disk(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(sp._core, "DATA_DIR", Path(tmp)), \
                mock.patch.object(sp._sources, "AUTH_FILE", Path(tmp) / "bambu_auth.json"), \
                mock.patch.dict(sp._sources._listed, {"key": "", "spools": None, "sig": "", "at": 0.0}):
            sp._sources.listed_put(sp.BAMBU_KEY, [{"id": "b1"}])
            self.assertTrue((Path(tmp) / sp._sources.LIST_FILE).exists())
            self.assertTrue(sp.bambu_sign_in({"action": "sign_out"})["ok"])
            self.assertFalse((Path(tmp) / sp._sources.LIST_FILE).exists())
            sp._sources._listed.update(key="", spools=None)   # as after a restart
            self.assertIsNone(sp._sources.listed_get(sp.BAMBU_KEY))

    def test_another_sources_list_stays(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(sp._core, "DATA_DIR", Path(tmp)), \
                mock.patch.dict(sp._sources._listed, {"key": "", "spools": None, "sig": "", "at": 0.0}):
            sp._sources.listed_put("http://box:7912", [{"id": 1}])
            sp._sources.listed_forget(sp.BAMBU_KEY)
            self.assertEqual(sp._sources.listed_get("http://box:7912"), [{"id": 1}])


class BambuReadErrors(unittest.TestCase):
    def fetch(self, exc):
        with mock.patch.object(sp._sources, "read_auth", return_value=AUTH), \
                mock.patch.object(sp._sources, "fetch_bambu", side_effect=exc):
            return sp._sources.bambu_fetch()

    def test_a_read_timeout_is_worded(self):
        out = self.fetch(socket.timeout("The read operation timed out"))
        self.assertFalse(out["ok"])
        self.assertTrue(out["error"].startswith(sp.tr("Could not reach {who} ({reason})", who="Bambu Cloud",
                                                      reason=sp.tr("it took too long to answer"))[:10]))
        self.assertNotIn("read operation", out["error"])

    def test_an_html_body_is_worded(self):
        out = self.fetch(json.JSONDecodeError("Expecting value", "<html>", 0))
        self.assertEqual(out["error"], sp.tr("Bambu Cloud sent a reply Spooler doesn't understand"))


class SkippedSpoolsLoggedOnce(unittest.TestCase):
    """SPL-099"""

    def test_same_count_is_not_logged_again(self):
        hits = [{"id": 1, "netWeight": 0}, {"id": 2, "netWeight": 0}]
        sp._sources._skip_logged[0] = (0, "")
        with mock.patch.object(sp._sources, "read_auth", return_value=AUTH), \
                mock.patch.object(sp._sources, "fetch_bambu", return_value=hits), \
                mock.patch.object(sp._sources, "map_bambu", return_value=None), \
                mock.patch.object(sp.log, "info") as info, mock.patch.object(sp.log, "warning") as warning:
            for _ in range(3):
                sp._sources.bambu_fetch()
        self.assertEqual((info.call_count, warning.call_count), (1, 1))


class ListKeyHoldsNoPassword(unittest.TestCase):
    """SPL-101: the kept list's key is a hash of the address without user name and password."""

    def test_same_key_with_and_without_the_password(self):
        import hashlib
        with mock.patch.object(sp._core, "display_settings", return_value={"archived": False}):
            key = sp._sources.list_key("http://me:hunter2@box:7912")
            self.assertEqual(key, sp._sources.list_key("http://box:7912"))
            raw = hashlib.sha256(b"http://me:hunter2@box:7912\nFalse").hexdigest()[:16]
            self.assertNotEqual(key, raw)


class BambuReadEveryFiveMinutes(unittest.TestCase):
    """SPL-037 (owner): the timed refresh serves the Bambu list for 5 minutes; Refresh reads it at once."""

    def test_timed_reads_wait_refresh_does_not(self):
        hits = [{"id": 1}]
        with mock.patch.dict(sp._core._spool_cache, {"url": "", "time": 0.0, "spools": []}), \
                mock.patch.object(sp._sources, "bambu_fetch",
                                  return_value={"ok": True, "auth": AUTH, "spools": hits}) as fetch, \
                mock.patch.object(sp._sources, "heard"):
            sp._sources.bambu_refresh_now()
            for _ in range(3):
                self.assertEqual(sp._sources.get_bambu_spools()["spools"], hits)
            self.assertEqual(fetch.call_count, 1)
            sp._sources.bambu_refresh_now()
            sp._sources.get_bambu_spools()
            self.assertEqual(fetch.call_count, 2)


if __name__ == "__main__":
    unittest.main()
