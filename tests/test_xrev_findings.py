"""Findings from an outside review (2026-12-04), each checked against the code with a test first."""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()
core = sp._core
TESTS = Path(__file__).resolve().parent
PACKAGE = TESTS.parent / "plugin" / "spooler"

IMPORT_ONLY = r'''
import json, os, sys
from pathlib import Path
data, tests = Path(sys.argv[1]), sys.argv[2]
sys.path.insert(0, tests)
import plugin_loader
plugin_loader.install_network_guard()
orca = plugin_loader._stub_orca()
declared = []
orca.request_permissions = lambda **kw: declared.append(kw)
writes = []
def hook(event, args):
    if event in ("os.mkdir", "os.rename", "os.replace", "os.remove", "os.chmod"):
        writes.append((event, os.fsdecode(args[0]) if isinstance(args[0], (str, bytes, os.PathLike)) else "", bool(declared)))
    elif event == "open" and isinstance(args[0], (str, bytes, os.PathLike)):
        mode = args[1]
        if (isinstance(mode, str) and any(c in mode for c in "wax+")) or (not isinstance(mode, str) and args[2] & (os.O_WRONLY | os.O_RDWR | os.O_CREAT)):
            writes.append(("open", os.fsdecode(args[0]), bool(declared)))
sys.addaudithook(hook)
sys.path.insert(0, str(data / "orca_plugins"))
import importlib
package = importlib.import_module("spooler")
before = [w for w in writes if not w[2]]
package.SpoolerPlugin().register_capabilities()
core = sys.modules["spooler.core"]
print(json.dumps({"before": before, "log": core.LOG_FILE.exists(), "imported_logged": "loaded; orca.pages" in (core.LOG_FILE.read_text() if core.LOG_FILE.exists() else "")}))
sys.stdout.flush()
os._exit(0)
'''


class F1ImportWritesNothing(unittest.TestCase):
    def test_no_write_before_permissions_are_declared(self):
        """The log was set up at import: an os.mkdir and an append open before request_permissions, which
        OrcaSlicer refuses or asks about. Writes start once the permissions are declared."""
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp).resolve() / "data"
            shutil.copytree(PACKAGE, data / "orca_plugins" / "spooler", ignore=shutil.ignore_patterns("__pycache__"))
            (data / "system").mkdir()    # OrcaSlicer makes it at startup, before any plugin loads
            (data / "spooler").mkdir()   # an existing install: the folder is there, still no write before
            env = {**os.environ, "HOME": tmp, "APPDATA": tmp, "XDG_CONFIG_HOME": tmp, "TMPDIR": tmp,
                   "PYTHONDONTWRITEBYTECODE": "1"}
            out = subprocess.run([sys.executable, "-c", IMPORT_ONLY, str(data), str(TESTS)], capture_output=True,
                                 text=True, encoding="utf-8", timeout=120, env=env)
            self.assertEqual(out.returncode, 0, out.stderr[-2000:])
            result = json.loads(out.stdout.strip().splitlines()[-1])
        self.assertEqual(result["before"], [])
        self.assertTrue(result["log"])
        self.assertTrue(result["imported_logged"], "the version line still opens the log")


class F2PruneCodesLocked(unittest.TestCase):
    def test_prune_never_drops_a_code_saved_meanwhile(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            cfg = [{"id": "p1", "type": "bambu", "ip": "10.0.0.1"}, {"id": "p2", "type": "bambu", "ip": "10.0.0.2"}]
            with mock.patch.object(sp._live_updates, "CODES_FILE", folder / "printer_codes.json"), \
                    mock.patch.object(core, "DATA_DIR", folder), mock.patch.object(sp._printers, "printers_cfg", return_value=cfg), \
                    mock.patch.object(sp, "source", return_value="spoolman"):
                sp.write_codes({"spoolman:p1": "11111111", "spoolman:gone": "22222222"})
                real_read = sp._live_updates.read_codes
                other = []

                def read_then_other_window_saves(strict=False):
                    codes = real_read(strict)
                    if not other:   # the other window saves p2's code while prune holds its snapshot
                        other.append(threading.Thread(target=sp.save_printer_code, args=("p2", "33333333")))
                        other[0].start()
                        other[0].join(0.5)
                    return codes
                with mock.patch.object(sp._live_updates, "read_codes", side_effect=read_then_other_window_saves):
                    sp.prune_codes()
                other[0].join(5)
                codes = sp.read_codes()
        self.assertEqual(codes, {"spoolman:p1": "11111111", "spoolman:p2": "33333333"})


class F4RefreshAfterSave(unittest.TestCase):
    def test_a_save_during_a_refresh_reads_the_list_again(self):
        """A Settings save or Refresh while an automatic refresh ran was dropped: the list and low-stock limit
        stayed as read before the save."""
        page = sp.SpoolerPage()
        page.post_message = lambda data: posted.append(data)
        posted, reads, gate = [], [], threading.Event()

        def fresh(snapshot):
            reads.append(core.get_settings().get("low_stock_grams"))
            if len(reads) == 1:
                gate.wait(5)
            return {"ok": True, "spools": []}
        settings = {"low_stock_grams": 100, "spoolman_url": "http://s.invalid"}
        workers = []
        with mock.patch.object(sp, "fresh_spools", side_effect=fresh), mock.patch.object(sp, "cached_spools", return_value=None), \
                mock.patch.object(core, "get_settings", side_effect=lambda: dict(settings)), \
                mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(page, "_spoolman_url", return_value="http://s.invalid"), \
                mock.patch.object(sp._live_updates, "_ws_run"), \
                mock.patch.object(sp, "spawn", side_effect=lambda fn, *a, name="": workers.append(threading.Thread(target=fn, args=a)) or workers[-1].start()):
            page._push_data()
            time.sleep(0.1)
            settings["low_stock_grams"] = 250   # the save landed while the first read ran
            page._push_data(fast=False)
            gate.set()
            for w in workers:
                w.join(5)
        self.assertEqual(len(reads), 2, "the refresh asked for during the first read never ran")
        self.assertEqual([p.get("low_stock_grams") for p in posted if p.get("type") == "spools"][-1], 250)


class F5NoPasswordInMessages(unittest.TestCase):
    URL = "http://alice:s3cret@spoolman.invalid:7912"

    def test_ping_not_like_spoolman(self):
        with mock.patch.object(sp, "_spoolman_open", return_value=["not", "an", "object"]):
            out = sp.ping(self.URL)
        self.assertFalse(out["ok"])
        self.assertNotIn("s3cret", out["error"])
        self.assertNotIn("alice", out["error"])
        self.assertIn("spoolman.invalid:7912", out["error"])

    def test_open_in_spoolman_failed(self):
        with mock.patch.object(core, "get_settings", return_value={"spoolman_url": self.URL}), \
                mock.patch.object(sp, "open_url", return_value=False):
            out = sp.spool_action({"action": "open", "id": 1})
        self.assertNotIn("s3cret", json.dumps(out))
        self.assertIn("spoolman.invalid:7912/spool/show/1", json.dumps(out))


class F6AnycubicCredentialsHost(unittest.TestCase):
    def test_credentials_are_only_asked_of_the_printer_itself(self):
        """A service answering on the printer's port could send the signed credentials request anywhere."""
        info = {"token": "t" * 32, "ctrlInfoUrl": "http://203.0.113.9:8080/ctrl"}
        with mock.patch.object(sp, "kx_info", return_value=info), mock.patch.object(sp, "_kx_http") as http:
            with self.assertRaises(ValueError):
                sp.kx_credentials("http://10.0.0.5")
        http.assert_not_called()

    def test_the_printers_own_address_is_used(self):
        info = {"token": "t" * 32, "ctrlInfoUrl": "http://10.0.0.5:18910/ctrl"}
        with mock.patch.object(sp, "kx_info", return_value=info), mock.patch.object(sp, "_kx_http", return_value={}) as http, \
                mock.patch.object(sp, "kx_decrypt_bundle", return_value={"ok": 1}):
            self.assertEqual(sp.kx_credentials("http://10.0.0.5"), {"ok": 1})
        self.assertTrue(http.call_args[0][0].startswith("http://10.0.0.5:18910/ctrl?"))


class F7WebSocketPath(unittest.TestCase):
    def test_non_ascii_path_is_sent_percent_encoded(self):
        sent = []

        class Sock:
            def sendall(self, data):
                sent.append(data)
        with mock.patch.object(sp._live_updates, "_mqtt_exact", side_effect=ConnectionError("stop")):
            with self.assertRaises(ConnectionError):
                sp._ws_handshake(Sock(), "ws://host:7912/café/api/v1/spool")
        self.assertTrue(sent[0].startswith(b"GET /caf%C3%A9/api/v1/spool HTTP/1.1\r\n"), sent[:1])


class F8TinyGrams(unittest.TestCase):
    def test_grams_that_round_to_zero_are_never_sent(self):
        url = "http://spoolman.invalid"
        entry = {"id": "r1", "state": "pending", "origin": url,
                 "rows": [{"slot": 1, "spool": 7, "grams": 0.04, "state": "open", "error": ""}]}
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            with mock.patch.object(sp._netprinters, "USAGE_FILE", folder / "usage.json"), mock.patch.object(core, "DATA_DIR", folder), \
                    mock.patch.object(sp._stats, "HISTORY_FILE", folder / "history.json"), \
                    mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(url, 1)), \
                    mock.patch.object(sp, "plate_spools", return_value=[]), mock.patch.object(sp, "spoolman_use") as use:
                sp._store(lambda d: d["prints"].append(entry))
                sp.usage_book("r1", None)
                row = sp.usage_load()["prints"][0]["rows"][0]
        use.assert_not_called()
        self.assertEqual((row["state"], row["grams"]), ("booked", 0.0))


if __name__ == "__main__":
    unittest.main()
