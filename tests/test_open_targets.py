"""Every file Spooler opens names its path to OrcaSlicer's audit hook.

OrcaSlicer 2.5.3 shows the "open" audit event's first argument as the target. os.fdopen(fd) and
tempfile.TemporaryFile() raise "open" with a bare file descriptor, so the user got a prompt on activation:
'Plugin "Spooler" is requesting permission for the Python audit event "open". This operation does not
expose a target the audit hook can display.' Nothing Spooler does may open a file by descriptor.
"""

import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()

_recording: list = []
_on = False


def _hook(event, args):
    if _on and event == "open" and args and not isinstance(args[0], (str, bytes, os.PathLike)):
        _recording.append(args[0])


sys.addaudithook(_hook)


class OpenTargets(unittest.TestCase):
    def setUp(self):
        global _on
        _recording.clear()
        _on = True
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def tearDown(self):
        global _on
        _on = False

    def _no_fd_opens(self):
        global _on
        _on = False
        self.assertEqual(_recording, [], "opened a file by descriptor: the audit hook can't show its path")

    def test_json_writes_open_by_path(self):
        target = Path(self.tmp.name) / "token.json"
        _filament_profiles()._write_json(target, {"a": 1}, mode=0o600)
        self._no_fd_opens()
        self.assertEqual(target.read_text(encoding="utf-8").strip().replace(" ", "").replace("\n", ""), '{"a":1}')
        if os.name != "nt":   # Windows keeps only the read-only bit
            self.assertEqual(target.stat().st_mode & 0o777, 0o600)

    def test_page_and_window_load_open_by_path(self):
        with mock.patch.object(sp, "sync_config", lambda *a, **k: None), \
             mock.patch.object(sp, "start_presence", lambda *a, **k: None):
            sp.SpoolerPage().on_load()
            window = sp.SpoolerWindow()
            with mock.patch.object(window, "_open", lambda: None):
                window.on_load()
        self._no_fd_opens()

    def test_job_download_opens_by_path_and_leaves_no_file(self):
        import io
        import zipfile
        rfid = _module("rfid")
        core = sys.modules[rfid.__name__.rpartition(".")[0] + ".core"]   # the same package as rfid: the wheel test loads a second copy
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w") as box:
            box.writestr("Metadata/slice_info.config", '<config><plate><metadata key="index" value="1"/>'
                         '<filament id="1" used_g="12.5" type="PLA" color="#FF0000" tray_info_idx="GFL99"/></plate></config>')
        listing = b"/cache/cube.gcode.3mf\n"

        class FakeFtp:
            def pull(self, cmd, out, limit):
                out.write(listing if cmd.startswith("NLST /cache") else buf.getvalue() if cmd.startswith("RETR") else b"")
            def quit(self):
                pass
        with mock.patch.object(rfid, "_ftp_open", lambda link, pid: FakeFtp()), \
             mock.patch.object(core, "DATA_DIR", Path(self.tmp.name)):
            items = rfid.fetch_job({}, {"file": "cube.gcode.3mf"}, "p")
        self._no_fd_opens()
        self.assertEqual([(i["n"], i["grams"]) for i in items], [(1, 12.5)])
        self.assertEqual(list(Path(self.tmp.name).iterdir()), [])


def _module(name):
    return sys.modules[[m for m in sys.modules if m.endswith("." + name) or m == name][0]]


def _filament_profiles():
    return sys.modules[[m for m in sys.modules if m.endswith(".filament_profiles") or m == "filament_profiles"][0]]


if __name__ == "__main__":
    unittest.main()
