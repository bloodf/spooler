"""A fresh install activates while OrcaSlicer's audit hook refuses every write.

Until the plugin calls orca.request_permissions, OrcaSlicer refuses any write: the storage folder doesn't exist yet
and can't be made, and tempfile.gettempdir()'s probe files fail (FileNotFoundError, "Failed to activate" on U1
Control). Here a fresh Python process, so tempfile's cache is empty, imports the plugin from
<data>/orca_plugins/spooler with no <data>/spooler folder, registers it and loads every capability under a hook
that refuses writes until request_permissions and then allows them only in the declared data folder.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TESTS = Path(__file__).resolve().parent
PACKAGE = TESTS.parent / "plugin" / "spooler"

SCRIPT = r'''
import json, os, sys, threading
from pathlib import Path

data, tests = Path(sys.argv[1]), sys.argv[2]
sys.path.insert(0, tests)
import plugin_loader  # the stand-in orca module and the network guard
plugin_loader.install_network_guard()

allowed = []          # folders writes may go to; empty until request_permissions
refused = []
WRITE_EVENTS = {"os.mkdir", "os.rename", "os.replace", "os.remove", "os.rmdir", "os.chmod", "os.truncate",
                "os.symlink", "os.link", "shutil.rmtree", "shutil.copyfile", "shutil.move"}

def writes(event, args):
    if event == "open":
        mode, flags = args[1], args[2]
        if isinstance(mode, str):
            return any(c in mode for c in "wax+")
        return bool(flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_APPEND | os.O_TRUNC))
    return event in WRITE_EVENTS

def hook(event, args):
    if not writes(event, args):
        return
    target = os.fsdecode(args[0]) if isinstance(args[0], (str, bytes, os.PathLike)) else str(args[0])
    if any(os.path.abspath(target).startswith(a) for a in allowed):
        return
    refused.append((event, target, "before" if not allowed else "after"))
    raise PermissionError(f"refused by the audit hook: {event} {target}")

orca = plugin_loader._stub_orca()
registered = []
orca.register_capability = registered.append
def request_permissions(fs_readwrite=(), **kwargs):
    allowed.extend(os.path.abspath(p) for p in fs_readwrite)
orca.request_permissions = request_permissions
sys.addaudithook(hook)

import importlib
sys.path.insert(0, str(data / "orca_plugins"))
steps = []
try:
    package = importlib.import_module("spooler")
    steps.append("import")
    plugin = package.SpoolerPlugin()
    plugin.register_capabilities()
    steps.append("register")
    for cls in registered:
        cap = cls()
        if hasattr(cap, "on_load"):
            cap.on_load()
    steps.append("on_load")
    for cls in registered:
        for name in ("on_unload",):
            getattr(cls(), name, lambda: None)()
except BaseException as exc:
    import traceback
    steps.append("error: " + "".join(traceback.format_exception(exc))[-3000:])
core = sys.modules.get("spooler.core")
print(json.dumps({"steps": steps, "refused": refused, "allowed": allowed,
                  "log": bool(core and core.LOG_FILE.exists()), "data": str(core.DATA_DIR) if core else ""}))
sys.stdout.flush()
os._exit(0)   # worker threads the capabilities started don't hold the process open
'''


class Activation(unittest.TestCase):
    def test_fresh_install_activates_with_writes_refused_until_permissions(self):
        with tempfile.TemporaryDirectory() as tmp:
            data = Path(tmp).resolve() / "data"
            shutil.copytree(PACKAGE, data / "orca_plugins" / "spooler",
                            ignore=shutil.ignore_patterns("__pycache__"))
            (data / "system").mkdir()   # OrcaSlicer makes it at startup, before any plugin loads
            env = {**os.environ, "HOME": tmp, "APPDATA": tmp, "XDG_CONFIG_HOME": tmp, "TMPDIR": tmp, "TEMP": tmp,
                   "TMP": tmp, "PYTHONDONTWRITEBYTECODE": "1"}
            out = subprocess.run([sys.executable, "-c", SCRIPT, str(data), str(TESTS)], capture_output=True,
                                 text=True, encoding="utf-8", timeout=120, env=env)
            self.assertEqual(out.returncode, 0, out.stderr[-3000:])
            result = json.loads(out.stdout.strip().splitlines()[-1])
            self.assertEqual(result["steps"], ["import", "register", "on_load"], out.stderr[-2000:])
            self.assertEqual(result["data"], str(data / "spooler"))
            self.assertEqual(result["allowed"], [os.path.abspath(data / "spooler")])
            # A write refused before the permissions were declared was only deferred: the log still starts.
            self.assertTrue(result["log"], result)
            self.assertEqual([r for r in result["refused"] if r[2] == "after"], [])


if __name__ == "__main__":
    unittest.main()
