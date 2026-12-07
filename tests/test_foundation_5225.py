"""Foundation 5.22.5's fixes reach the copies Spooler ships (filmatch.py, mesh.py, wizard.py in plugin/spooler).
Each test fails on the 5.22.3 copies."""
import importlib
import os
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()
PKG = sp._mesh.__name__.rsplit(".", 1)[0]
filmatch = importlib.import_module(PKG + ".filmatch")
mesh = sp._mesh
wizard = importlib.import_module(PKG + ".wizard")


class FilmatchInstallTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = tmp.name
        self.filament = os.path.join(self.root, "user", "1", "_local", "b", "filament")
        os.makedirs(self.filament)

    def test_preset_file_names_stay_in_the_bundle(self):
        outside = os.path.join(self.root, "user", "victim.json")
        for name in ("../../../victim.json", outside, "sub/a.json", "sub\\a.json", "..", ".", ""):
            with self.assertRaises(ValueError, msg=name):
                filmatch.install_bundle(self.root, ["1"], "b", "B", "1", {name: {"name": "x"}}, lambda b: None)
        self.assertFalse(os.path.exists(outside))

    @unittest.skipIf(os.name == "nt" or (hasattr(os, "geteuid") and os.geteuid() == 0), "needs file modes")
    def test_a_rollback_never_removes_a_preset_it_could_not_read(self):
        path = os.path.join(self.filament, "a.json")
        with open(path, "w") as f:
            f.write('{"name": "mine"}')
        os.chmod(path, 0)
        self.addCleanup(lambda: os.path.exists(path) and os.chmod(path, 0o600))

        def refuse(bundle):
            raise ValueError("refused")
        with self.assertRaises(PermissionError):
            filmatch.install_bundle(self.root, ["1"], "b", "B", "1", {"a.json": {"name": "new"}}, refuse)
        os.chmod(path, 0o600)
        with open(path) as f:
            self.assertEqual(f.read(), '{"name": "mine"}')


class MeshMergeTest(unittest.TestCase):
    def test_two_threads_updating_different_fields_keep_both(self):
        saved = sys.modules.pop(mesh.REGISTRY, None)

        def restore():
            sys.modules.pop(mesh.REGISTRY, None)
            if saved is not None:
                sys.modules[mesh.REGISTRY] = saved
        self.addCleanup(restore)
        m = mesh.Mesh("spooler", "Spooler", "0.39.28", clock=lambda: 1000.0)
        m.join()
        gate, real = threading.Barrier(2), mesh.plain

        def slow_plain(value, depth=0):   # both merges in flight at once, unless the lock keeps them apart
            if depth == 0 and "caps" in value:
                try:
                    gate.wait(0.3)
                except threading.BrokenBarrierError:
                    pass
            return real(value, depth)
        with mock.patch.object(mesh, "plain", side_effect=slow_plain):
            threads = [threading.Thread(target=m.update, kwargs=kw) for kw in
                       ({"printers": [{"id": "a"}]}, {"wizard": {"done": True}})]
            for t in threads:
                t.start()
            for t in threads:
                t.join(5)
        entry = m.entry("spooler")
        self.assertEqual((entry["printers"], entry["wizard"]), ([{"id": "a"}], {"done": True}))


class Window:
    def __init__(self, html, kwargs):
        self.html, self.kwargs, self.posts, self.open = html, kwargs, [], True

    def post(self, message):
        self.posts.append(message)

    def close(self):
        if self.open:
            self.open = False
            self.kwargs["on_close"]()

    def is_open(self):
        return self.open

    def send(self, message):
        self.kwargs["on_message"]({"wizard": message})


class UI:
    WINDOW_MODELESS = 7

    def __init__(self):
        self.windows = []

    def create_window(self, html, **kwargs):
        self.windows.append(Window(html, kwargs))
        return self.windows[-1]


class WizardTest(unittest.TestCase):
    def test_an_old_action_never_answers_a_reopened_window(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        gate = threading.Event()
        actions = {"spoolman_values": lambda a: gate.wait(5) and {"ok": True},
                   "spoolman_save": lambda a: {"ok": True}, "spoolman_check": lambda a: {"ok": True}}
        ui = UI()
        guide = importlib.import_module(PKG + ".guide")
        w = wizard.Wizard(guide.spec(), ui, os.path.join(tmp.name, "wizard.json"), actions)
        w.open()
        old = ui.windows[0]
        old.send({"op": "run", "name": "spoolman_values", "id": 1})
        old.close()
        w.open()
        new = ui.windows[1]
        gate.set()
        time.sleep(0.2)
        self.assertEqual([p for p in new.posts if p["wizard"].get("op") == "result"], [])

    def test_page_script_has_the_form_load_and_printer_change_fixes(self):
        page = next(v for v in vars(wizard).values() if isinstance(v, str) and "function next()" in v)
        self.assertIn('ok[s.id]={load:r.text||""}', page)   # a failed form load says so, with Try again
        self.assertIn("sel[s.id]=k", page)   # another printer picked: its checks are run again

    def test_every_companion_state_has_words_in_every_language(self):
        for lang, words in wizard.TEXT.items():
            self.assertEqual(set(mesh.STATE_TEXT) - set(words), set(), lang)


if __name__ == "__main__":
    unittest.main()
