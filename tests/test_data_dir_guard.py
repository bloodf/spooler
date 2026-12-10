"""A source checkout that sits in a folder named orca_plugins is not OrcaSlicer's data folder (2026-12-10).

Imported from such a checkout, the plugin took the checkout root's parent for the data folder and wrote settings,
history and its log into <parent>/spooler. The tests run from a checkout, so they must never write there either.
"""

import os
import unittest
from pathlib import Path

import plugin_loader
from plugin_loader import PACKAGE, join_mesh, load

sp, orca = load()

# The parent of the nearest orca_plugins folder above this checkout, when there is one: where the leak wrote.
LEAK_ROOT = next((p.parent for p in PACKAGE.parents if p.name == "orca_plugins"), None)


def _snapshot(root: Path) -> dict:
    """The names directly in root (their mtimes change with other checkouts' work there), and the names and mtimes of
    everything under root/spooler."""
    found = {e.name: None for e in os.scandir(root)}
    for dirpath, dirnames, filenames in os.walk(root / "spooler"):
        for name in dirnames + filenames:
            path = os.path.join(dirpath, name)
            found[path] = os.stat(path).st_mtime_ns
    return found


class CheckoutIsNoDataFolder(unittest.TestCase):
    def test_the_checkout_is_not_taken_for_a_data_folder(self):
        self.assertIsNone(sp._orca_root(PACKAGE), "this checkout is inside a real OrcaSlicer data folder: tests would write there")
        if LEAK_ROOT:
            self.assertFalse(sp._data_dir(PACKAGE).is_relative_to(LEAK_ROOT / "spooler"))
        self.assertTrue(sp.DATA_DIR.is_relative_to(plugin_loader._HOME), sp.DATA_DIR)
        root = sp._orca_data_dir()
        self.assertTrue(root is None or root.is_relative_to(plugin_loader._HOME), root)

    @unittest.skipUnless(LEAK_ROOT, "this checkout is not inside a folder named orca_plugins")
    def test_settings_log_and_peer_files_stay_out_of_the_checkouts_parent(self):
        before = _snapshot(LEAK_ROOT)
        # The run's other tests share this temporary data folder: the files written here are put back as they were.
        keep = sp.bridge_dir() / sp.BRIDGE_KEEP
        saved = {f: f.read_bytes() if f.exists() else None
                 for f in (sp.SETTINGS_FILE, sp.SETTINGS_FILE.with_name(sp.SETTINGS_FILE.name + ".bak"), keep)}
        self.addCleanup(lambda: [f.write_bytes(b) if b is not None else f.unlink(missing_ok=True) for f, b in saved.items()])
        self.assertTrue(sp.save_settings(sp.get_settings()))
        handlers = list(sp.log.handlers)
        sp.start_log()
        sp.log.info("guard test line")
        for handler in [h for h in sp.log.handlers if h not in handlers]:
            sp.log.removeHandler(handler)
            handler.close()
        sp.mark_keep_slots(True, "U1")
        leave = join_mesh(sp, sp._root())
        try:
            sp.publish_presence()
        finally:
            leave()
        self.assertEqual(_snapshot(LEAK_ROOT), before)


if __name__ == "__main__":
    unittest.main()
