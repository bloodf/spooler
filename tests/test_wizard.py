"""When the setup guide (now the foundation's start wizard, test_guide.py) may open by itself: never for someone with
a source set up, or who finished the earlier in-page guide."""

import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()


class FlagTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.patches = [mock.patch.object(sp, "SETTINGS_FILE", Path(self.tmp.name) / "s.json"),
                        mock.patch.object(sp, "OLD_SETTINGS", Path(self.tmp.name) / "none.json")]
        for patch in self.patches:
            patch.start()

    def tearDown(self):
        for patch in self.patches:
            patch.stop()
        self.tmp.cleanup()

    def test_opens_for_a_new_install(self):
        self.assertTrue(sp.wizard_pending())

    def test_not_for_someone_with_a_source_already(self):
        sp.save_settings({"spoolman_url": "http://spoolman:7912"})
        self.assertFalse(sp.wizard_pending())

    def test_not_for_someone_who_finished_the_earlier_in_page_guide(self):
        sp.save_settings({"wizard_done": True})   # written by Spooler 0.39.17 and before
        self.assertFalse(sp.wizard_pending())

    def test_pages_no_longer_carry_a_guide_flag(self):
        page = sp.SpoolerPage()
        page._check_connection = lambda *a, **k: None
        page._open_settings()
        self.assertNotIn("wizard", page.posted[-1])


if __name__ == "__main__":
    unittest.main()
