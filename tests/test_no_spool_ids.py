"""No Spoolman id ("#57") in what the user reads: every message names the spool (spool_word), and the bare number is
said only when Spoolman has nothing else for it (owner rule 2026-12-02)."""

import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()


class NoSpoolIdTest(unittest.TestCase):
    def test_no_message_or_translation_says_hash_id(self):
        for key, rows in sp._TEXT_ROWS.items():
            for text in (key, *rows):
                self.assertNotRegex(text, r"#\{", key)

    def test_spool_word_names_the_spool(self):
        acme = {"id": 57, "filament": {"name": "Galaxy Black", "material": "PLA", "vendor": {"name": "Acme"}}}
        self.assertEqual(sp.spool_word(57, acme), "Acme Galaxy Black")
        self.assertEqual(sp.spool_word(57, {"id": 57, "filament": {"material": "PETG"}}), "PETG")
        self.assertEqual(sp.spool_word(57, {"id": 57, "filament": {}}), "(no name)")   # never the Spoolman id
        self.assertEqual(sp._spool_label({"id": 57, "filament": {}}), "Spool without a name")

    def test_an_action_toast_names_the_spool(self):
        cached = [{"id": 4, "filament": {"name": "Galaxy Black", "vendor": {"name": "Acme"}}}]
        with mock.patch.dict(sp._spool_cache, {"spools": cached}):
            self.assertEqual(sp.spool_word(4), "Acme Galaxy Black")


if __name__ == "__main__":
    unittest.main()
