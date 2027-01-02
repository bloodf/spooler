"""Edge cases of tab.py: the tab icon file, the page file, JSON inside <script>, and the UI language."""

import base64
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()
tab = sys.modules[sp.icon_path.__module__]


class Icon(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        self.file = Path(self.dir.name) / "sub" / "spooler-icon.png"
        patch = mock.patch.object(tab, "TAB_ICON_FILE", self.file)
        patch.start()
        self.addCleanup(patch.stop)

    def test_writes_once_and_repairs(self):
        png = base64.b64decode(tab.TAB_ICON_PNG)
        self.assertEqual(tab.icon_path(), str(self.file))
        self.assertEqual(self.file.read_bytes(), png)
        self.assertTrue(png.startswith(b"\x89PNG"))
        mtime = self.file.stat().st_mtime_ns
        tab.icon_path()
        self.assertEqual(self.file.stat().st_mtime_ns, mtime)
        self.file.write_bytes(b"truncated")
        tab.icon_path()
        self.assertEqual(self.file.read_bytes(), png)

    def test_unwritable(self):
        with mock.patch.object(Path, "write_bytes", side_effect=PermissionError("denied")), \
                self.assertLogs(sp.log, "ERROR"):
            self.assertEqual(tab.icon_path(), "")


class Page(unittest.TestCase):
    def test_read_from_package(self):
        with mock.patch.object(tab.pkgutil, "get_data", return_value="<html>ü</html>".encode()):
            self.assertEqual(tab._read_page(), "<html>ü</html>")
        with mock.patch.object(tab.pkgutil, "get_data", return_value=None):
            with self.assertRaises(FileNotFoundError):
                tab._read_page()

    def test_read_without_package(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "app.html").write_text("<p>中文</p>", encoding="utf-8")
            with mock.patch.object(tab, "__package__", ""), mock.patch.object(sp, "PLUGIN_DIR", Path(d)):
                self.assertEqual(tab._read_page(), "<p>中文</p>")

    def test_ui_page(self):
        with mock.patch.object(tab, "_PAGE", "<x>"), mock.patch.object(tab, "_PAGE_ERROR", ""):
            self.assertEqual(tab.ui_page(), "<x>")
        with mock.patch.object(tab, "_PAGE_ERROR", "OSError: gone"):
            with self.assertRaisesRegex(RuntimeError, "gone"):
                tab.ui_page()

    def test_json_for_html(self):
        data = {"t": "</script><script>alert(1)</script>", "a": "&amp;", "u": "ü中 ", "n": None, "big": "x" * 100000}
        text = tab._json_for_html(data)
        for bad in ("<", ">", "&"):
            self.assertNotIn(bad, text)
        self.assertEqual(json.loads(text), data)


class Language(unittest.TestCase):
    def setUp(self):
        self.settings = {}
        patches = [mock.patch.object(sp, "get_settings", side_effect=lambda: self.settings),
                   mock.patch.object(sp, "update_settings", side_effect=lambda d: self.settings.update(d) or True),
                   mock.patch.dict(tab._lang, {"value": None})]
        for p in patches:
            p.start()
            self.addCleanup(p.stop)

    def host(self, value):
        return mock.patch.object(orca.host, "app_language", value, create=True)

    def test_host_language(self):
        with self.host("pt_BR"):
            self.assertEqual(tab.host_language(), "pt_BR")
        with self.host(lambda: "de_DE"):
            self.assertEqual(tab.host_language(), "de_DE")
        for odd in ("", None, 5, lambda: None, lambda: ["en"]):
            with self.host(odd):
                self.assertIsNone(tab.host_language())
        with self.host(mock.Mock(side_effect=RuntimeError("no"))):
            self.assertIsNone(tab.host_language())
        if not hasattr(orca.host, "app_language"):
            self.assertIsNone(tab.host_language())

    def test_normalize(self):
        for value, want in (("pt_BR", "pt-BR"), ("pt-PT", "pt-BR"), (" ES_es ", "es"), ("zh_TW", "zh-CN"),
                            ("pl_PL", "pl"), ("ru_RU", "ru"), ("fr_FR", "fr"), ("fr-CA", "fr"), ("tr_TR", "tr"), ("tr-TR", "tr"), ("TR", "tr"), ("en_GB", "en"), ("nl_NL", None), ("", None), ("_", None),
                            (None, None), (5, None), (["en"], None)):
            self.assertEqual(tab.normalize_language(value), want, value)

    def test_ui_language_and_save(self):
        self.assertEqual(tab.ui_language(), "auto")
        for bad in ("ja", "fr_FR", "tr_TR", "", None, 5, ["de"], "DE", "pt_BR"):
            tab.save_ui_language(bad)
        self.assertEqual(self.settings, {})
        self.settings["ui_language"] = ["de"]
        self.assertEqual(tab.ui_language(), "auto")
        tab.save_ui_language("de")
        self.assertEqual(self.settings["ui_language"], "de")
        self.assertEqual(tab.text_language(), "de")

    def test_text_language_cached_until_fresh(self):
        with self.host("pl_PL"):
            self.assertEqual(tab.text_language(), "pl")
        with self.host("de"):
            self.assertEqual(tab.text_language(), "pl")
            self.assertEqual(tab.text_language(fresh=True), "de")
        with self.host("xx"):
            self.assertEqual(tab.text_language(fresh=True), "en")
        self.settings["ui_language"] = "zh-CN"
        self.assertEqual(tab.text_language(fresh=True), "zh-CN")


if __name__ == "__main__":
    unittest.main()
