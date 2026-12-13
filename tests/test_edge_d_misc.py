"""Lane d: printers, i18n, editor and filament_profiles edges: corrupt printer lists, the error page when the
translations fail, numbers far out of range, and files on disk that fail to write."""

import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()


class Printers(unittest.TestCase):
    def test_corrupt_saved_printers(self):
        self.assertEqual(sp.parse_printers({"a": 1}), [])
        printers = sp.parse_printers(["x", {"auto": True}, {"units": [{"kind": "ext", "slots": [1]}, {"kind": "ext"}, "x",
                                                                      {"kind": "bogus"}, {"kind": "ams", "slots": [1, "", None, 1, 2]}],
                                                            "type": "nope", "serial": "AB-12 cd", "ip": "bad host!"}])
        self.assertEqual(len(printers), 1)
        p = printers[0]
        self.assertEqual((p["type"], p["serial"], p["ip"], p["name"]), ("bambu", "AB12cd", "", "Printer"))
        self.assertEqual([u["kind"] for u in p["units"]], ["ext", "ams"])
        self.assertEqual(p["units"][1]["slots"], [None, None, None, None])   # spool 1 already sits in the external slot

    def test_clean_host(self):
        self.assertEqual(sp.clean_host("HTTPS://printer.local:8080/", port=True), "https://printer.local:8080")
        self.assertEqual(sp.clean_host("http://10.0.0.5/", port=True), "10.0.0.5")
        self.assertEqual(sp.clean_host("10.0.0.5:99999999", port=True), "")
        self.assertEqual(sp.clean_host("a" * 65), "")


class ErrorPage(unittest.TestCase):
    def test_error_page_when_translation_fails(self):
        with mock.patch.object(sp, "tr", side_effect=KeyError("x")):
            page = sp._error_page(ValueError("http://u:secret@pi"))
        self.assertIn("Spooler could not open its page.", page)
        self.assertNotIn("secret", page)

    def test_every_language_formats_every_text(self):
        for lang, texts in sp._TEXTS.items():
            for en, text in texts.items():
                names = {n: "x" for n in __import__("re").findall(r"{(\w+)}", en)}
                with self.subTest(lang=lang, text=en):
                    text.format(**names)


class EditorNumbers(unittest.TestCase):
    def test_action_grams_edges(self):
        for value, want in (("1,5", 1.5), ("0.04", None), (True, None), ([1], None), ("nan", None), ("x", None),
                            (sp.MAX_GRAMS + 1, None)):
            with self.subTest(value=value):
                self.assertEqual(sp._action_grams(value), want)
        self.assertEqual(sp._action_grams("0", zero=True), 0.0)

    def test_grouped_text_is_never_read_as_a_decimal(self):
        """SPL-005: "1,250" (English) and "1.250" (German) are 1250 as shown; text can't say which, so it is refused.
        The page sends the number it read in the page's language."""
        for value in ("1,250", "1.250", "12,500", "1,2,3", "1.250,5"):
            with self.subTest(value=value):
                self.assertIsNone(sp._action_grams(value))
        self.assertEqual(sp._action_grams(1250), 1250.0)
        self.assertEqual(sp._action_grams("2,5"), 2.5)

    def test_extra_values(self):
        self.assertIs(sp._extra_value({"field_type": "datetime"}, "yesterday"), sp._BAD)
        self.assertEqual(sp._extra_value({"field_type": "datetime"}, "2026-03-01T10:00"), '"2026-03-01T10:00"')
        self.assertEqual(sp._extra_value({"field_type": "integer_range"}, [1.0, None]), "[1, null]")
        self.assertIs(sp._extra_value({"field_type": "integer"}, float("inf")), sp._BAD)
        self.assertIs(sp._extra_value({"field_type": "float"}, float("nan")), sp._BAD)
        self.assertEqual(sp._extra_value({"field_type": "float"}, 1e300), "1e+300")
        self.assertIs(sp._extra_value({"field_type": "integer"}, 10 ** 400), sp._BAD)
        self.assertIsNone(sp._extra_value({"field_type": "text"}, ""))


class WriteJson(unittest.TestCase):
    def test_failed_write_leaves_the_old_file_and_no_temp(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "a.json"
            path.write_text('{"old": 1}', encoding="utf-8")
            with mock.patch.object(sp.os, "replace", side_effect=PermissionError("locked")), self.assertRaises(OSError):
                sp._write_json(path, {"new": 1})
            self.assertEqual(json.loads(path.read_text(encoding="utf-8")), {"old": 1})
            self.assertEqual(sorted(p.name for p in Path(folder).iterdir()), ["a.json"])

    def test_private_mode(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "sub" / "codes.json"
            sp._write_json(path, {"a": "b"}, mode=0o600, indent=None)
            self.assertEqual(path.read_text(encoding="utf-8"), '{"a":"b"}')
            if sp.os.name == "posix":
                self.assertEqual(path.stat().st_mode & 0o777, 0o600)

    def test_keep_unreadable_twice(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "h.json"
            path.write_text("{", encoding="utf-8")
            self.assertEqual(sp._keep_unreadable(path).name, "h.json.bad")
            path.write_text("[", encoding="utf-8")
            self.assertTrue(sp._keep_unreadable(path).name.endswith(".bad"))
            self.assertEqual(len(list(Path(folder).iterdir())), 2)
            self.assertIsNone(sp._keep_unreadable(path))   # gone already: logged, not raised

    def test_spawn_logs_a_failure(self):
        with mock.patch.object(sp.log, "exception") as logged:
            sp.spawn(lambda: 1 / 0, name="t").join(2)
        self.assertEqual(logged.call_args.args[1], "t")


if __name__ == "__main__":
    unittest.main()
