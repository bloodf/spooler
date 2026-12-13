"""scripts/check_version.py: every place a release bumps agrees, and a tag needs a dated CHANGELOG section (SPL-095)."""

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import check_version  # noqa: E402

PLUGIN, CORE = '# version = "1.2.3"\n', 'PLUGIN_VERSION = "1.2.3"\n'


def package(v="1.2.3"):
    return json.dumps({"version": v})


def lock(v="1.2.3", root="1.2.3"):
    return json.dumps({"version": v, "packages": {"": {"version": root}}})


class CheckVersion(unittest.TestCase):
    def check(self, argv=("x",), plugin=PLUGIN, core=CORE, pkg=None, lck=None, log="## [1.2.3] - 2026-12-13\n"):
        return check_version.problems(list(argv), plugin, core, pkg or package(), lck or lock(), log)

    def test_all_agree(self):
        self.assertEqual(self.check(), [])
        self.assertEqual(self.check(("x", "v1.2.3")), [])

    def test_each_place_that_drifts_is_named(self):
        self.assertIn("PLUGIN_VERSION", self.check(core='PLUGIN_VERSION = "1.2.4"\n')[0])
        self.assertIn("ui/package.json", self.check(pkg=package("1.2.2"))[0])
        self.assertEqual(len(self.check(lck=lock("1.2.2", "1.2.1"))), 2)

    def test_a_tag_needs_a_match_and_a_dated_section(self):
        self.assertIn("does not match", self.check(("x", "v1.2.4"))[0])
        self.assertIn("dated section", self.check(("x", "v1.2.3"), log="## [1.2.3]\n")[0])
        self.assertIn("dated section", self.check(("x", "v1.2.3"), log="## [Unreleased]\n")[0])

    def test_the_repository_agrees(self):
        check_version.main(["check_version.py"])


if __name__ == "__main__":
    unittest.main()
