"""The release workflow attests the wheel it attaches, so a downloaded spooler_any.whl can be traced to this
repository with `gh attestation verify spooler_any.whl -R bloodf/spooler`."""

import unittest
from pathlib import Path

RELEASE = (Path(__file__).resolve().parents[1] / ".github" / "workflows" / "release.yml").read_text("utf-8")


class ReleaseWorkflowTest(unittest.TestCase):
    def test_permissions_allow_attesting(self):
        for permission in ("id-token: write", "attestations: write", "artifact-metadata: write"):
            self.assertRegex(RELEASE, r"(?m)^  %s$" % permission)

    def test_wheel_is_attested_after_the_build_and_before_the_release(self):
        attest = RELEASE.index(
            "uses: actions/attest@v4\n        with:\n          subject-path: dist/spooler_any.whl\n"
        )
        self.assertLess(RELEASE.index("run: python scripts/build.py"), attest)
        self.assertLess(attest, RELEASE.index('gh release create "$GITHUB_REF_NAME"'))


if __name__ == "__main__":
    unittest.main()
