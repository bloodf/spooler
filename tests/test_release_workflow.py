"""The release workflow attests the wheel it attaches, so a downloaded spooler_any.whl can be traced to this
repository with `gh attestation verify spooler_any.whl -R bloodf/spooler`."""

import unittest
from pathlib import Path

WORKFLOWS = Path(__file__).resolve().parents[1] / ".github" / "workflows"
RELEASE = (WORKFLOWS / "release.yml").read_text("utf-8")
PUBLISH = (WORKFLOWS / "publish-orcacloud.yml").read_text("utf-8")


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



class PublishWorkflowTest(unittest.TestCase):
    """SPL-091: Orca Cloud gets the attested release asset, checked first, and never a pre-release."""

    def test_the_release_asset_is_downloaded_verified_and_sent(self):
        download = PUBLISH.index('gh release download "$TAG" -p spooler_any.whl')
        verify = PUBLISH.index("gh attestation verify spooler_any.whl -R bloodf/spooler")
        self.assertLess(download, verify)
        self.assertLess(verify, PUBLISH.index('-F "files=@spooler_any.whl"'))
        self.assertNotIn("scripts/build.py", PUBLISH)
        self.assertNotIn("dist/spooler_any.whl", PUBLISH)

    def test_pre_releases_are_not_published(self):
        self.assertIn("if: ${{ !github.event.release.prerelease }}", PUBLISH)


class PageTestsAreManual(unittest.TestCase):
    """SPL-090: the headless-Chrome page tests run only from a manual workflow."""

    def test_no_automatic_workflow_sets_up_chrome(self):
        for name in ("ci.yml", "release.yml", "publish-orcacloud.yml"):
            with self.subTest(workflow=name):
                self.assertNotIn("setup-chrome", (WORKFLOWS / name).read_text("utf-8"))

    def test_the_page_workflow_is_manual_only(self):
        page = (WORKFLOWS / "page-tests.yml").read_text("utf-8")
        on = page.split("\non:", 1)[1].split("\npermissions:", 1)[0]
        self.assertEqual(on.strip(), "workflow_dispatch:")
        self.assertIn('PAGE_TESTS: "1"', page)
        self.assertIn("setup-chrome", page)


if __name__ == "__main__":
    unittest.main()
