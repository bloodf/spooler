"""The release workflow attests the wheel it attaches, so a downloaded spooler_any.whl can be traced to this
repository with `gh attestation verify spooler_any.whl -R bloodf/spooler`."""

import json
import re
import unittest
from pathlib import Path

WORKFLOWS = Path(__file__).resolve().parents[1] / ".github" / "workflows"
RELEASE = (WORKFLOWS / "release.yml").read_text("utf-8")
PUBLISH = (WORKFLOWS / "publish-orcacloud.yml").read_text("utf-8")


def jobs(text: str) -> dict:
    """{job name: (its text, the permissions it runs with)}: the job's own permissions block, else the workflow's.
    Read by indentation: the workflows use two spaces per level (no YAML parser in the test environment)."""
    def block(lines, indent):
        out, inside = [], False
        for line in lines:
            if line == " " * indent + "permissions:":
                inside = True
            elif inside and line.startswith(" " * (indent + 2)) and line.strip():
                out.append(line.split("#")[0].strip())
            elif inside:
                break
        return out
    head, body = text.split("\njobs:\n", 1)
    default = block(head.splitlines(), 0)
    found, name, lines = {}, None, []
    for line in body.splitlines() + ["  end:"]:
        match = re.fullmatch(r"  ([A-Za-z0-9_-]+):", line)
        if match:
            if name:
                own = block(lines, 4)
                found[name] = ("\n".join(lines), own if any(l == "    permissions:" for l in lines) else default)
            name, lines = match.group(1), []
        else:
            lines.append(line)
    return found


ALL = {path.name: path.read_text("utf-8") for path in sorted(WORKFLOWS.glob("*.yml"))}
UNTRUSTED = ("npm ", "pip ", "unittest", "scripts/build.py", "setup-node", "setup-chrome")


class PinnedAndSplit(unittest.TestCase):
    """SPL-017: every action is pinned to a commit, and no job that runs npm, pip, the tests or the build holds a
    write permission or the OIDC token."""

    def test_every_action_is_pinned_to_a_commit_with_its_version(self):
        for name, text in ALL.items():
            for line in re.findall(r"(?m)^\s*(?:-\s+)?uses:.*$", text):
                with self.subTest(workflow=name, line=line.strip()):
                    self.assertRegex(line, r"uses: [\w.-]+/[\w./-]+@[0-9a-f]{40} # v\d+\.\d+\.\d+$")

    def test_jobs_that_run_code_hold_no_write_or_token(self):
        for name, text in ALL.items():
            for job, (body, permissions) in jobs(text).items():
                if any(word in body for word in UNTRUSTED):
                    with self.subTest(workflow=name, job=job):
                        self.assertEqual([p for p in permissions if p.endswith(": write")], [])

    def test_the_parser_sees_the_split(self):
        release = jobs(RELEASE)
        self.assertIn("contents: write", release["release"][1])
        self.assertEqual(release["build"][1], ["contents: read"])
        self.assertIn("id-token: write", jobs(PUBLISH)["publish"][1])

    def test_dependabot_is_gone_and_renovate_pins_digests(self):
        """SPL-135: Renovate alone updates the actions, and keeps their SHAs current."""
        root = WORKFLOWS.parents[1]
        self.assertFalse((root / ".github" / "dependabot.yml").exists())
        self.assertIn("helpers:pinGitHubActionDigests", json.loads((root / "renovate.json").read_text("utf-8"))["extends"])


class ReleaseWorkflowTest(unittest.TestCase):
    def test_permissions_allow_attesting(self):
        release = jobs(RELEASE)["release"][1]
        for permission in ("id-token: write", "attestations: write", "artifact-metadata: write"):
            self.assertIn(permission, release)

    def test_wheel_is_attested_after_the_build_and_before_the_release(self):
        attest = RELEASE.index("uses: actions/attest@")
        self.assertIn("subject-path: dist/spooler_any.whl", RELEASE[attest:attest + 200])
        self.assertLess(RELEASE.index("run: python scripts/build.py"), RELEASE.index("uses: actions/upload-artifact@"))
        self.assertLess(RELEASE.index("uses: actions/download-artifact@"), attest)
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
