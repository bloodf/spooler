"""The privacy text names every outside service the plugin contacts (SPL-018)."""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
HOST = re.compile(r'"https://(api\.[a-z0-9.-]+)')


class PrivacyDocsTest(unittest.TestCase):
    def test_every_api_host_is_named_in_security_md(self):
        security = (ROOT / "SECURITY.md").read_text(encoding="utf-8").lower()
        hosts = set()
        for path in (ROOT / "plugin" / "spooler").glob("*.py"):
            if path.name != "i18n.py":
                hosts.update(HOST.findall(path.read_text(encoding="utf-8")))
        self.assertTrue(hosts)
        for host in sorted(hosts):
            brand = host.split(".")[-2]   # api.github.com -> github, api.bambulab.cn -> bambulab (named "Bambu Cloud")
            self.assertTrue(host in security or brand in security or brand.replace("lab", "") in security, host)

    def test_open_filament_database_is_in_every_privacy_list(self):
        for name in ("SECURITY.md", "README.md", "docs/orca-cloud-description.md"):
            self.assertIn("openfilamentdatabase.org", (ROOT / name).read_text(encoding="utf-8"), name)


if __name__ == "__main__":
    unittest.main()
