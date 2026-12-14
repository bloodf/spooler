"""scripts/check-privacy.sh catches what it is meant to catch, and lets the documented placeholders through (SPL-094).
Each case runs in a throwaway git repository; the last test runs it on this repository's own tree."""

import shutil
import struct
import subprocess
import tempfile
import unittest
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "check-privacy.sh"
# Split so this file never matches the script itself.
LEAKS = (
    "C:" "\\Users\\bob\\AppData",
    "-----BEGIN " "RSA PRIVATE KEY-----",
    "gh" "p_abcdefghijklmnopqrstuvwxyz0123456789",
    "mac 00:1A:2b:" "3c:4D:5e",
    "e" "yJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.e" "yJzdWIiOiIxIn0.sig",
    "printer at 192." "168.7.20",
    "printer at 172." "20.1.4",
    "printer at 10." "4.0.12",
    '{"sn": "01P00A' '123456789"}',
    "serial = 0309DA" "4B1234567",
)
CLEAN = (
    "https://users.example.com/x C:\\Users\\<name>\\x fe80::1:2:3:4:5:6",
    "printer-1 192.0.2.10 10.0.0.5 192.168.1.50:7125 10.1.2.3 v10.2.1 Python 3.10.12",
    'SERIAL = "F01TESTSERIAL00" sha 3d3c42e5aac5ba805825da76410c181273ba90b1',
    "mount /home/app/ in the container",
)


def png(*chunks: tuple[bytes, bytes]) -> bytes:
    def chunk(kind, data):
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data))
    head = chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 0, 0, 0, 0))
    return b"\x89PNG\r\n\x1a\n" + head + b"".join(chunk(k, d) for k, d in chunks) + chunk(b"IEND", b"")


class PrivacyCheck(unittest.TestCase):
    def setUp(self):
        self.repo = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.repo, True)
        (self.repo / "scripts").mkdir()
        shutil.copy(SCRIPT, self.repo / "scripts")
        self.git("init", "-q")
        self.commit("base")

    def git(self, *args):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                              cwd=self.repo, capture_output=True, text=True, check=True).stdout

    def commit(self, message, **files):
        for name, data in files.items():
            path = self.repo / name
            path.write_bytes(data) if isinstance(data, bytes) else path.write_text(data, "utf-8")
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)

    def check(self, *args):
        return subprocess.run(["sh", "scripts/check-privacy.sh", *args], cwd=self.repo, capture_output=True, text=True)

    def stage(self, name, data):
        path = self.repo / name
        path.write_bytes(data) if isinstance(data, bytes) else path.write_text(data, "utf-8")
        self.git("add", "-A")

    def test_leaks_in_files_fail(self):
        for text in LEAKS:
            with self.subTest(text=text):
                self.stage("sample.txt", text + "\n")
                self.assertEqual(self.check().returncode, 1)

    def test_placeholders_pass(self):
        for text in CLEAN:
            with self.subTest(text=text):
                self.stage("sample.txt", text + "\n")
                result = self.check()
                self.assertEqual(result.returncode, 0, result.stderr)

    def test_image_metadata_fails(self):
        self.stage("shot.png", png())
        self.assertEqual(self.check().returncode, 0, self.check().stderr)
        self.stage("shot.png", png((b"tEXt", b"Comment\x00my host")))
        self.assertEqual(self.check().returncode, 1)
        self.stage("shot.png", png())
        self.stage("pic.webp", b"RIFF" + struct.pack("<I", 20) + b"WEBP" + b"EXIF" + struct.pack("<I", 4) + b"MM\x00*")
        self.assertEqual(self.check().returncode, 1)

    def test_range_checks_commit_messages_and_lists_binaries(self):
        self.commit("add a picture", **{"pic.png": png()})
        result = self.check("HEAD~1..HEAD")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("pic.png", result.stdout)
        self.commit("found under " + LEAKS[0])
        self.assertEqual(self.check("HEAD~1..HEAD").returncode, 1)
        self.assertEqual(self.check().returncode, 0)   # without a range, messages are not read

    def test_this_repository_passes(self):
        result = subprocess.run(["sh", str(SCRIPT)], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)


if __name__ == "__main__":
    unittest.main()
