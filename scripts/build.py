#!/usr/bin/env python3
"""Build the plugin Orca Cloud publishes into dist/: one pure-Python wheel, spooler_any.whl.

The wheel holds the package `spooler` as it is in plugin/spooler/: its modules (__init__.py and one module per domain)
and the compiled page as a plain file (app.html, written by scripts/embed_ui.py). It runs on
every OS, so the release is one universal file ("any" is Orca Cloud's suffix for every platform). OrcaSlicer takes the
name and version from METADATA. Every file is dated with the commit it is built from (SOURCE_DATE_EPOCH when set), so
equal sources give equal bytes and each release dates its files anew: Python reuses a cached .pyc when a module's date
and size match, so one fixed date for every release ran an older release's code after an update (#242).

    python scripts/build.py
"""

import base64
import hashlib
import os
import re
import shutil
import subprocess
import sys
import time
import zipfile
from pathlib import Path

import check_version

ROOT = Path(__file__).resolve().parent.parent
DIST = ROOT / "dist"
PACKAGE = ROOT / "plugin" / "spooler"
PAGE = PACKAGE / "app.html"
LICENSE_FILES = ("LICENSE", "NOTICE.md")
FOUNDATION = ROOT / "ui" / "node_modules" / "@orca-plugins" / "ui-foundation"
# The foundation's Python modules Spooler ships (copied by scripts/embed_ui.py) and the page's third-party parts named
# in NOTICE.md. Their licences go into the dist-info next to Spooler's own.
VENDORED = ("filmatch.py", "mesh.py", "wizard.py")
UI_NOTICES = ("AriaHidden", "Clsx", "FloatingUI", "Lucide", "Manrope", "Ohash", "RekaUI", "TailwindCSS", "TailwindMerge",
              "TanStackVirtual", "Vue", "VueUse")


def build():
    check_version.main(["build.py"])
    text = check_version.PLUGIN.read_text(encoding="utf-8")
    if not PAGE.exists():
        sys.exit(f"error: {PAGE.relative_to(ROOT)} missing; run `npm ci && npm run build` in ui/")
    if DIST.exists():
        shutil.rmtree(DIST)
    DIST.mkdir()
    modules = {f"spooler/{f.name}": f.read_bytes() for f in sorted(PACKAGE.glob("*.py"))}
    out = build_wheel(text, {**modules, "spooler/app.html": PAGE.read_bytes()}, foundation_licenses())
    print(f"built {out.relative_to(ROOT)}")


def _lf(path):
    """A text file with LF line ends (a git checkout on Windows may give CRLF): the same bytes on every OS."""
    return path.read_bytes().replace(b"\r\n", b"\n")


def foundation_licenses():
    """The licence files of the installed @orca-plugins/ui-foundation (the version ui/package-lock.json pins): its own
    MIT licence as Orca-UI-Foundation.txt, for the modules and page code it provides, and every third-party licence it
    carries for the page. Stops the build when one is missing or a shipped module isn't that version's copy."""
    needed = [FOUNDATION / "LICENSE"] + [FOUNDATION / "licenses" / f"{name}.txt" for name in UI_NOTICES]
    needed += [FOUNDATION / "python" / name for name in VENDORED]
    missing = [path.relative_to(FOUNDATION).as_posix() for path in needed if not path.is_file()]
    if missing:
        sys.exit("error: @orca-plugins/ui-foundation lacks " + ", ".join(missing) + "; run `npm ci --ignore-scripts` in ui/")
    for name in VENDORED:
        if _lf(PACKAGE / name) != _lf(FOUNDATION / "python" / name):
            sys.exit(f"error: plugin/spooler/{name} differs from the installed ui-foundation; run `npm run build` in ui/")
    return {"Orca-UI-Foundation.txt": _lf(FOUNDATION / "LICENSE"),
            **{path.name: _lf(path) for path in sorted((FOUNDATION / "licenses").glob("*.txt"))}}


def _header(text, key):
    found = re.search(rf'^# {key} = "([^"]*)"', text, re.M)
    return found.group(1) if found else ""


def source_date():
    """The wheel's file date as a zip date_time: SOURCE_DATE_EPOCH when set, else the time of the commit built."""
    epoch = os.environ.get("SOURCE_DATE_EPOCH") or subprocess.run(
        ["git", "log", "-1", "--format=%ct"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    if not epoch.isdigit():
        sys.exit("error: no commit date to give the wheel's files; build from a git checkout or set SOURCE_DATE_EPOCH")
    return time.gmtime(int(epoch))[:6]


def _record_line(name, data):
    digest = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b"=").decode()
    return f"{name},sha256={digest},{len(data)}"


def build_wheel(text, package, licenses):
    """One pure-Python wheel (py3-none-any) for every OS: the package's files, then the dist-info with the licences."""
    version = _header(text, "version")
    dist_info = f"spooler-{version}.dist-info"
    files = {
        **package,
        f"{dist_info}/METADATA": (
            "Metadata-Version: 2.1\n"
            f"Name: {_header(text, 'name')}\n"
            f"Version: {version}\n"
            f"Summary: {_header(text, 'description')}\n"
            f"Author: {_header(text, 'author')}\n"
            "License: GPL-3.0-only\n"
            "Requires-Python: >=3.12\n"
        ).encode("utf-8"),
        f"{dist_info}/WHEEL": (
            "Wheel-Version: 1.0\nGenerator: spooler build.py\nRoot-Is-Purelib: true\nTag: py3-none-any\n"
        ).encode("utf-8"),
        f"{dist_info}/top_level.txt": b"spooler\n",
        # GPL-3.0 section 4: the licence goes with every copy, and the fork notice with it.
        **{f"{dist_info}/licenses/{name}": (ROOT / name).read_bytes() for name in LICENSE_FILES},
        # MIT and the page's other licences: the full texts go with the copies of the code they cover.
        **{f"{dist_info}/licenses/{name}": data for name, data in licenses.items()},
    }
    record = [_record_line(name, data) for name, data in files.items()] + [f"{dist_info}/RECORD,,"]
    files[f"{dist_info}/RECORD"] = ("\n".join(record) + "\n").encode("utf-8")
    out = DIST / "spooler_any.whl"
    date = source_date()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as wheel:
        for name, data in files.items():
            info = zipfile.ZipInfo(name, date_time=date)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16  # rw-r--r--, or some tools unpack it unreadable
            wheel.writestr(info, data)
    return out


if __name__ == "__main__":
    build()
