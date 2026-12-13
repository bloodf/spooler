#!/usr/bin/env python3
"""Fail if the plugin's version numbers disagree, or don't match a release tag.

The PEP 723 block is in plugin/spooler/__init__.py, PLUGIN_VERSION in plugin/spooler/core.py, and the page's in
ui/package.json and ui/package-lock.json (its own and its root package's). With a tag, the CHANGELOG must also have a
dated section for it.

    python scripts/check_version.py            # consistency only
    python scripts/check_version.py v0.2.0     # also require the tag to match and a dated CHANGELOG section
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / "plugin" / "spooler"
PLUGIN = PACKAGE / "__init__.py"   # the PEP 723 block: name, version, description
CORE = PACKAGE / "core.py"         # PLUGIN_VERSION, which the plugin reports
UI_PACKAGE = ROOT / "ui" / "package.json"
UI_LOCK = ROOT / "ui" / "package-lock.json"
CHANGELOG = ROOT / "CHANGELOG.md"


def read_versions(text, core_text):
    meta = re.search(r'^# version = "([^"]+)"', text, re.M)
    const = re.search(r'^PLUGIN_VERSION = "([^"]+)"', core_text, re.M)
    return (meta.group(1) if meta else None, const.group(1) if const else None)


def ui_versions(package_text, lock_text):
    """{place: version} of the page: package.json, the lockfile, and the lockfile's root package."""
    package, lock = json.loads(package_text), json.loads(lock_text)
    return {"ui/package.json": package.get("version"), "ui/package-lock.json": lock.get("version"),
            'ui/package-lock.json packages[""]': (lock.get("packages") or {}).get("", {}).get("version")}


def dated_section(changelog_text, version):
    return re.search(rf"^## \[{re.escape(version)}\] - \d{{4}}-\d{{2}}-\d{{2}}\s*$", changelog_text, re.M) is not None


def problems(argv, plugin_text, core_text, package_text, lock_text, changelog_text):
    """What disagrees, as sentences; empty when all is well."""
    meta, const = read_versions(plugin_text, core_text)
    if not meta or not const:
        return ["could not find both the PEP 723 version and PLUGIN_VERSION"]
    out = [] if meta == const else [f"metadata says {meta}, PLUGIN_VERSION says {const}"]
    out += [f"{place} says {found}, the plugin {meta}" for place, found in ui_versions(package_text, lock_text).items()
            if found != meta]
    if len(argv) > 1:
        if argv[1].lstrip("v") != meta:
            out.append(f"tag {argv[1]!r} does not match plugin version {meta!r}")
        elif not dated_section(changelog_text, meta):
            out.append(f"CHANGELOG.md has no dated section '## [{meta}] - YYYY-MM-DD'")
    return out


def main(argv):
    found = problems(argv, PLUGIN.read_text(encoding="utf-8"), CORE.read_text(encoding="utf-8"),
                     UI_PACKAGE.read_text(encoding="utf-8"), UI_LOCK.read_text(encoding="utf-8"),
                     CHANGELOG.read_text(encoding="utf-8"))
    if found:
        sys.exit("error: " + "; ".join(found))
    print(f"version {read_versions(PLUGIN.read_text(encoding='utf-8'), '')[0]} ok")


if __name__ == "__main__":
    main(sys.argv)
