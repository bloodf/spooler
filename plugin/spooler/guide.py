# Spooler - Spoolman inventory for OrcaSlicer, a fork of Spoolio
# Copyright (C) 2026 Dan J Moore
# Copyright (C) 2026 Heitor Ramon Ribeiro and Spooler contributors
# SPDX-License-Identifier: GPL-3.0-only

"""Spooler's setup guide, on the foundation's start wizard (wizard.py): a short guide in a window of its own, opened
once right after install when nothing is set up yet, and again from Plugins > Run or Settings. Local network only."""

import re
import urllib.parse

import orca

from . import (
    wizard as _wizard,  # the foundation's start wizard (python/wizard.py, copied by embed_ui.py)
)

GUIDE_ID = "spooler"
GUIDE_VERSION = 1   # raise it to show the guide again to everyone who finished or skipped this one
OPEN_DELAY = _wizard.OPEN_DELAY
COMPANIONS = ["u1control", "kobracontrol"]
_guide: dict = {"wizard": None}

# Every text the guide shows, worded by Spooler (the wizard's own words, Next, Back and so on, come with it).
TEXTS = (
    "Set up Spooler",
    "Connect Spoolman",
    "Spooler reads your spools from Spoolman, a small inventory server on your network. Type the address you open it at.",
    "Spoolman address",
    "Spooler checks it in the next step.",
    "Check Spoolman",
    "Spooler asks Spoolman for its version. Nothing is changed in Spoolman.",
    "Spoolman answers at {url}",
    "Spoolman version {version}",
    "Printers",
    "U1 Control and Kobra Control run the Snapmaker U1 and the Anycubic Kobra from OrcaSlicer. With one of them, "
    "Spooler shows its printer's slots and spool links, and that plugin shows Spooler's stock.",
    "Other printers",
    "Spooler also reads printers on your network from your printer presets' addresses: Klipper (Moonraker), Elegoo "
    "CANVAS, Anycubic in LAN mode, PrusaLink and OctoPrint. Check them, or add one, in Spooler's Printer tab.",
    "All set",
    "Your spools show in the Spooler tab. Change any of this later in Settings, or run this guide again from "
    "Plugins > Run.",
    "Type Spoolman's address, like http://192.0.2.10:7912.",
    "Could not save the settings.",
    "Opened Spooler's setup guide.",
    "Spooler's setup guide is already open.",
)


def spec() -> dict:
    """The guide, in the current language."""
    tr = _i18n.tr
    return {"id": GUIDE_ID, "version": GUIDE_VERSION, "title": tr("Set up Spooler"), "steps": [
        {"id": "spoolman", "kind": "form", "title": tr("Connect Spoolman"), "load": "spoolman_values", "save": "spoolman_save",
         "body": tr("Spooler reads your spools from Spoolman, a small inventory server on your network. Type the "
                    "address you open it at."),
         "fields": [{"key": "url", "kind": "text", "required": True, "label": tr("Spoolman address"),
                     "placeholder": _core.DEFAULT_SPOOLMAN_URL, "help": tr("Spooler checks it in the next step.")}]},
        {"id": "spoolman_check", "kind": "check", "title": tr("Check Spoolman"), "action": "spoolman_check",
         "optional": True, "body": tr("Spooler asks Spoolman for its version. Nothing is changed in Spoolman.")},
        {"id": "printers", "kind": "companions", "title": tr("Printers"), "ids": list(COMPANIONS),
         "body": tr("U1 Control and Kobra Control run the Snapmaker U1 and the Anycubic Kobra from OrcaSlicer. With one "
                    "of them, Spooler shows its printer's slots and spool links, and that plugin shows Spooler's stock.")},
        {"id": "sources", "kind": "info", "title": tr("Other printers"),
         "body": tr("Spooler also reads printers on your network from your printer presets' addresses: Klipper "
                    "(Moonraker), Elegoo CANVAS, Anycubic in LAN mode, PrusaLink and OctoPrint. Check them, or add one, "
                    "in Spooler's Printer tab.")},
        {"id": "done", "kind": "done", "title": tr("All set"),
         "body": tr("Your spools show in the Spooler tab. Change any of this later in Settings, or run this guide "
                    "again from Plugins > Run.")},
    ]}


MASK = "••••••"   # stands for the saved password in the guide's address field (SPL-116)


def _masked(url: str) -> str:
    """The address with its password replaced by MASK: the field never shows it in clear (screen sharing, screenshots)."""
    try:
        parts = urllib.parse.urlsplit(url)
        if parts.password is None:
            return url
    except ValueError:
        return url
    user, _, host = parts.netloc.rpartition("@")
    return urllib.parse.urlunsplit(parts._replace(netloc=f"{user.partition(':')[0]}:{MASK}@{host}"))


def spoolman_values(args: dict) -> dict:
    return {"ok": True, "data": {"values": {"url": _masked(_core.get_settings().get("spoolman_url") or "")}}}


def spoolman_save(args: dict) -> dict:
    """Save the typed address as the spool source: http or https, with a host. Nothing is sent to it here."""
    values = args.get("values") if isinstance(args.get("values"), dict) else {}
    url = _sources.clean_url(values.get("url") if isinstance(values.get("url"), str) else "")
    # No scheme ("192.168.1.5:7912", "spoolman.local:7912", the way most people type it): http (SPL-068).
    if url and not re.match(r"[a-z][a-z0-9+.-]*:(?!\d)", url, re.I):
        url = "http://" + url
    settings = _core.get_settings()
    saved = settings.get("spoolman_url") or ""
    if MASK in url:   # the password left as shown (host or user maybe edited): the saved one stands
        try:
            password = urllib.parse.urlsplit(saved).password
        except ValueError:
            password = None
        url = url.replace(MASK, password or "", 1)
    try:
        parts = urllib.parse.urlsplit(url)
        usable = parts.scheme in ("http", "https") and bool(parts.hostname)
    except ValueError:
        usable = False
    if not usable:
        return {"ok": False, "text": _i18n.tr("Type Spoolman's address, like http://192.0.2.10:7912.")}
    # A Bambu Cloud user keeps Bambu Cloud as the source: the address is kept for when they switch (owner, SPL-068).
    keep_bambu = _sources.parse_source(settings.get("spool_source")) == "bambu"
    if not _core.update_settings({"spoolman_url": url} if keep_bambu else {"spool_source": "spoolman", "spoolman_url": url}):
        return {"ok": False, "text": _i18n.tr("Could not save the settings.")}
    _core._spool_cache["time"] = float("-inf")   # the open tab reads the new source at once
    post = _live_updates._ws["post"]   # the open Spooler tab: leave the first-run Settings view and list the spools
    if post is not None:
        try:
            post({"type": "show_view", "view": "main"})
        except Exception as exc:   # closed meanwhile
            _core.log.debug("Could not tell the Spooler tab about the new address: %s", exc)
        _live_updates._ws_notify()
    return {"ok": True}


def spoolman_check(args: dict) -> dict:
    """One row: whether Spoolman answers at the saved address (its version, else why not)."""
    url = _sources.clean_url(_core.get_settings().get("spoolman_url"))
    info = _sources.ping(url)
    _sources.heard(url, info.get("ok"), info.get("version") if info.get("ok") else info.get("error"), sure=True)
    shown = _core.split_auth(url)[0]   # never the user name and password
    detail = _i18n.tr("Spoolman version {version}", version=info.get("version") or "") if info.get("ok") else info.get("error") or ""
    return {"ok": True, "data": {"rows": [{"label": _i18n.tr("Spoolman answers at {url}", url=shown),
                                           "ok": bool(info.get("ok")), "detail": str(detail)}]}}


def guide_asks() -> dict:
    """Run by the guide on the thread its message came on, before the action's worker: OrcaSlicer asks about a new
    Spoolman address only there."""
    def typed(args: dict) -> None:
        values = args.get("values") if isinstance(args.get("values"), dict) else {}
        url = _sources.clean_url(values.get("url") if isinstance(values.get("url"), str) else "")
        if url:
            _core.ask_origin(url)

    def saved(args: dict) -> None:
        url = _sources.clean_url(_core.get_settings().get("spoolman_url"))
        if url:
            _core.ask_origin(url)
    return {"spoolman_save": typed, "spoolman_check": saved}


def actions() -> dict:
    return {"spoolman_values": spoolman_values, "spoolman_save": spoolman_save, "spoolman_check": spoolman_check}


def _open(url: str) -> None:
    """A companion's Open or Get link (an Orca Cloud listing or a local page, checked by the wizard), in the system
    browser through Spooler's own opener. Raises when nothing opened: the guide then shows the address."""
    if not _plate_check.open_url(url, notify=False):
        raise OSError("no browser could be launched")


def _make() -> "_wizard.Wizard":
    w = _wizard.Wizard(spec(), orca.host.ui, str(_core.DATA_DIR / "wizard.json"), actions=actions(),
                       mesh=_peers._peer.get("mesh"), lang=_tab.text_language(), theme="auto",   # light or dark as the system is, like Spooler's page
                       log=_core.log.warning, before=guide_asks(), open_url=_open)
    _guide["wizard"] = w
    return w


def activate():
    """At activation (register_capabilities, after the permissions are declared): open the guide once, right after
    install, while nothing is set up (no source, and not finished in Spooler's earlier in-page guide). Returns its
    thread."""
    w = _make()
    w.ready()
    return w.activate(needs_setup=_core.wizard_pending, delay=OPEN_DELAY)


def open_guide() -> bool:
    """Show the guide now (Plugins > Run, Settings). False when it is already open."""
    w = _guide["wizard"]
    if w is None or w.lang != _tab.text_language():   # the language changed in Settings: the guide follows it
        if w is not None:
            w.close()
        w = _make()
    w.ready()
    w.mesh = _peers._peer.get("mesh") or w.mesh
    try:
        return w.open()
    except Exception:  # noqa: BLE001 - a host without windows: say so in the log, never fail the caller
        _core.log.exception("Could not open the setup guide")
        return False


def close_guide() -> None:
    """Plugin unload: the guide's window goes with it."""
    w = _guide["wizard"]
    if w is not None:
        w.close()


def attach(mesh) -> None:
    """Spooler joined (or left) the plugin mesh: the guide's companions step and its done state follow it."""
    w = _guide["wizard"]
    if w is not None:
        w.mesh = mesh


# Modules used only when a function runs, imported last: they may import this one in turn.
from . import core as _core  # noqa: E402
from . import i18n as _i18n  # noqa: E402
from . import live_updates as _live_updates  # noqa: E402
from . import peers as _peers  # noqa: E402
from . import plate_check as _plate_check  # noqa: E402
from . import sources as _sources  # noqa: E402
from . import tab as _tab  # noqa: E402
