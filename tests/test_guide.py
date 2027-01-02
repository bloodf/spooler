"""Spooler's setup guide on the foundation's start wizard (wizard.py): a window of its own, opened once right after
install when nothing is set up yet, and again from Plugins > Run or Settings. Steps: the Spoolman address and its
check, the printer plugins it works with (through the plugin mesh), the other printers it reads, done."""

import json
import tempfile
import time
import types
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()
core, guide = sp._core, sp._guide


class FakeWindow:
    def __init__(self, html, **kwargs):
        self.html, self.kwargs, self.posted, self.open = html, kwargs, [], True

    def is_open(self):
        return self.open

    def post(self, message):
        self.posted.append(message)

    def close(self):
        self.open = False
        self.kwargs["on_close"]()


class GuideCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.settings = {}
        self.windows = []
        ui = types.SimpleNamespace(create_window=lambda html, **kw: self.windows.append(FakeWindow(html, **kw)) or self.windows[-1],
                                   message=mock.Mock())
        for patch in (mock.patch.object(core, "DATA_DIR", self.dir),
                      mock.patch.object(core, "get_settings", lambda: dict(self.settings)),
                      mock.patch.object(core, "update_settings", side_effect=lambda ch: self.settings.update(ch) or True),
                      mock.patch.object(orca.host, "ui", ui, create=True),
                      mock.patch.object(guide, "OPEN_DELAY", 0.0)):
            patch.start()
            self.addCleanup(patch.stop)
        guide._guide.update(wizard=None)
        self.addCleanup(guide._guide.update, wizard=None)

    def activate(self):
        thread = guide.activate()
        thread.join(5)

    def page_spec(self):
        boot = self.windows[-1].html.split("var B=", 1)[1].split(",S=B.spec.steps", 1)[0]
        return json.loads(boot.replace("\\u003c", "<").replace("\\u003e", ">").replace("\\u0026", "&"))["spec"]


class Spec(GuideCase):
    def test_the_steps_are_the_shared_wizards(self):
        spec = sp._wizard.validate(guide.spec(), guide.actions())
        self.assertEqual([(s["id"], s["kind"]) for s in spec["steps"]],
                         [("spoolman", "form"), ("spoolman_check", "check"), ("printers", "companions"),
                          ("sources", "info"), ("done", "done")])
        printers = spec["steps"][2]
        self.assertEqual(printers["ids"], ["u1control", "kobracontrol"])
        self.assertNotIn("bambu", json.dumps(spec).lower(), "local network only: no cloud step")

    def test_the_guide_follows_the_system_theme(self):
        """Spooler's page follows the system's light or dark (prefers-color-scheme); the guide window does too."""
        self.activate()
        html = self.windows[-1].html
        self.assertEqual(guide._guide["wizard"].theme, "auto")
        self.assertIn("prefers-color-scheme", html)

    def test_every_guide_text_is_translated(self):
        texts = sp._i18n._TEXTS
        for lang in ("pt-BR", "es", "de", "zh-CN", "pl", "ru", "fr", "tr"):
            with self.subTest(lang=lang), mock.patch.object(sp._tab, "text_language", return_value=lang):
                english = json.dumps(guide.spec())
                self.assertTrue(all(key in texts[lang] for key in guide.TEXTS), [k for k in guide.TEXTS if k not in texts[lang]])
                self.assertTrue(english)


class OpensRightAfterInstall(GuideCase):
    def test_opens_once_when_nothing_is_set_up(self):
        self.activate()
        self.assertEqual(len(self.windows), 1)
        self.assertEqual([s["id"] for s in self.page_spec()["steps"]][0], "spoolman")

    def test_never_opens_when_spoolman_is_set_up(self):
        self.settings.update(spool_source="spoolman", spoolman_url="http://192.0.2.10:7912")
        self.activate()
        self.assertEqual(self.windows, [])

    def test_never_opens_for_someone_who_finished_the_old_guide(self):
        self.settings.update(wizard_done=True)
        self.activate()
        self.assertEqual(self.windows, [])

    def test_finished_or_skipped_it_never_opens_by_itself_again(self):
        self.activate()
        self.windows[-1].close()   # closing the window skips it
        self.assertTrue(json.loads((self.dir / "wizard.json").read_text())["skipped"])
        guide._guide.update(wizard=None)
        self.activate()
        self.assertEqual(len(self.windows), 1)

    def test_plugins_run_opens_it_any_time(self):
        self.settings.update(spool_source="spoolman", spoolman_url="http://192.0.2.10:7912")
        result = run(sp.SpoolerSetupGuide().execute())
        self.assertEqual(result[0], "success")
        self.assertEqual(len(self.windows), 1)
        run(sp.SpoolerSetupGuide().execute())
        self.assertEqual(len(self.windows), 1, "already open: not a second window")

    def test_settings_button_opens_it_in_the_tab_and_the_window(self):
        page = sp.SpoolerPage()
        page.post_message = lambda data: None
        page.on_message({"type": "open_guide", "view": "settings"})
        self.assertEqual(len(self.windows), 1)
        self.windows[-1].open = False
        win = sp.SpoolerWindow()
        win._settings_window = types.SimpleNamespace(is_open=lambda: True, post=lambda d: None)
        win._on_settings({"type": "open_guide"})
        self.assertEqual(len(self.windows), 2)


class Actions(GuideCase):
    def test_the_address_form_starts_from_the_saved_one(self):
        self.settings.update(spoolman_url="http://192.0.2.10:7912")
        self.assertEqual(guide.actions()["spoolman_values"]({}), {"ok": True, "data": {"values": {"url": "http://192.0.2.10:7912"}}})

    def test_a_saved_password_is_masked_and_kept_when_left_as_shown(self):
        """SPL-116"""
        self.settings.update(spoolman_url="http://me:s3cret@192.0.2.10:7912")
        shown = guide.actions()["spoolman_values"]({})["data"]["values"]["url"]
        self.assertNotIn("s3cret", shown)
        self.assertTrue(guide.actions()["spoolman_save"]({"values": {"url": shown}})["ok"])
        self.assertEqual(self.settings["spoolman_url"], "http://me:s3cret@192.0.2.10:7912")
        moved = shown.replace("192.0.2.10", "192.0.2.11")
        self.assertTrue(guide.actions()["spoolman_save"]({"values": {"url": moved}})["ok"])
        self.assertEqual(self.settings["spoolman_url"], "http://me:s3cret@192.0.2.11:7912")
        self.assertTrue(guide.actions()["spoolman_save"]({"values": {"url": "http://me:new@192.0.2.11:7912"}})["ok"])
        self.assertEqual(self.settings["spoolman_url"], "http://me:new@192.0.2.11:7912")

    def test_saving_an_address(self):
        save = guide.actions()["spoolman_save"]
        for bad in ("", "  ", "file:///etc", "http://"):
            with self.subTest(bad=bad):
                out = save({"values": {"url": bad}})
                self.assertFalse(out["ok"])
                self.assertTrue(out["text"])
        self.assertEqual(self.settings, {})
        self.assertTrue(save({"values": {"url": " http://192.0.2.10:7912/ "}})["ok"])
        self.assertEqual((self.settings["spool_source"], self.settings["spoolman_url"]), ("spoolman", "http://192.0.2.10:7912"))

    def test_an_address_without_http_and_a_bambu_source_kept(self):
        """SPL-068: "host:port" is read as http://host:port; a Bambu Cloud user keeps Bambu Cloud as the source."""
        self.settings.update(spool_source="bambu")
        self.assertTrue(guide.actions()["spoolman_save"]({"values": {"url": "192.0.2.10:7912"}})["ok"])
        self.assertEqual(guide.spoolman_save({"values": {"url": "spoolman.local:7912"}}), {"ok": True})
        self.assertEqual(self.settings["spoolman_url"], "http://spoolman.local:7912")
        guide.spoolman_save({"values": {"url": "192.0.2.10:7912"}})
        self.assertEqual((self.settings["spool_source"], self.settings["spoolman_url"]), ("bambu", "http://192.0.2.10:7912"))

    def test_a_saved_address_takes_the_open_tab_to_its_spools(self):
        """SPL-038: the first-run tab leaves its empty Settings form and reads the new address."""
        posted = []
        with mock.patch.dict(sp._live_updates._ws, {"post": posted.append}):
            self.assertTrue(guide.actions()["spoolman_save"]({"values": {"url": "http://192.0.2.10:7912"}})["ok"])
        self.assertEqual(posted, [{"type": "show_view", "view": "main"}, {"type": "spool_changed"}])

    def test_the_check_says_whether_spoolman_answers(self):
        self.settings.update(spool_source="spoolman", spoolman_url="http://192.0.2.10:7912")
        check = guide.actions()["spoolman_check"]
        with mock.patch.object(sp, "ping", return_value={"ok": True, "version": "0.22.1"}):
            out = check({})
        self.assertEqual((out["ok"], out["data"]["rows"][0]["ok"]), (True, True))
        self.assertIn("0.22.1", out["data"]["rows"][0]["detail"])
        with mock.patch.object(sp, "ping", return_value={"ok": False, "error": "Spoolman at http://192.0.2.10:7912 refused"}):
            out = check({})
        self.assertEqual((out["ok"], out["data"]["rows"][0]["ok"]), (True, False))
        self.assertIn("refused", out["data"]["rows"][0]["detail"])

    def test_the_printers_step_shows_u1_and_kobra_through_the_mesh(self):
        reg = sp._mesh._registry()
        self.addCleanup(lambda: setattr(reg, "entries", {}))
        reg.entries = {"u1control": {"mesh": 1, "id": "u1control", "name": "U1 Control", "version": "0.32.0",
                                     "session": "u", "ts": time.time(), "caps": {}, "printers": [], "page": {"kind": "tab"},
                                     "wizard": {}}}
        self.activate()
        w = guide._guide["wizard"]
        w.mesh = sp._mesh.Mesh("spooler", "Spooler", sp.PLUGIN_VERSION, str(self.dir))
        w._companions("printers")
        rows = {r["id"]: r["state"] for r in self.windows[-1].posted[-1]["wizard"]["rows"]}
        self.assertEqual(rows, {"u1control": "running", "kobracontrol": "absent"})

    def test_the_printers_step_never_reads_orcaslicers_install_state(self):
        """OrcaSlicer refuses plugins .install_state.json (and shows the plugin as blocked); the mesh of foundation
        5.20 read it, so every companion showed as not installed. A companion not loaded is "absent" now."""
        plugin = self.dir / "orca_plugins" / "kobracontrol"
        plugin.mkdir(parents=True)
        (plugin / ".install_state.json").write_text('{"plugin_name": "Kobra Control", "installed_version": "1.0", "enabled": true}')
        opened = []
        import sys
        hook_on = [True]
        sys.addaudithook(lambda event, args: opened.append(str(args[0])) if hook_on[0] and event == "open" and args else None)
        self.addCleanup(hook_on.__setitem__, 0, False)
        self.activate()
        w = guide._guide["wizard"]
        w.mesh = sp._mesh.Mesh("spooler", "Spooler", sp.PLUGIN_VERSION, str(self.dir))
        w._companions("printers")
        hook_on[0] = False
        self.assertEqual([p for p in opened if ".install_state" in p], [])
        self.assertEqual(w.mesh.installed(), {})
        rows = {r["id"]: r["state"] for r in self.windows[-1].posted[-1]["wizard"]["rows"]}
        self.assertEqual(rows["kobracontrol"], "absent")


class OldGuideRemoved(unittest.TestCase):
    def test_the_page_no_longer_carries_its_own_guide(self):
        self.assertFalse((Path(__file__).resolve().parent.parent / "ui" / "src" / "settings" / "SetupWizard.vue").exists())
        self.assertNotIn("wizard", sp.settings_boot("", 100))


def run(coroutine):
    import asyncio
    return asyncio.run(coroutine)


if __name__ == "__main__":
    unittest.main()
