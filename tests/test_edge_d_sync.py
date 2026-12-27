"""Lane d: spoolman_sync edges: settings text round trips, three-way merges with clashes, the pinned source
leaving Spoolman, the version unreadable, and the send entry points' refusals and failures."""

import threading
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()


class Text(unittest.TestCase):
    def test_text_values_round_trip(self):
        values = ['say "hi"', "back\\slash", "two\nlines\r", "semi;colon", ""]
        text = sp._orca_text(values, "filament_notes")
        self.assertEqual(sp.orca_items(text, "filament_notes"), values)
        self.assertEqual(sp.orca_items("", "filament_notes"), [""])
        self.assertEqual(sp._orca_text(["1", "2"], "nozzle_temperature"), "1,2")

    def test_same_values(self):
        self.assertTrue(sp._same(["0.03256789"], ["0.0325679", "0.0325679"]))
        self.assertTrue(sp._same(["99.5%"], ["99.5"]))
        self.assertFalse(sp._same(["1", "2"], ["1", "2", "3"]))
        self.assertFalse(sp._same(["a"], ["b"]))


class Merge(unittest.TestCase):
    def test_section_replaced_by_a_value_and_back(self):
        # a section turned into a plain value meanwhile: whole-value rules apply
        merged, clashes = sp.merge_settings({"*": "x"}, {"*": "y"}, {"*": "x"}, "P")
        self.assertEqual((merged, clashes), ({"*": "y"}, set()))
        merged, clashes = sp.merge_settings({"*": "x"}, {}, {"*": "x"}, "P")
        self.assertEqual((merged, clashes), ({}, set()))
        merged, clashes = sp.merge_settings({"*": "x"}, {"*": {"a": 1}}, {"*": "z"}, "P")
        self.assertEqual((merged, clashes), ({"*": "z"}, {"a"}))
        merged, clashes = sp.merge_settings({"*": "x"}, {"*": "y"}, {"*": "z"}, "P")
        self.assertEqual(clashes, {"*"})

    def test_removed_key_and_target_last(self):
        base = {"P": {"a": 1, "b": 2}, "*": {}}
        local = {"P": {"a": 1}, "*": {}}
        remote = {"P": {"a": 1, "b": 2}, "*": {"c": 3}}
        merged, clashes = sp.merge_settings(base, local, remote, "P")
        self.assertEqual(list(merged), ["*", "P"])
        self.assertEqual(merged["P"], {"a": 1})
        self.assertEqual(clashes, set())

    def test_new_empty_section_not_added(self):
        merged, _ = sp.merge_settings({}, {"Q": {"a": 1}}, {}, "P")
        self.assertEqual(merged, {"Q": {"a": 1}})
        merged, _ = sp.merge_settings({"Q": {"a": 1}}, {}, {}, "P")
        self.assertEqual(merged, {})


class Origin(unittest.TestCase):
    def test_pinned_source_that_is_not_spoolman(self):
        with mock.patch.object(sp, "origin_live", return_value=True):
            sp._op.origin = (sp.BAMBU_KEY, 1)
            self.addCleanup(setattr, sp._op, "origin", None)
            with self.assertRaises(sp.NotSent):
                sp.spoolman_call("GET", "info")

    def test_version_unreadable_and_odd(self):
        with mock.patch.object(sp, "current_origin", return_value=("http://v", 77)), mock.patch.dict(sp._versions, clear=True):
            with mock.patch.object(sp, "spoolman_call", side_effect=OSError("down")):
                self.assertIsNone(sp.spoolman_version())
                self.assertFalse(sp.spoolman_at_least((0, 1, 0)))
            with mock.patch.object(sp, "spoolman_call", return_value=["x"]):
                self.assertIsNone(sp.spoolman_version(fresh=True))
            with mock.patch.object(sp, "spoolman_call", return_value={"version": "v0.22.1-beta"}):
                self.assertEqual(sp.spoolman_version(fresh=True), (0, 22, 1))
            with mock.patch.object(sp, "spoolman_call", side_effect=sp.OriginChanged()), self.assertRaises(sp.OriginChanged):
                sp.spoolman_version(fresh=True)

    def test_send_refused_for_another_generation(self):
        with mock.patch.object(sp, "current_origin", return_value=("http://a", 5)), \
                mock.patch.dict(sp._profiles, {"gen": 4}), self.assertRaises(sp.OriginChanged):
            sp.send_changes("x", {}, {})

    def test_send_for_a_preset_no_longer_spoolers(self):
        with mock.patch.dict(sp._profiles, {"names": {}}), self.assertRaisesRegex(RuntimeError, "no longer"):
            sp._send_changes("gone", {}, {})


class Native(unittest.TestCase):
    def test_cost_per_kg_to_per_spool(self):
        self.assertEqual(sp.native_value("filament_cost", "25", {"weight": 750}), 18.75)
        self.assertIsNone(sp.native_value("filament_cost", "25", {"weight": 0}))
        self.assertIsNone(sp.native_value("filament_density", "0", {}))
        self.assertIsNone(sp.native_value("filament_density", "1.2,1.3", {}))
        self.assertEqual(sp.native_value("filament_density", "1.24", {}), 1.24)


class SendEntry(unittest.TestCase):
    def setUp(self):
        self.posted = []
        patch = mock.patch.dict(sp._auto, {"busy": False, "sent": None, "seen": None, "kept": {}, "loaded": {}, "hold": 0.0})
        patch.start()
        self.addCleanup(patch.stop)

    def test_refusals(self):
        with mock.patch.dict(sp._auto, {"busy": True}):
            sp.start_send(self.posted.append, ("n", {}), auto=True)
        with mock.patch.object(sp, "source", return_value="bambu"):
            sp.start_send(self.posted.append, ("n", {}))
        with mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(sp, "refresh_snapshot", return_value=None):
            sp.start_send(self.posted.append, ("n", {}))
        self.assertEqual([p["ok"] for p in self.posted], [False, False, False])
        self.assertIn("Already", self.posted[0]["text"])

    def test_chosen_without_changes(self):
        with mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(sp, "refresh_snapshot", return_value={}), \
                mock.patch.object(sp, "chosen_changes", side_effect=[("P", {}, ("f", "t")), ("P", {}, None)]):
            sp.start_send(self.posted.append, chosen={})
            sp.start_send(self.posted.append, chosen={})
        self.assertIn("match Spoolman", self.posted[0]["text"])
        self.assertTrue(self.posted[1]["ok"])

    def test_worker_failure_retries_unless_version_unknown(self):
        def run(fn):
            fn()
        for error, sent in ((RuntimeError("boom"), None), (sp.VersionUnknown("v"), "mark")):
            with self.subTest(error=error):
                sp._auto["sent"] = "mark"
                with mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(sp, "refresh_snapshot", return_value={}), \
                        mock.patch.object(sp, "send_changes", side_effect=error), mock.patch.object(sp, "spawn", run):
                    sp.start_send(self.posted.append, ("n", {"k": ("1", "2")}), auto=True)
                self.assertEqual(sp._auto["sent"], sent)
                self.assertFalse(sp._auto["busy"])
                self.assertFalse(self.posted[-1]["ok"])


class AutoSend(unittest.TestCase):
    def setUp(self):
        patch = mock.patch.dict(sp._auto, {"busy": False, "sent": None, "seen": None, "kept": {}, "loaded": {}, "hold": 0.0})
        patch.start()
        self.addCleanup(patch.stop)
        for p in (mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(sp, "source_failing", return_value=False),
                  mock.patch.object(sp, "get_settings", return_value={"auto_send": True, "save_calibration": "never"})):
            p.start()
            self.addCleanup(p.stop)

    def test_unreadable_edits_reset(self):
        sp._auto["seen"] = "x"
        with mock.patch.object(sp, "edited_changes", side_effect=RuntimeError("none open")):
            sp.auto_send(lambda m: None)
        self.assertIsNone(sp._auto["seen"])

    def test_kept_and_calibrated_values_held_back(self):
        cal = sorted(sp.CALIBRATION_KEYS)[0]
        other = sorted(sp.ORCA_SETTINGS_KEYS - sp.CALIBRATION_KEYS)[0]
        sp._auto["kept"]["P"] = {other}
        changes = {cal: ("1", "2"), other: ("3", "4")}
        with mock.patch.object(sp, "edited_changes", return_value=("P", changes)), mock.patch.object(sp, "start_send") as send:
            sp.auto_send(None)   # first sight: wait a tick
            sp.auto_send(None)   # settled, but all held back
        send.assert_not_called()


class SavedCopy(unittest.TestCase):
    def test_never_raises(self):
        with mock.patch.object(sp, "calibration_mode", side_effect=RuntimeError("x")):
            sp.send_saved_copy("Copy")

    def test_auto_sends_and_reports(self):
        notices = []
        with mock.patch.object(sp, "calibration_mode", return_value="auto"), mock.patch.object(sp, "source", return_value="spoolman"), \
                mock.patch.object(sp, "saved_copy_changes", return_value=("P", {"k": ("1", "2")})), \
                mock.patch.object(sp, "start_send", side_effect=lambda done, edits, colours=False: done({"ok": False, "text": "no"})), \
                mock.patch.object(sp, "push_notice", lambda kind, text: notices.append(kind)):
            sp.send_saved_copy("Copy")
        self.assertEqual(notices, ["warning"])

    def test_copy_of_another_filament_not_offered(self):
        presets = {"Copy": {"inherits": "Base", "filament_vendor": "A"},
                   "_local/spooler/P": {"inherits": "Base", "filament_vendor": "B"}}
        filaments = mock.Mock(find_preset=lambda n: mock.Mock(config_value=presets[n].get) if n in presets else None)
        with mock.patch.object(orca.host, "preset_bundle", lambda: mock.Mock(filaments=filaments), create=True):
            sp._recent_filaments[:] = ["_local/spooler/P", "Copy"]
            self.addCleanup(sp._recent_filaments.clear)
            self.assertIsNone(sp.saved_copy_changes("Copy"))
            self.assertIsNone(sp.saved_copy_changes("_local/spooler/P"))


class Sendable(unittest.TestCase):
    def test_unreadable_presets_and_failing_check(self):
        with mock.patch.object(sp, "source", return_value="spoolman"), \
                mock.patch.object(sp, "refresh_snapshot", side_effect=RuntimeError("x")):
            self.assertIsNone(sp.sendable(1))
        with mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(sp, "refresh_snapshot", return_value={}), \
                mock.patch.object(sp, "spool_presets", return_value=[{"name": "A"}, {"name": "B"}]), \
                mock.patch.object(sp, "chosen_changes", side_effect=[KeyError("x"), ("B", {}, None)]):
            self.assertEqual(sp.sendable(1), {"A"})


class CalibrationAnswers(unittest.TestCase):
    def test_failed_save_puts_the_prompt_back(self):
        key = sorted(sp.CALIBRATION_KEYS)[0]
        settings = {"calibration_asks": {"P": {key: ["1", "2"]}}}
        lock = threading.RLock()

        def update(changes):
            with lock:
                settings.update(changes(settings) if callable(changes) else changes)
            return True
        posted = []
        with mock.patch.object(sp, "get_settings", lambda: dict(settings)), mock.patch.object(sp, "update_settings", update), \
                mock.patch.object(sp, "start_send", side_effect=lambda done, edits, colours=False: done({"ok": False})):
            sp.answer_calibration({"type": "calibration_save", "name": "P"}, posted.append)
        self.assertEqual(settings["calibration_asks"], {"P": {key: ["1", "2"]}})
        self.assertEqual(posted[-1]["asks"][0]["name"], "P")

    def test_odd_saved_prompts_dropped(self):
        key = sorted(sp.CALIBRATION_KEYS)[0]
        with mock.patch.object(sp, "get_settings", lambda: {"calibration_asks": {"P": {key: ["1"], "bogus": ["1", "2"]},
                                                                                 "Q": "x", "R": {key: ("1", 2)}}}):
            self.assertEqual(sp._asks(), {"R": {key: ("1", "2")}})


if __name__ == "__main__":
    unittest.main()
