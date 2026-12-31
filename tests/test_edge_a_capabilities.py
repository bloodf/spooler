"""Edge cases of capabilities.py: Load Filaments, Keep Slots Synced (manual and automatic), the refresh and
auto-keep settings, lifecycle events and the permissions declared up front."""

import asyncio
import contextlib
import types
import unittest
from contextlib import ExitStack
from unittest import mock

from plugin_loader import load

sp, orca = load()

P = sp.PROFILE_PREFIX


def run_now(fn, *args, name=""):
    fn(*args)


@contextlib.contextmanager
def origin(url="http://s.invalid"):
    yield (url,)


def trays(*profiles, typed=True):
    return [{"profile": p, "tray_type": "PLA" if typed else "", "spool_id": i, "filament_id": f"f{i}"}
            for i, p in enumerate(profiles, 1)]


class Plans(unittest.TestCase):
    def test_printer_trays(self):
        ams = {"print": {"ams": {"ams": [{"tray": [{"a": 1}, {"a": 2}]}, {"tray": [{"a": 3}]}]}, "vt_tray": {"v": 1}}}
        with mock.patch.object(sp, "moon_poll", return_value=(ams, True)):
            self.assertEqual(sp.printer_trays("h"), [{"a": 1}, {"a": 2}, {"a": 3}])
        for report in ({"ams": None, "vt_tray": {"v": 1}}, {"ams": {"ams": []}, "vt_tray": {"v": 1}},
                       {"vt_tray": {"v": 1}}):
            with mock.patch.object(sp, "moon_poll", return_value=({"print": report}, True)):
                self.assertEqual(sp.printer_trays("h"), [{"v": 1}])

    def test_printer_trays_odd_units(self):
        """A unit with no tray list (an AMS still starting) or a non-dict entry must not raise KeyError:
        Load Filaments reported that as a failure."""
        report = {"print": {"ams": {"ams": [{"id": 0}, {"tray": None}, "x", {"tray": [{"a": 1}, "y"]}]}}}
        with mock.patch.object(sp, "moon_poll", return_value=(report, True)):
            self.assertEqual(sp.printer_trays("h"), [{"a": 1}])
        with mock.patch.object(sp, "moon_poll", return_value=({"print": {}}, True)):
            self.assertEqual(sp.printer_trays("h"), [])

    def test_slot_plan(self):
        names = {"A", P + "B"}
        plan, missing = sp.slot_plan(trays("A", P + "B", "C", None, "", "ü 中"), 10, names)
        self.assertEqual(plan, [(1, "A"), (2, P + "B")])
        self.assertEqual(missing, [3, 4, 5, 6])
        self.assertEqual(sp.slot_plan(trays("A", "A"), 1, names), ([(1, "A")], []))
        self.assertEqual(sp.slot_plan(trays("X", typed=False), 1, names), ([], []))   # an empty lane
        self.assertEqual(sp.slot_plan([], 4, names), ([], []))

    def test_short_name_is_matched(self):
        self.assertEqual(sp.slot_plan(trays(P + "Short"), 1, {"Short"}), ([(1, "Short")], []))

    def test_keep_plan(self):
        t = trays("A", "A", "A")
        seen = {}
        current = [("A", False), ("Other", False)]   # the snapshot knows fewer slots than the plate has
        self.assertEqual(sp.keep_plan(t, 3, {"A"}, current, 1, seen), [(2, "A"), (3, "A")])
        self.assertEqual(seen, {1: (1, 1), 2: (2, 1), 3: (3, 1)})
        # Nothing changed since: the user's own choice stays.
        self.assertEqual(sp.keep_plan(t, 3, {"A"}, [("A", False), ("Mine", False), ("Mine", False)], 2, seen), [])
        # A system preset in a newer snapshot is replaced again.
        self.assertEqual(sp.keep_plan(t, 3, {"A"}, [("A", False), ("Sys", True), ("Mine", False)], 3, seen), [(2, "A")])

    def test_keep_plan_leaves_a_renamed_project_copy(self):
        # Refresh project renamed slot 1's project copy of the Spooler preset "A" (filament f1) to "A" (#243): a first
        # pass keeps it with its project changes; a user preset of that name is still replaced.
        with mock.patch.dict(sp._profiles, {"names": {("f1", "x"): "A"}}):
            self.assertEqual(sp.keep_plan(trays(P + "A"), 1, {P + "A"}, [("A", False, True)], 1, {}), [])
            self.assertEqual(sp.keep_plan(trays(P + "A"), 1, {P + "A"}, [("A", False, False)], 1, {}), [(1, P + "A")])

    def test_same_filament(self):
        with mock.patch.dict(sp._profiles, {"names": {("f1", "x"): "Mine"}}):
            self.assertTrue(sp.same_filament(P + "Mine", "f1"))
            self.assertFalse(sp.same_filament(P + "Mine", "f2"))
            self.assertFalse(sp.same_filament(P + "Mine", None))
            self.assertFalse(sp.same_filament("Mine", "f1"))
            self.assertFalse(sp.same_filament("", "f1"))
            self.assertFalse(sp.same_filament(P, "f1"))
            # A project's own copy renamed without the folder by Refresh project (#243) is the same filament.
            self.assertTrue(sp.same_filament("Mine", "f1", True))
            self.assertFalse(sp.same_filament("Mine", "f2", True))
            self.assertFalse(sp.same_filament("Other", "f1", True))

    def test_keep_context(self):
        self.assertEqual(sp.keep_context({}), (None, None, None, None))


class SyncAndLoad(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(mock.patch.object(sp, "pinned_origin", side_effect=lambda: origin()))
        self.get_spools = stack.enter_context(mock.patch.object(sp, "get_spools", return_value={"ok": True, "spools": []}))
        self.sync = stack.enter_context(mock.patch.object(sp, "profile_sync", return_value={"error": "", "names": {"k": "B"}}))
        self.snap = {"host": "h", "names": {"A"}, "slots": 2}

    def test_sync_for_needs_a_snapshot_and_host(self):
        with self.assertRaisesRegex(RuntimeError, "Open the"):
            sp.sync_for({})
        with self.assertRaisesRegex(RuntimeError, "no host"):
            sp.sync_for({"host": ""})

    def test_sync_for_errors(self):
        self.get_spools.return_value = {"ok": False, "error": "Spoolman down ü"}
        with self.assertRaisesRegex(RuntimeError, "Spoolman down ü"):
            sp.sync_for(self.snap)
        self.get_spools.return_value = {"ok": True, "spools": []}
        self.sync.return_value = {"error": "disk full", "names": {}}
        with self.assertRaisesRegex(RuntimeError, "disk full"):
            sp.sync_for(self.snap)

    def test_sync_for_names_and_bambu_origin(self):
        self.assertEqual(sp.sync_for(self.snap), {"A", P + "B"})
        self.get_spools.assert_called_with("http://s.invalid")
        self.get_spools.reset_mock()
        with mock.patch.object(sp, "pinned_origin", side_effect=lambda: origin(sp.BAMBU_KEY)), \
                self.assertRaisesRegex(RuntimeError, "needs Spoolman as the source"):
            sp.sync_for(self.snap)   # Bambu Cloud spools have no presets: never a fetch from "" (the saved URL)
        self.get_spools.assert_not_called()

    def test_load_printer_filaments(self):
        commits = []

        def begin(slot, name):
            if slot == 2:
                raise RuntimeError("refused")
            return types.SimpleNamespace(commit=lambda: commits.append((slot, name)))
        preset = types.SimpleNamespace(filament=types.SimpleNamespace(begin_update=begin))
        with mock.patch.object(orca.host, "preset", preset), \
                mock.patch.object(sp, "printer_trays", return_value=trays("A", P + "B", "Z")):
            text = sp.load_printer_filaments({**self.snap, "slots": 3})
        self.assertEqual(commits, [(1, "A")])
        self.assertIn("1", text)
        self.assertIn("3", text)   # no match
        self.assertIn("2", text)   # could not change

    def test_load_all_fine(self):
        preset = types.SimpleNamespace(filament=types.SimpleNamespace(
            begin_update=lambda s, n: types.SimpleNamespace(commit=lambda: None)))
        with mock.patch.object(orca.host, "preset", preset), \
                mock.patch.object(sp, "printer_trays", return_value=trays("A")):
            text = sp.load_printer_filaments(self.snap)
        self.assertNotIn("matched", text)
        self.assertNotIn("Could not", text)


class LoadFilamentsCapability(unittest.TestCase):
    def setUp(self):
        self.cap = sp.SpoolerLoadFilaments()

    def test_name(self):
        self.assertIn("Load Printer Filaments", self.cap.get_name())

    def test_execute(self):
        with mock.patch.object(sp, "load_printer_filaments", return_value="done"):
            self.assertEqual(self.cap.execute(), ("success", ("done",)))
        with mock.patch.object(sp, "load_printer_filaments", side_effect=RuntimeError("no snap")):
            result = self.cap.execute()
        self.assertEqual(result[0], "failure")
        self.assertEqual(result[1][1], "no snap")

    def test_lifecycle(self):
        events = types.SimpleNamespace(**{n: n for n in sp.SNAPSHOT_EVENTS})
        with mock.patch.object(orca, "LifecycleEvent", events, create=True), \
                mock.patch.object(sp, "note_filament_selected") as noted, \
                mock.patch.object(sp, "refresh_snapshot") as snap, \
                mock.patch.object(sp, "send_saved_copy") as saved:
            n = sp._project["n"]
            self.cap.on_lifecycle_event("PresetSelected", types.SimpleNamespace(msg="filament", name=None))
            noted.assert_called_once_with("")
            self.cap.on_lifecycle_event("PresetSelected", types.SimpleNamespace(msg="printer"))
            self.assertEqual(noted.call_count, 1)
            self.cap.on_lifecycle_event("ProjectOpened", None)
            self.cap.on_lifecycle_event("NewProject", object())
            self.assertEqual(sp._project["n"], n + 2)
            self.cap.on_lifecycle_event("PresetSaved", types.SimpleNamespace(msg="new", name="Copy ü"))
            saved.assert_called_once_with("Copy ü")
            self.cap.on_lifecycle_event("PresetSaved", types.SimpleNamespace(msg="edit", name="x"))
            self.assertEqual(saved.call_count, 1)
            self.cap.on_lifecycle_event("Unknown", None)
            self.assertEqual(snap.call_count, 6)
            snap.side_effect = RuntimeError("bad")
            with self.assertLogs(sp.log, "ERROR"):
                self.cap.on_lifecycle_event("NewProject", None)

    def test_lifecycle_without_enum(self):
        with mock.patch.object(sp, "refresh_snapshot") as snap:
            if hasattr(orca, "LifecycleEvent"):
                self.skipTest("stub has LifecycleEvent")
            self.cap.on_lifecycle_event("PresetSelected", None)
        snap.assert_not_called()


class KeepBase(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(mock.patch.dict(sp._keep, {"run": None, "auto_off": False, "unloaded": False}))
        self.marks = stack.enter_context(mock.patch.object(sp, "mark_keep_slots"))
        stack.enter_context(mock.patch.object(sp, "label_for_target", return_value="Printer"))
        self.report = stack.enter_context(mock.patch.object(sp, "_report"))
        self.snap = {"host": "h", "selected": "P", "slots": 2, "project": 1, "gen": 1, "current": []}
        stack.enter_context(mock.patch.dict(sp._ui_snap, self.snap, clear=True))
        self.trays = stack.enter_context(mock.patch.object(sp, "printer_trays", return_value=trays("A", "B")))
        self.sync = stack.enter_context(mock.patch.object(sp, "sync_for", return_value={"A", "B"}))
        self.commits = []
        self.fail = {}
        preset = types.SimpleNamespace(filament=types.SimpleNamespace(begin_update=self._begin))
        stack.enter_context(mock.patch.object(orca.host, "preset", preset))
        stack.enter_context(mock.patch.object(sp, "spawn", side_effect=run_now))

    def _begin(self, slot, name):
        if slot in self.fail:
            raise self.fail[slot]
        return types.SimpleNamespace(commit=lambda: self.commits.append((slot, name)))

    def start(self, auto=False, synced=float("inf")):
        run = sp.KeepRun({"A", "B"}, synced, auto=auto)
        sp._keep["run"] = run
        return run


class KeepRunSteps(KeepBase):
    def test_step_selects_changed_slots(self):
        run = self.start()
        self.assertTrue(run.step())
        self.assertEqual(self.commits, [(1, "A"), (2, "B")])
        self.marks.assert_called_with(True, "Printer")
        self.report.assert_called_with("Keep Slots Synced", None)

    def test_resyncs_when_stale(self):
        run = self.start(synced=float("-inf"))
        run.step()
        self.sync.assert_called_once()

    def test_stopped_while_reading(self):
        run = self.start()
        self.trays.side_effect = lambda h: sp._keep.update(run=None) or trays("A")
        self.assertTrue(run.step())
        self.assertEqual(self.commits, [])

    def test_context_changed_while_reading(self):
        run = self.start()
        self.trays.side_effect = lambda h: sp._ui_snap.update(selected="Other") or trays("A")
        self.assertFalse(run.step())
        self.assertEqual(self.commits, [])

    def test_context_changed_between_slots(self):
        run = self.start()
        self.fail[1] = RuntimeError("x")

        def begin(slot, name):
            sp._ui_snap["project"] = 2
            return self._begin(slot, name)
        orca.host.preset.filament.begin_update = begin
        run.step()
        self.assertEqual(self.commits, [])

    def test_a_failed_slot_is_tried_again_next_pass(self):
        run = self.start()
        self.fail[1] = RuntimeError("busy")
        with self.assertLogs(sp.log, "WARNING"):
            run.step()
        del self.fail[1]
        run.step()
        self.assertIn((1, "A"), self.commits, "not marked seen while it failed")

    def test_context_changed_mid_pass_plans_again_with_the_rest_unseen(self):
        run = self.start()

        def begin(slot, name):
            sp._ui_snap["project"] = 2
            return self._begin(slot, name)
        orca.host.preset.filament.begin_update = begin
        self.assertFalse(run.step(), "plans again at once")
        orca.host.preset.filament.begin_update = self._begin
        run.step()
        self.assertEqual(sorted(self.commits), [(1, "A"), (2, "B")], "the slots it never reached are still to do")

    def test_manual_failure_continues(self):
        run = self.start()
        self.fail[1] = RuntimeError("busy")
        with self.assertLogs(sp.log, "WARNING"):
            run.step()
        self.assertEqual(self.commits, [(2, "B")])

    def test_auto_failure_reported_and_continues(self):
        run = self.start(auto=True)
        self.fail[1] = RuntimeError("busy")
        run.step()
        self.assertEqual(self.commits, [(2, "B")])
        self.assertIn(mock.call("Keep Slots Synced slot 2", None), self.report.call_args_list)
        self.assertTrue(any("could not load A" in str(c.args[1]) for c in self.report.call_args_list
                            if c.args[0] == "Keep Slots Synced slot 1"))

    def test_auto_refused_turns_off(self):
        run = self.start(auto=True)
        self.fail[1] = RuntimeError("Not allowed from this thread: use the script worker")
        with mock.patch.object(sp, "push_notice") as notice:
            self.assertTrue(run.step())
        notice.assert_called_once()
        self.assertTrue(sp._keep["auto_off"])
        self.assertIsNone(sp._keep["run"])
        self.assertEqual(self.commits, [])

    def test_read_failure_reported(self):
        run = self.start()
        self.trays.side_effect = OSError("timeout")
        self.assertTrue(run.step())
        self.report.assert_called_with("Keep Slots Synced", "timeout")

    def test_mark_after_stop_is_ignored(self):
        run = sp.KeepRun(set(), 0.0)
        run.mark("P")
        self.marks.assert_not_called()

    def test_end_only_own_run(self):
        run = self.start()
        other = sp.KeepRun(set(), 0.0)
        other.end()
        self.assertIs(sp._keep["run"], run)
        run.end()
        self.assertIsNone(sp._keep["run"])
        self.marks.assert_called_with(False)

    def test_stop_with_nothing_running(self):
        sp.stop_keep_slots()
        self.marks.assert_not_called()


class KeepAuto(KeepBase):
    def test_run_auto_idles_then_stops(self):
        sp._ui_snap.clear()
        run = self.start(auto=True)
        with mock.patch.object(run.wake, "wait", side_effect=lambda s: sp._keep.update(run=None)):
            run.run_auto()
        self.assertEqual(self.commits, [])
        self.assertIsNone(sp._keep["run"])

    def test_run_auto_replans_at_once(self):
        run = self.start(auto=True)
        steps = iter([False, True])

        def step():
            ok = next(steps)
            if ok:
                sp._keep["run"] = None
            return ok
        with mock.patch.object(run, "step", side_effect=step), mock.patch.object(run.wake, "wait") as wait:
            run.run_auto()
        wait.assert_not_called()

    def test_auto_keep_check(self):
        settings = {"auto_keep_slots": True}
        with mock.patch.object(sp, "get_settings", side_effect=lambda: settings), \
                mock.patch.object(sp.KeepRun, "run_auto") as loop:
            sp.auto_keep_check()
            loop.assert_called_once()
            self.assertTrue(sp._keep["run"].auto)
            sp.auto_keep_check()   # already running
            loop.assert_called_once()
            settings["auto_keep_slots"] = False
            sp._keep["auto_off"] = True
            sp.auto_keep_check()
            self.assertIsNone(sp._keep["run"])
            self.assertFalse(sp._keep["auto_off"])
            manual = self.start()
            sp.auto_keep_check()   # a manual run is left alone
            self.assertIs(sp._keep["run"], manual)
            sp._keep["run"] = None
            settings["auto_keep_slots"] = True
            for key in ("auto_off", "unloaded"):
                sp._keep[key] = True
                sp.auto_keep_check()
                self.assertIsNone(sp._keep["run"])
                sp._keep[key] = False
            sp._ui_snap.clear()
            sp.auto_keep_check()
            self.assertIsNone(sp._keep["run"])

    def test_auto_keep_check_off_with_bambu_source(self):
        """Its sync needs Spoolman: with Bambu Cloud as the source the automatic loop never starts, and switching
        the source to Bambu Cloud stops a running one and drops its keep_slots.json marker."""
        settings = {"auto_keep_slots": True, "spool_source": "bambu"}
        with mock.patch.object(sp, "get_settings", side_effect=lambda: settings), \
                mock.patch.object(sp.KeepRun, "run_auto") as loop:
            sp.auto_keep_check()
            loop.assert_not_called()
            self.assertIsNone(sp._keep["run"])
            settings["spool_source"] = "spoolman"
            sp.auto_keep_check()
            self.assertTrue(sp._keep["run"].auto)
            settings["spool_source"] = "bambu"
            sp.auto_keep_check()
            self.assertIsNone(sp._keep["run"])
            self.marks.assert_called_with(False)

    def test_auto_keep_check_never_raises(self):
        with mock.patch.object(sp, "get_settings", side_effect=OSError("disk")), self.assertLogs(sp.log, "ERROR"):
            sp.auto_keep_check()


class KeepSlotsCapability(KeepBase):
    def setUp(self):
        super().setUp()
        self.cap = sp.SpoolerKeepSlots()
        self.addCleanup(mock.patch.object(sp, "MOON_POLL", 0).stop)
        mock.patch.object(sp, "MOON_POLL", 0).start()

    def run_cap(self):
        return asyncio.run(self.cap.execute())

    def test_name_and_lifecycle(self):
        self.assertIn("Keep Slots Synced", self.cap.get_name())
        self.start()
        self.cap.on_unload()
        self.assertTrue(sp._keep["unloaded"])
        self.assertIsNone(sp._keep["run"])
        self.cap.on_load()
        self.assertFalse(sp._keep["unloaded"])
        self.start()
        self.cap.on_cancelled()
        self.assertTrue(sp._keep["auto_off"])
        self.assertIsNone(sp._keep["run"])

    def test_run_again_stops(self):
        self.start()
        self.assertEqual(self.run_cap()[0], "success")
        self.assertIsNone(sp._keep["run"])
        self.start(auto=True)
        self.assertIn("automatically", self.run_cap()[1][0])
        self.assertTrue(sp._keep["auto_off"])

    def test_sync_failure(self):
        self.sync.side_effect = RuntimeError("no host")
        result = self.run_cap()
        self.assertEqual(result[0], "failure")
        self.assertEqual(result[1][1], "no host")

    def test_another_run_started_meanwhile(self):
        other = sp.KeepRun(set(), 0.0)
        self.sync.side_effect = lambda snap: sp._keep.update(run=other) or {"A"}
        self.assertIn("already running", self.run_cap()[1][0])
        self.assertIs(sp._keep["run"], other)

    def test_loop_until_stopped(self):
        steps = []

        def step(run_self):
            steps.append(1)
            if len(steps) == 3:
                sp._keep["run"] = None
            return len(steps) != 1   # the first plan went stale: the next pass at once, then one wait
        with mock.patch.object(sp.KeepRun, "step", autospec=True, side_effect=step):
            result = self.run_cap()
        self.assertEqual(result[0], "success")
        self.assertEqual(len(steps), 3)


class Settings(unittest.TestCase):
    def test_parse_refresh(self):
        lo, hi = sp.REFRESH_RANGE
        for value, want in ((0, 0), (lo, lo), (hi, hi), (lo - 1, sp.REFRESH_DEFAULT), (hi + 1, sp.REFRESH_DEFAULT),
                            (True, sp.REFRESH_DEFAULT), (30.0, sp.REFRESH_DEFAULT), ("30", sp.REFRESH_DEFAULT),
                            (None, sp.REFRESH_DEFAULT), (-5, sp.REFRESH_DEFAULT), (10 ** 30, sp.REFRESH_DEFAULT)):
            self.assertEqual(sp.parse_refresh(value), want, value)

    def test_save_refresh(self):
        with mock.patch.object(sp, "update_settings") as update:
            for bad in (True, "60", 5, 60.0, None, [60]):
                sp.save_refresh(bad)
            update.assert_not_called()
            sp.save_refresh(60)
            update.assert_called_once_with({"spoolman_refresh_s": 60})
        with mock.patch.object(sp, "get_settings", return_value={"spoolman_refresh_s": 60}):
            self.assertEqual(sp.refresh_secs(), 60)

    def test_save_auto_keep(self):
        with mock.patch.object(sp, "update_settings") as update, mock.patch.object(sp, "auto_keep_check") as check:
            for bad in ("true", 1, None, {}):
                sp.save_auto_keep(bad)
            update.assert_not_called()
            sp.save_auto_keep(False)
            update.assert_called_once_with({"auto_keep_slots": False})
            check.assert_called_once()
        for stored, want in ((None, False), (True, True), ("false", False)):
            with mock.patch.object(sp, "get_settings", return_value={"auto_keep_slots": stored}):
                self.assertEqual(sp.auto_keep_on(), want)


class Permissions(unittest.TestCase):
    def test_targets(self):
        with mock.patch.object(sp, "presets_settings", return_value={"ofd": False}), \
                mock.patch.object(sp, "saved_origins", return_value=[]):   # the user's own hosts may be http
            off = sp.permission_targets()
        with mock.patch.object(sp, "presets_settings", return_value={"ofd": True}), \
                mock.patch.object(sp, "saved_origins", return_value=[]):
            on = sp.permission_targets()
        self.assertNotIn(sp.OFD_ORIGIN, off["network_http"])
        self.assertIn(sp.OFD_ORIGIN, on["network_http"])
        self.assertIn(sp.RELEASE_API, off["network_http"])
        self.assertTrue(all(u.startswith("https://") for u in on["network_http"]))
        self.assertTrue(off["threading"])

    def test_request(self):
        if hasattr(orca, "request_permissions"):
            self.skipTest("stub declares request_permissions")
        sp.request_permissions()   # an older OrcaSlicer: nothing to call
        with mock.patch.object(orca, "request_permissions", create=True) as req:
            sp.request_permissions()
        self.assertTrue(req.call_args.kwargs["threading"])
        with mock.patch.object(orca, "request_permissions", create=True, side_effect=TypeError("kw")), \
                self.assertLogs(sp.log, "ERROR"):
            sp.request_permissions()

    def test_register(self):
        registered = []
        with mock.patch.object(orca, "register_capability", registered.append), \
                mock.patch.object(sp, "request_permissions"), mock.patch.object(sp._guide, "activate"):
            sp.SpoolerPlugin().register_capabilities()
            with mock.patch.object(sp, "_PAGES", False), mock.patch.object(sp, "_SLICING", False):
                sp.SpoolerPlugin().register_capabilities()
        self.assertEqual(registered, [sp.SpoolerPage, sp.SpoolerFilamentCheck, sp.SpoolerLoadFilaments,
                                      sp.SpoolerKeepSlots, sp.SpoolerSetupGuide, sp.SpoolerWindow,
                                      sp.SpoolerLoadFilaments, sp.SpoolerKeepSlots, sp.SpoolerSetupGuide])


if __name__ == "__main__":
    unittest.main()
