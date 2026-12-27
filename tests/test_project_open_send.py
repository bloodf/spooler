"""Opening a project is not a preset edit (#235).

OrcaSlicer selects the installed preset of a project's first filament and puts the project's values over it as unsaved
changes. With "auto_send" on, Spooler must not write those to Spoolman (nor hold them for Save or Skip); an edit made
afterwards still goes out by itself, and Send to Spoolman still sends what the filament settings hold."""

import types
import unittest
from unittest import mock

from fake_bundle import Preset
from plugin_loader import load

sp, orca = load()

CYAN = "_local/spooler/Lizard Cyan @Snapmaker U1"
MAGENTA = "_local/spooler/Lizard Magenta @Snapmaker U1"
SAVED = {"temperature_vitrification": "60", "textured_plate_temp": "65", "textured_plate_temp_initial_layer": "65",
         "fan_max_speed": "100", "filament_flow_ratio": "0.98"}
# The test copy of the project: softening temperature 55 instead of 60, textured plate 55 instead of 65.
PROJECT = {"temperature_vitrification": "55", "textured_plate_temp": "55", "textured_plate_temp_initial_layer": "55"}


class Filaments:
    """The filament presets as OrcaSlicer's PresetCollection answers them: the selected (saved) preset and the edited
    copy over it in the filament settings."""

    def __init__(self, name, edited):
        self.saved = Preset(name, dict(SAVED))
        self.edited = Preset(name, dict(SAVED, **edited))

    def get_edited_preset(self):
        return self.edited

    def get_selected_preset(self):
        return self.saved

    def find_preset(self, name):
        return self.edited if name == self.saved.name else None


class ProjectOpenTest(unittest.TestCase):
    def setUp(self):
        patch = mock.patch.dict(sp._auto, {"busy": False, "sent": None, "seen": None, "kept": {}, "loaded": {}, "hold": 0.0})
        patch.start()
        self.addCleanup(patch.stop)
        self.settings = {"auto_send": True, "confirm_send": False, "save_calibration": "auto"}
        self.sent, self.offered = [], []
        for p in (mock.patch.object(sp, "source", return_value="spoolman"),
                  mock.patch.object(sp, "source_failing", return_value=False),
                  mock.patch.object(sp, "get_settings", lambda: dict(self.settings)),
                  mock.patch.object(sp, "start_send", lambda post, edits=None, auto=False, colours=False: self.sent.append(edits)),
                  mock.patch.object(sp, "offer_calibration", lambda name, changes, confirm=False: self.offered.append((name, changes)))):
            p.start()
            self.addCleanup(p.stop)
        self.addCleanup(setattr, orca.host, "preset_bundle", None)
        self.show(CYAN, {})

    def show(self, name, edited):
        """What OrcaSlicer's filament settings hold now."""
        filaments = Filaments(name, edited)
        orca.host.preset_bundle = lambda: types.SimpleNamespace(filaments=filaments)

    def ticks(self, n=3):
        for _ in range(n):
            sp.auto_send(None)

    def open_project(self, edited, name=CYAN):
        sp.project_closing()
        self.show(name, edited)
        sp.project_opened()

    def test_opening_a_project_sends_nothing(self):
        self.open_project(PROJECT)
        self.ticks()
        self.assertEqual((self.sent, self.offered), ([], []))

    def test_confirm_send_asks_nothing_either(self):
        self.settings["confirm_send"] = True
        self.open_project(PROJECT)
        self.ticks()
        self.assertEqual((self.sent, self.offered), ([], []))

    def test_an_edit_after_opening_is_sent_alone(self):
        self.open_project(PROJECT)
        self.ticks()
        self.show(CYAN, dict(PROJECT, fan_max_speed="80"))
        self.ticks()
        self.assertEqual(self.sent, [("Lizard Cyan @Snapmaker U1", {"fan_max_speed": ("80", "100")})])

    def test_changing_a_project_value_is_an_edit(self):
        self.open_project(PROJECT)
        self.ticks()
        self.show(CYAN, dict(PROJECT, temperature_vitrification="58"))
        self.ticks()
        self.assertEqual(self.sent, [("Lizard Cyan @Snapmaker U1", {"temperature_vitrification": ("58", "60")})])
        # Set back to the project's value afterwards, it is an edit too: the project's values are gone for good.
        self.show(CYAN, dict(PROJECT))
        self.ticks()
        self.assertEqual(self.sent[-1], ("Lizard Cyan @Snapmaker U1", {"temperature_vitrification": ("55", "60")}))

    def test_confirm_send_holds_only_the_edit(self):
        self.settings["confirm_send"] = True
        self.open_project(PROJECT)
        self.ticks()
        self.show(CYAN, dict(PROJECT, fan_max_speed="80"))
        self.ticks()
        self.assertEqual(self.sent, [])
        self.assertEqual(self.offered, [("Lizard Cyan @Snapmaker U1", {"fan_max_speed": ("80", "100")})])

    def test_discarded_project_values_then_edited_are_sent(self):
        self.open_project(PROJECT)
        self.ticks()
        self.show(CYAN, {})   # Discard in OrcaSlicer: nothing unsaved
        self.ticks()
        self.show(CYAN, {"temperature_vitrification": "55"})
        self.ticks()
        self.assertEqual(self.sent, [("Lizard Cyan @Snapmaker U1", {"temperature_vitrification": ("55", "60")})])

    def test_another_spooler_preset_edited_after_opening(self):
        self.open_project(PROJECT)
        self.ticks()
        self.show(MAGENTA, {})   # another slot's preset, nothing unsaved
        self.ticks()
        self.show(MAGENTA, {"fan_max_speed": "90"})
        self.ticks()
        self.assertEqual(self.sent, [("Lizard Magenta @Snapmaker U1", {"fan_max_speed": ("90", "100")})])

    def test_switching_projects(self):
        self.open_project(PROJECT)
        self.ticks()
        self.open_project({"temperature_vitrification": "50", "fan_max_speed": "70"}, name=MAGENTA)
        self.ticks()
        self.open_project(PROJECT)
        self.ticks()
        self.assertEqual((self.sent, self.offered), ([], []))

    def test_nothing_is_sent_while_a_project_loads(self):
        # Ticks the load lets through, after the presets changed but before ProjectOpened.
        sp.project_closing()
        self.show(CYAN, PROJECT)
        self.ticks()
        sp.project_opened()
        self.ticks()
        self.assertEqual(self.sent, [])

    def test_a_load_that_never_reports_open_counts_as_the_project(self):
        sp.project_closing()
        self.show(CYAN, PROJECT)
        with mock.patch.object(sp._spoolman_sync.time, "monotonic", return_value=sp._auto["hold"] + 1):
            self.ticks()
        self.assertEqual(self.sent, [])
        self.show(CYAN, dict(PROJECT, fan_max_speed="80"))
        self.ticks()
        self.assertEqual(self.sent, [("Lizard Cyan @Snapmaker U1", {"fan_max_speed": ("80", "100")})])

    def test_spooler_loaded_after_the_project(self):
        sp._auto["loaded"] = None   # as at start: ProjectOpened came before Spooler (an Orca Cloud plugin loads late)
        self.show(CYAN, PROJECT)
        self.ticks()
        self.assertEqual(self.sent, [])

    def test_edits_still_go_out_when_no_project_was_opened(self):
        sp._auto["loaded"] = None
        self.ticks()   # nothing unsaved yet
        self.show(CYAN, {"fan_max_speed": "80"})
        self.ticks()
        self.assertEqual(self.sent, [("Lizard Cyan @Snapmaker U1", {"fan_max_speed": ("80", "100")})])

    def test_unreadable_presets_on_open_wait_for_the_next_read(self):
        self.show(CYAN, PROJECT)
        orca.host.preset_bundle = mock.Mock(side_effect=[RuntimeError("loading"), orca.host.preset_bundle()] * 5)
        with self.assertLogs(sp.log, "WARNING"):
            sp.project_opened()
        self.assertIsNone(sp._auto["loaded"])
        self.ticks(2)
        self.assertEqual(self.sent, [])

    def test_send_to_spoolman_still_sends_what_the_settings_hold(self):
        # By hand, Send to Spoolman writes the filament settings' unsaved values, the project's included.
        self.open_project(PROJECT)
        self.assertEqual(sp.edited_changes(), ("Lizard Cyan @Snapmaker U1", {
            "temperature_vitrification": ("55", "60"), "textured_plate_temp": ("55", "65"),
            "textured_plate_temp_initial_layer": ("55", "65")}))

    def test_lifecycle_events_reach_auto_send(self):
        events = types.SimpleNamespace(ProjectClosed="closed", ProjectOpened="opened", NewProject="new")
        cap = sp.SpoolerLoadFilaments()
        with mock.patch.object(orca, "LifecycleEvent", events, create=True), \
                mock.patch.object(sp, "project_closing") as closing, mock.patch.object(sp, "project_opened") as opened, \
                mock.patch.object(sp, "on_project_opened"), mock.patch.object(sp, "refresh_snapshot"):
            cap.on_lifecycle_event("closed", None)
            cap.on_lifecycle_event("opened", types.SimpleNamespace(name="Lizard.3mf"))
            cap.on_lifecycle_event("new", None)
        self.assertEqual((closing.call_count, opened.call_count), (1, 2))


if __name__ == "__main__":
    unittest.main()
