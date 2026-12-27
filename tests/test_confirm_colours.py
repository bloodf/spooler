"""Two opt-ins for sending preset changes to Spoolman: "Confirm before saving preset changes to Spoolman" holds what
Spooler would send by itself for Save or Skip (off by default), and "Also apply to the other colours" writes the sent
settings to every other colour of the same vendor and material, keeping each colour's own fields. Spoolman is a mock."""

import json
import unittest
from unittest import mock

from fake_bundle import U1
from plugin_loader import load

sp, orca = load()


def stored(data):
    return json.dumps(json.dumps(data))


class ConfirmSend(unittest.TestCase):
    def setUp(self):
        patch = mock.patch.dict(sp._auto, {"busy": False, "sent": None, "seen": None, "kept": {}, "loaded": {}, "hold": 0.0})
        patch.start()
        self.addCleanup(patch.stop)
        self.settings = {"auto_send": True, "save_calibration": "ask"}
        for p in (mock.patch.object(sp, "source", return_value="spoolman"),
                  mock.patch.object(sp, "source_failing", return_value=False),
                  mock.patch.object(sp, "get_settings", lambda: dict(self.settings))):
            p.start()
            self.addCleanup(p.stop)
        self.cal = sorted(sp.CALIBRATION_KEYS)[0]
        self.other = sorted(sp.ORCA_SETTINGS_KEYS - sp.CALIBRATION_KEYS)[0]

    def tick(self, changes):
        with mock.patch.object(sp, "edited_changes", return_value=("P", changes)), \
                mock.patch.object(sp, "start_send") as send, mock.patch.object(sp, "offer_calibration") as offer:
            sp.auto_send(None)   # first sight: wait a tick
            sp.auto_send(None)   # settled
        return send, offer

    def test_off_by_default_other_edits_still_go_out_by_themselves(self):
        self.assertFalse(sp.confirm_send_on())
        changes = {self.cal: ("1", "2"), self.other: ("3", "4")}
        send, offer = self.tick(changes)
        send.assert_called_once_with(None, ("P", {self.other: ("3", "4")}), auto=True)
        offer.assert_called_once_with("P", {self.cal: ("1", "2")}, False)

    def test_on_holds_every_change_for_save_or_skip(self):
        self.settings["confirm_send"] = True
        changes = {self.cal: ("1", "2"), self.other: ("3", "4")}
        send, offer = self.tick(changes)
        send.assert_not_called()
        offer.assert_called_once_with("P", changes, True)

    def test_on_holds_even_when_calibrated_values_are_saved_automatically(self):
        self.settings.update(confirm_send=True, save_calibration="auto")
        send, offer = self.tick({self.cal: ("1", "2")})
        send.assert_not_called()
        offer.assert_called_once_with("P", {self.cal: ("1", "2")}, True)

    def test_on_with_never_leaves_calibrated_values_out(self):
        self.settings.update(confirm_send=True, save_calibration="never")
        send, offer = self.tick({self.cal: ("1", "2"), self.other: ("3", "4")})
        send.assert_not_called()
        offer.assert_called_once_with("P", {self.other: ("3", "4")}, True)

    def test_saved_copy_is_asked_about_instead_of_sent(self):
        self.settings.update(confirm_send=True, save_calibration="auto")
        with mock.patch.object(sp, "saved_copy_changes", return_value=("P", {"k": ("1", "2")})), \
                mock.patch.object(sp, "start_send") as send, mock.patch.object(sp, "offer_calibration") as offer:
            sp.send_saved_copy("Copy")
        send.assert_not_called()
        offer.assert_called_once_with("P", {"k": ("1", "2")}, True)

    def test_saved_copy_off_still_sends_automatically(self):
        self.settings["save_calibration"] = "auto"
        with mock.patch.object(sp, "saved_copy_changes", return_value=("P", {"k": ("1", "2")})), \
                mock.patch.object(sp, "start_send") as send, mock.patch.object(sp, "offer_calibration") as offer:
            sp.send_saved_copy("Copy")
        offer.assert_not_called()
        send.assert_called_once()

    def test_the_notice_says_the_changes_wait_for_you(self):
        notices = []
        with mock.patch.object(sp, "_edit_asks", return_value=True), mock.patch.object(sp, "_asks", return_value={}), \
                mock.patch.object(sp, "push_notice", lambda kind, text: notices.append(text)), \
                mock.patch.object(sp, "send_plate_message"):
            sp.offer_calibration("P", {self.other: ("3", "4")}, True)
            sp.offer_calibration("Q", {self.cal: ("1", "2")})
        self.assertIn("preset changes waiting for you", notices[0])
        self.assertIn("new calibrated values", notices[1])

    def test_asks_say_when_they_hold_more_than_calibrated_values(self):
        asks = {"P": {self.other: ("3", "4")}, "Q": {self.cal: ("1", "2")}}
        with mock.patch.object(sp, "_asks", return_value=asks):
            got = {a["name"]: a for a in sp.calibration_asks()}
        self.assertTrue(got["P"]["edits"])
        self.assertNotIn("edits", got["Q"])

    def test_confirmed_save_and_skip(self):
        asks = {"P": {self.other: ("3", "4")}}
        self.settings["calibration_asks"] = {"P": {self.other: ["3", "4"]}}
        with mock.patch.object(sp, "save_settings", lambda s: self.settings.update(s) or True), \
                mock.patch.object(sp, "start_send") as send:
            sp.answer_calibration({"type": "calibration_save", "name": "P", "colours": True}, lambda m: None)
        send.assert_called_once()
        self.assertEqual(send.call_args.args[1], ("P", asks["P"]))
        self.assertIs(send.call_args.kwargs["colours"], True)
        self.settings["calibration_asks"] = {"P": {self.other: ["3", "4"]}}
        with mock.patch.object(sp, "save_settings", lambda s: self.settings.update(s) or True), \
                mock.patch.object(sp, "start_send") as send:
            sp.answer_calibration({"type": "calibration_skip", "name": "P", "colours": True}, lambda m: None)
        send.assert_not_called()
        self.assertEqual(self.settings["calibration_skipped"], {"P": {self.other: "3"}})

    def test_setting_reaches_the_page_and_the_defaults(self):
        self.assertIs(sp.default_config()["confirm_send"], False)
        self.assertIs(sp.CONFIG_KEYS["confirm_send"]("yes"), True)
        self.assertIs(sp.CONFIG_KEYS["confirm_send"](None), False)


def filament(fid, vendor, material, colour, name, **extra):
    return {"id": fid, "name": name, "material": material, "color_hex": colour, "comment": f"lot {fid}",
            "weight": 1000, "price": 20 + fid, "vendor": {"id": 1, "name": vendor}, "extra": extra}


class OtherColours(unittest.TestCase):
    def setUp(self):
        self.filaments = {
            7: filament(7, "Polymaker", "PLA", "FF0000", "Matte Red",
                        orca_settings=stored({"*": {"filament_flow_ratio": "0.98"}})),
            8: filament(8, "  polymaker ", "pla", "0000FF", "Matte Blue",
                        orca_settings=stored({U1: {"fan_max_speed": "80", "filament_flow_ratio": "0.97"}}),
                        tag=json.dumps("lot-8")),
            9: filament(9, "Polymaker", "PETG", "00FF00", "PETG Green"),
            10: filament(10, "eSun", "PLA", "FFFFFF", "eSun White"),
            11: filament(11, "", "PLA", "000000", "No vendor"),
            12: filament(12, "Polymaker", "PLA", "FFFF00", ""),
        }
        self.spools = [{"id": 100 + fid, "remaining_weight": 500, "filament": dict(f)} for fid, f in self.filaments.items()]
        self.spools.append({"id": 200, "remaining_weight": 50, "filament": dict(self.filaments[8])})   # a second spool
        self.calls, self.synced = [], []
        for p in (mock.patch.object(sp, "spoolman_call", self.call),
                  mock.patch.object(sp, "load_spools_synced", lambda snapshot: self.synced.append(snapshot) or {"ok": True}),
                  mock.patch.object(sp, "current_spools", lambda: self.spools),
                  mock.patch.dict(sp._profiles, {"names": {(7, U1): "Red @Snapmaker U1"}})):
            p.start()
            self.addCleanup(p.stop)

    def call(self, method, path, body=None):
        self.calls.append((method, path, body))
        if method == "GET" and path.startswith("filament/"):
            return json.loads(json.dumps(self.filaments[int(path.split("/")[1])]))
        if (method, path) == ("GET", "info"):
            return {"version": "0.26.0"}
        if (method, path) == ("GET", "field/filament"):
            return [{"key": "orca_settings", "field_type": "text"}]
        return {}

    def patches(self):
        return {int(path.split("/")[1]): body for method, path, body in self.calls if method == "PATCH"}

    def send(self, colours, **changes):
        return sp.send_changes("Red @Snapmaker U1", changes, {"snapshot": True}, colours=colours)

    def test_vendor_and_material_match_with_case_and_spacing_ignored(self):
        group, kind, others = sp.colour_siblings(7)
        self.assertEqual((group, kind), ("Polymaker PLA", ("polymaker", "pla")))
        self.assertEqual([f["id"] for f in others], [8, 12])
        self.assertEqual(sp.colour_info(7), {"colours": 2, "group": "Polymaker PLA"})
        self.assertEqual(sp.colour_info(9), {})   # the only Polymaker PETG
        self.assertEqual(sp.colour_info(11), {})   # no vendor: matches nothing
        self.assertEqual(sp.colour_info(999), {})

    def test_off_writes_only_the_filament_sent(self):
        text = self.send(False, filament_flow_ratio=("0.95", "0.98"))
        self.assertEqual(list(self.patches()), [7])
        self.assertNotIn("other colours", text)

    def test_on_writes_every_other_colour_and_keeps_their_own_fields(self):
        text = self.send(True, filament_flow_ratio=("0.95", "0.98"), filament_cost=("30", "27"))
        patches = self.patches()
        self.assertEqual(sorted(patches), [7, 8, 12])   # never PETG, eSun or the vendorless one
        for fid in (8, 12):
            self.assertEqual(set(patches[fid]), {"extra"}, "only orca_settings: no colour, name, comment, price")
        written = json.loads(json.loads(patches[8]["extra"]["orca_settings"]))
        self.assertEqual(written, {U1: {"fan_max_speed": "80", "filament_flow_ratio": "0.95"}}, "its other settings stay")
        self.assertEqual(set(patches[8]["extra"]), {"orca_settings"}, "Spoolman 0.26 merges extra: its tag is left alone")
        self.assertEqual(patches[7]["price"], 30.0, "the cost goes only to the filament sent")
        self.assertFalse([c for c in self.calls if c[0] != "GET" and not c[1].startswith("filament/")], "no spool writes")
        self.assertEqual(self.synced, [{"snapshot": True}], "one rebuild")
        self.assertIn("Also sent them to 2 other colours of Polymaker PLA: Matte Blue, #FFFF00.", text)

    def test_a_colour_whose_material_changed_meanwhile_is_not_written(self):
        self.filaments[8] = dict(self.filaments[8], material="PETG")   # changed in Spoolman since the list was read
        text = self.send(True, filament_flow_ratio=("0.95", "0.98"))
        self.assertEqual(sorted(self.patches()), [7, 12])
        self.assertIn("Not sent to Matte Blue", text)

    def test_nothing_sent_to_the_filament_means_nothing_to_the_colours(self):
        text = self.send(True, filament_start_gcode=("G28", ""))
        self.assertEqual(self.patches(), {})
        self.assertNotIn("other colours", text)


if __name__ == "__main__":
    unittest.main()
