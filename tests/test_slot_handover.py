"""A U1 name or a direct Kobra's model may change hands between presence checks or Spoolman reads."""

from unittest import mock

from fake_locations import location_api
from test_multi_printer import KOBRA, U1, MultiBase, presence, sp, spool
from test_stale_companion_locations import entry


class Handover:
    def setUp(self):
        super().setUp()
        self.registry = sp._mesh._registry()
        self.enterContext(mock.patch.object(self.registry, "entries", {}))
        self.spools.append(spool(7, self.location))
        self.link = ("PATCH", "spool/1", {"location": self.location})
        self.clear = ("PATCH", "spool/7", {"location": None})
        tray = self.card()
        self.assertEqual(tray["spool_id"], 7)
        self.assertTrue(tray["linked"])
        sp._live["printers"][self.pid].update(units={0: {0: tray}}, via="", slot_source=None)

    def during(self, path, change, on=True):
        api = location_api(self.spools, self.calls)

        def request(method, resource, body=None):
            result = api(method, resource, body)
            if method == "GET" and resource == path:
                change()
            return result

        with mock.patch.object(sp, "spoolman_call", side_effect=request):
            return sp.slot_bind(1 if on else 7, self.pid, 0, on)

    def refresh(self):
        self.handover()
        sp.watch_peer_links()

    def test_stable_link_replaces_only_the_occupant(self):
        self.assertTrue(sp.slot_bind(1, self.pid, 0, True)["ok"])
        self.assertEqual(self.calls, [self.link, self.clear])

    def test_before_beat_neither_action_can_use_the_old_name(self):
        self.handover()
        for on in (True, False):
            with self.subTest(on=on):
                self.assertFalse(sp.slot_bind(1 if on else 7, self.pid, 0, on)["ok"])
                self.assertEqual(self.calls, [])

    def test_model_fallback_cannot_mask_a_new_owner_at_a_different_address(self):
        printer = next(p for p in sp._auto_printers if p["id"] == self.pid)
        name = printer["name"]
        self.spools[1]["location"] = name + " " + self.location.split()[-1]

        def publish(host):
            self.write(self.plugin, presence(self.plugin, [{"host": host, "name": name}], printer={}))

        publish(printer["ip"])
        sp.watch_peer_links()
        publish("other.example")
        self.assertFalse(sp.slot_bind(7, self.pid, 0, False)["ok"])
        self.assertFalse(sp.slot_bind(1, self.pid, 0, True)["ok"])
        self.assertEqual(self.calls, [])

    def test_bind_rechecks_after_reading_selected_spool(self):
        self.assertFalse(self.during("spool/1", self.refresh)["ok"])
        self.assertEqual(self.calls, [])

    def test_unbind_rechecks_after_reading_occupant(self):
        self.assertFalse(self.during("spool/7", self.refresh, on=False)["ok"])
        self.assertEqual(self.calls, [])

    def test_handover_during_cleanup_keeps_previous_occupant_and_reports_partial_link(self):
        result = self.during("spool/7", self.handover)
        self.assertEqual(self.calls, [self.link])
        self.assertFalse(result["ok"])
        self.assertTrue(result["patched"])
        self.assertEqual(self.spools[1]["location"], self.location)

    def test_handover_during_list_read_is_partial_even_without_other_occupants(self):
        self.spools.pop(1)
        result = self.during("spool", self.handover)
        self.assertEqual(self.calls, [self.link])
        self.assertFalse(result["ok"])
        self.assertTrue(result["patched"])


class U1Handover(Handover, MultiBase):
    plugin = "u1control"
    pid = "auto-u1a"
    location = "Garage U1 T1"

    def card(self):
        self.u1_names()
        self.spools.append(spool(8, "Bench U1 T1"))
        config = {"filament_exist": [True], "filament_type": ["PLA"], "filament_color_rgba": ["FF0000FF"]}
        return sp.head_tray(0, config, {}, self.spools, U1, "http://u1a.example")

    def handover(self):
        self.write("u1control", presence("u1control", [{"host": "u1a.example:7125", "name": "Bench U1"},
                                                      {"host": "u1b.example", "name": "Garage U1"}]))

    def test_after_beat_only_the_new_name_is_edited(self):
        self.refresh()
        self.assertFalse(sp.slot_bind(7, self.pid, 0, False)["ok"])
        self.assertTrue(sp.slot_bind(1, self.pid, 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Bench U1 T1"}),
                                      ("PATCH", "spool/8", {"location": None})])

    def test_unpublished_suffix_is_no_longer_ours_when_another_printer_claims_it(self):
        self.spools[1]["location"] = "Shed U1 T1"
        self.write("u1control", presence("u1control", [{"host": "u1a.example:7125", "name": "Garage U1"},
                                                      {"host": "u1b.example", "name": "Shed U1"}]))
        self.assertFalse(sp.slot_bind(7, self.pid, 0, False)["ok"])
        self.assertTrue(sp.slot_bind(1, self.pid, 0, True)["ok"])
        self.assertEqual(self.calls, [self.link])

    def test_old_suffix_cannot_be_cleared_after_a_name_is_published(self):
        self.write("u1control", presence("u1control", []))
        sp.watch_peer_links()

        def publish():
            self.write("u1control", presence("u1control", [{"host": "u1b.example", "name": "Garage U1"}]))

        result = self.during("spool/7", publish)
        self.assertFalse(result["ok"])
        self.assertTrue(result["patched"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Snapmaker U1 T1"})])

    def test_changed_card_during_get(self):
        def replace():
            sp._live["printers"][self.pid]["bind"] = "S"

        self.assertFalse(self.during("spool/1", replace)["ok"])
        self.assertEqual(self.calls, [])

    def test_changed_host_during_get(self):
        def move():
            next(p for p in sp._auto_printers if p["id"] == self.pid)["ip"] = "http://u1b.example"

        self.assertFalse(self.during("spool/1", move)["ok"])
        self.assertEqual(self.calls, [])


class DirectKobraHandover(Handover, MultiBase):
    plugin = "kobracontrol"
    pid = "auto-kxa"
    location = "Anycubic Kobra X S1"

    def card(self):
        sp.watch_peer_links()
        self.assertIsNone(sp.kobra_holds("http://kxa.example"))
        return sp.kx_tray(0, {"type": "PLA", "color": [255, 0, 0]}, self.spools, KOBRA, 1, "http://kxa.example")

    def handover(self):
        printer = {"host": "kxb.example", "family": "creality", "name": "K2", "link_name": "Anycubic Kobra X"}
        self.registry.entries["crealitycontrol"] = entry("crealitycontrol", [printer])
