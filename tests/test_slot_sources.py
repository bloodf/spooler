"""A shared or reused address does not make another companion's slot names aliases."""

import unittest
from unittest import mock

from test_multi_printer import KOBRA, U1, MultiBase, sp, spool
from test_spool_sync import kobra_presence
from test_stale_companion_locations import entry

HOST = "http://kxa.example"
SLOT = {"type": "PLA", "color": [255, 0, 0]}


class SlotSources(MultiBase):
    def setUp(self):
        super().setUp()
        self.enterContext(mock.patch.dict(sp._live["links"]))
        self.docs = {
            "crealitycontrol": {"locations": [{"host": "kxa.example:9999", "name": "K2 Oficina"}]},
            "kobracontrol": {"locations": [{"host": "kxa.example", "name": "Kobra X Sala"},
                                           {"host": HOST, "name": "Workshop"}]},
        }
        self.enterContext(mock.patch.object(sp._peers, "companion_ids", return_value=self.docs.keys()))
        self.enterContext(mock.patch.object(sp._peers, "_read_peer", side_effect=self.docs.get))
        sp.watch_peer_links()
        self.spools[0]["filament"]["material"] = "ABS"
        self.spools.append(spool(21, "K2 Oficina S1", used="2026-12-28"))

    def tray(self):
        return sp.kx_tray(0, SLOT, self.spools, KOBRA, 1, HOST)

    def test_overlap_cannot_link_or_unlink_the_other_printers_spool(self):
        self.assertIsNone(self.tray().get("spool_id"))

    def test_unbind_on_a_stale_card_never_clears_the_other_location(self):
        self.assertFalse(sp.slot_bind(21, "auto-kxa", 0, False)["ok"])
        self.assertEqual(self.calls, [])

    def test_before_the_next_beat_only_the_selected_spool_and_own_alias_change(self):
        del self.docs["crealitycontrol"]
        self.spools.append(spool(22, "  WORKSHOP  S1"))
        self.assertTrue(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Kobra X Sala S1"}),
                                      ("PATCH", "spool/22", {"location": None})])

    def test_a_new_hold_before_its_first_beat_never_inherits_the_old_source(self):
        del self.docs["kobracontrol"]
        sp.watch_peer_links()
        self.assertIsNone(self.tray().get("linked"))
        self.assertTrue(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Anycubic Kobra X S1"})])

    def test_own_alias_beats_a_more_recent_foreign_spool_in_either_order(self):
        self.spools.append(spool(22, "Workshop S1"))
        for order in (list(self.docs), list(reversed(self.docs))):
            with mock.patch.object(sp._peers, "companion_ids", return_value=order):
                sp.watch_peer_links()
                self.assertEqual(self.tray()["spool_id"], 22)
        self.assertTrue(sp.slot_bind(22, "auto-kxa", 0, False)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/22", {"location": None})])

    def test_move_then_unload_keeps_a_colour_suggestion_separate_from_a_link_and_use(self):
        self.docs["crealitycontrol"]["locations"][0]["host"] = "kxb.example"
        sp.watch_peer_links()
        self.assertIsNone(self.tray().get("spool_id"))
        del self.docs["crealitycontrol"]
        sp.watch_peer_links()
        tray = self.tray()
        self.assertEqual(tray["spool_id"], 21)
        self.assertFalse(tray.get("linked"))
        self.assertFalse(sp.slot_bind(21, "auto-kxa", 0, False)["ok"])
        self.assertEqual(self.calls, [])

    def test_live_overlap_does_not_book_a_print_or_use_stock(self):
        held = {"connected": True, "boxes": [{"id": 0, "slots": [SLOT]}]}
        with mock.patch.object(sp, "current_spools", return_value=self.spools), \
                mock.patch.object(sp, "usage_track") as track, mock.patch.object(sp, "spoolman_use") as use:
            sp._kx_from_kobra("auto-kxa", {"ip": HOST, "name": "Kobra"}, held)
            track.assert_not_called()
            use.assert_not_called()
        tray = sp._live["printers"]["auto-kxa"]["units"][0][0]
        self.assertFalse(tray.get("linked"))
        self.assertEqual(self.calls, [])

    def test_u1_loose_suffix_and_legacy_kobra_name_do_not_cross_sources(self):
        self.docs["kobracontrol"] = {"printer": {"host": "u1a.example", "name": "Workshop U1"},
                                     "locations": [{"host": "u1a.example", "name": "Bench U1"}]}
        self.docs["u1control"] = {"locations": [{"host": "u1a.example", "name": "Garage U1"}]}
        sp.watch_peer_links()
        self.spools += [spool(7, "Bench U1 T1"), spool(8, "Workshop U1 T1")]
        config = {"filament_exist": [True], "filament_type": ["PLA"], "filament_color_rgba": ["FF0000FF"]}
        tray = sp.head_tray(0, config, {}, self.spools, U1, "http://u1a.example")
        self.assertFalse(tray.get("linked"))
        self.assertFalse(sp.slot_bind(7, "auto-u1a", 0, False)["ok"])
        self.assertTrue(sp.slot_bind(1, "auto-u1a", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Garage U1 T1"})])

    def test_no_fallback_to_a_model_or_card_name_claimed_by_the_other_source(self):
        self.docs.pop("kobracontrol")
        self.docs["crealitycontrol"]["locations"][0]["name"] = "ANYCUBIC  Kobra X"
        sp.watch_peer_links()
        self.spools.append(spool(9, "Anycubic Kobra X S1"))
        self.assertFalse(self.tray().get("linked"))
        self.assertFalse(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assertEqual(self.calls, [])

    def test_another_kobra_lan_provider_keeps_its_own_name(self):
        self.docs["lan"] = {"locations": [{"host": HOST, "name": "LAN Printer"}],
                            "printers": [{"host": HOST, "connected": True, "boxes": [{"id": 0, "slots": [SLOT]}]}]}
        sp.watch_peer_links()
        self.spools.append(spool(10, "LAN Printer S1"))
        with mock.patch.object(sp, "current_spools", return_value=self.spools):
            sp._kx_from_kobra("auto-kxa", {"ip": HOST, "name": "Kobra"}, sp.kobra_holds(HOST))
        self.assertEqual(sp._live["printers"]["auto-kxa"]["units"][0][0]["spool_id"], 10)
        self.assertTrue(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "LAN Printer S1"}),
                                      ("PATCH", "spool/10", {"location": None})])

    def test_canvas_keeps_its_own_card_name(self):
        self.docs["flashforgecontrol"] = {"locations": [{"host": "cca.example", "name": "AD5X"}]}
        sp.watch_peer_links()
        self.spools.append(spool(7, "AD5X C1"))
        self.assertTrue(sp.slot_bind(1, "auto-cca", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "CC Left C1"})])


class KobraReports(MultiBase):
    def setUp(self):
        super().setUp()
        self.enterContext(mock.patch.dict(sp._live["links"]))
        self.enterContext(mock.patch.object(sp, "current_spools", return_value=self.spools))
        self.docs = {}
        self.enterContext(mock.patch.object(sp._peers, "companion_ids", side_effect=self.docs.keys))
        self.enterContext(mock.patch.object(sp._peers, "_read_peer", side_effect=self.docs.get))
        self.spools[0]["filament"]["material"] = "ABS"
        self.spools.extend([spool(21, "Old Kobra S1"), spool(22, "New Kobra S1")])
        self.publish("Old Kobra")

    def publish(self, name, plugin="kobracontrol", host=HOST, device=""):
        self.docs[plugin] = {"locations": [{"host": host, "name": name}],
                             "printers": [{"host": host, "device": device, "connected": True,
                                           "boxes": [{"id": 0, "slots": [SLOT]}]}]}

    def refresh(self):
        sp._kx_from_kobra("auto-kxa", {"ip": HOST, "name": "Kobra"}, sp.kobra_holds(HOST))
        return sp._live["printers"]["auto-kxa"]["units"][0][0]

    def replace(self):
        sp.watch_peer_links()
        self.assertEqual(self.refresh()["spool_id"], 21)
        self.publish("New Kobra")
        self.docs["kobracontrol"]["locations"].append({"host": "kxb.example", "name": "Old Kobra"})

    def assert_replaced(self):
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "New Kobra S1"}),
                                      ("PATCH", "spool/22", {"location": None})])

    def test_report_replaces_aliases_before_the_next_beat(self):
        self.replace()
        self.assertEqual(self.refresh()["spool_id"], 22)
        self.assertFalse(sp.slot_bind(21, "auto-kxa", 0, False)["ok"])
        self.assertTrue(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assert_replaced()

    def test_unbind_uses_the_new_report_before_the_next_beat(self):
        self.replace()
        self.refresh()
        self.assertTrue(sp.slot_bind(22, "auto-kxa", 0, False)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/22", {"location": None})])

    def test_stale_report_cannot_write_after_an_address_change(self):
        self.replace()
        self.assertFalse(sp.slot_bind(21, "auto-kxa", 0, False)["ok"])
        self.assertFalse(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assertEqual(self.calls, [])

    def test_provider_and_trays_change_together(self):
        self.publish("New Kobra", "lan")
        sp.watch_peer_links()
        self.assertEqual(self.refresh()["spool_id"], 21)
        self.publish("Old Kobra", host="kxb.example")
        sp.watch_peer_links()
        apply = sp._live_updates.live_apply

        def edit_after_apply(*args, **kwargs):
            apply(*args, **kwargs)
            self.assertTrue(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])

        with mock.patch.object(sp._live_updates, "live_apply", side_effect=edit_after_apply):
            self.assertEqual(self.refresh()["spool_id"], 22)
        self.assert_replaced()

    def test_new_foreign_claim_protects_the_slot_before_the_next_beat(self):
        sp.watch_peer_links()
        self.assertEqual(self.refresh()["spool_id"], 21)
        self.docs["crealitycontrol"] = {"locations": [{"host": HOST, "name": " OLD  KOBRA "}]}
        self.assertFalse(sp.slot_bind(21, "auto-kxa", 0, False)["ok"])
        self.assertFalse(self.refresh().get("linked"))
        self.assertFalse(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assertEqual(self.calls, [])

    def test_device_change_during_stock_read_stops_patch(self):
        sp.watch_peer_links()
        self.refresh()
        read = sp._editor._slot_spool

        def replace(sid):
            self.publish("Old Kobra", device="another")
            return read(sid)

        with mock.patch.object(sp._editor, "_slot_spool", side_effect=replace):
            self.assertFalse(sp.slot_bind(21, "auto-kxa", 0, False)["ok"])
        self.assertEqual(self.calls, [])

    def test_change_after_link_stops_cleanup_of_the_previous_occupant(self):
        sp.watch_peer_links()
        self.refresh()
        read = sp._editor._slot_spool

        def replace(sid):
            if sid == 21:
                self.publish("New Kobra")
            return read(sid)

        with mock.patch.object(sp._editor, "_slot_spool", side_effect=replace):
            result = sp.slot_bind(1, "auto-kxa", 0, True)
        self.assertFalse(result["ok"])
        self.assertTrue(result["patched"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Old Kobra S1"})])

    def test_foreign_model_does_not_become_an_alias_after_unload(self):
        self.spools[1]["location"] = "Anycubic Kobra X S1"
        self.docs["crealitycontrol"] = {"locations": [{"host": "kxb.example", "name": "Anycubic Kobra X"}]}
        sp.watch_peer_links()
        self.assertFalse(self.refresh().get("linked"))
        del self.docs["crealitycontrol"]
        sp.watch_peer_links()
        self.assertFalse(self.refresh().get("linked"))
        self.assertFalse(sp.slot_bind(21, "auto-kxa", 0, False)["ok"])
        self.assertTrue(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Old Kobra S1"})])

    def test_report_keeps_intentional_aliases_including_the_model(self):
        self.spools[1]["location"] = "Anycubic Kobra X S1"
        self.docs["kobracontrol"]["locations"].append({"host": HOST, "name": "Anycubic Kobra X"})
        sp.watch_peer_links()
        self.assertEqual(self.refresh()["spool_id"], 21)
        self.assertTrue(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Old Kobra S1"}),
                                      ("PATCH", "spool/21", {"location": None})])


class KobraHandover(MultiBase):
    def setUp(self):
        super().setUp()
        self.enterContext(mock.patch.dict(sp._live["links"]))
        self.enterContext(mock.patch.object(sp, "current_spools", return_value=self.spools))
        self.printer = {"host": HOST, "family": "kobra-lan", "name": "Old Kobra", "connected": True,
                        "boxes_reported": True, "boxes": [{"id": 0, "slots": [SLOT]}]}
        peer = entry("kobracontrol", [self.printer])
        self.enterContext(mock.patch.object(sp._mesh._registry(), "entries", {"kobracontrol": peer}))
        self.spools.extend([spool(21, "Old Kobra S1"), spool(22, "New Kobra S1")])
        self.doc = kobra_presence("New Kobra", HOST, session=peer["session"],
                                  locations=[{"host": HOST, "name": "New Kobra"}],
                                  printers=[{"host": HOST, "connected": True, "boxes": [], "boxes_reported": True,
                                             "holder": {"type": "ABS"}}])
        self.publish("first-device")

    def publish(self, device):
        self.doc["printers"][0]["device"] = device
        self.write("kobracontrol", self.doc)

    def refresh(self):
        sp._kx_from_kobra("auto-kxa", {"ip": HOST, "name": "Kobra"}, sp.kobra_holds(HOST))
        return sp._live["printers"]["auto-kxa"]["units"][0][0]

    def test_presence_renames_the_slot_before_the_mesh_updates_its_display_name(self):
        sp.watch_peer_links()
        self.assertEqual(self.refresh()["spool_id"], 22)
        self.assertFalse(sp.slot_bind(21, "auto-kxa", 0, False)["ok"])
        self.assertTrue(sp.slot_bind(1, "auto-kxa", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "New Kobra S1"}),
                                      ("PATCH", "spool/22", {"location": None})])

    def change_during_read(self, device, on):
        self.printer["name"] = self.doc["locations"][0]["name"] = "Anycubic Kobra X"
        self.spools[1]["location"] = "Anycubic Kobra X S1"
        self.publish("first-device")
        self.assertEqual(self.refresh()["spool_id"], 21)
        read = sp._editor._slot_spool

        def swap(sid):
            self.publish(device)
            return read(sid)

        with mock.patch.object(sp._editor, "_slot_spool", side_effect=swap):
            self.assertFalse(sp.slot_bind(1 if on else 21, "auto-kxa", 0, on)["ok"])
        self.assertEqual(self.calls, [])

    def test_device_change_during_a_read_stops_unbind_even_with_the_same_model_name(self):
        self.change_during_read("second-device", False)

    def test_device_loss_during_a_read_stops_bind(self):
        self.change_during_read("", True)

    def test_disagreeing_device_ids_reserve_the_printer_but_never_authorize_a_write(self):
        self.printer["name"] = "New Kobra"
        self.refresh()
        self.printer["device"] = "second-device"
        self.assertFalse(sp.kobra_holds(HOST)["connected"])
        self.assertFalse(sp.slot_bind(22, "auto-kxa", 0, False)["ok"])
        self.assertEqual(self.calls, [])

    def test_complete_mesh_keeps_its_slots_when_the_file_has_no_device(self):
        self.printer["name"] = "New Kobra"
        del self.doc["printers"][0]["device"]
        self.write("kobracontrol", self.doc)
        self.assertNotIn("holder", sp.kobra_holds(HOST))
        self.assertEqual(self.refresh()["spool_id"], 22)
        self.assertTrue(sp.slot_bind(22, "auto-kxa", 0, False)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/22", {"location": None})])


if __name__ == "__main__":
    unittest.main()
