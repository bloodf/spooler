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

    def test_model_handover_survives_repeated_cache_refreshes(self):
        printer = next(p for p in sp._auto_printers if p["id"] == self.pid)
        name = printer["name"]
        self.spools[1]["location"] = name + " " + self.location.split()[-1]

        def publish(host, mesh):
            row = {"host": host, "name": name}
            if mesh:
                printers = [dict(row, family="moonraker")] if self.plugin == "u1control" else []
                self.registry.entries[self.plugin] = entry(self.plugin, printers)
            self.write(self.plugin, presence(self.plugin, [row], printer={}, session=self.registry.entries[self.plugin]["session"]))

        for scenario in ("model_sync_beat", "model_seen", "model_three"):
            publish(printer["ip"], True)
            sp.watch_peer_links()
            if scenario == "model_seen":
                publish("other.example", False)
                sp.watch_peer_links()
            publish("other.example", True)
            if scenario == "model_three":
                publish("third.example", False)
            sp.watch_peer_links()
            sp.watch_peer_links()
            for on in (True, False):
                with self.subTest(scenario=scenario, on=on):
                    self.assertFalse(sp.slot_bind(1 if on else 7, self.pid, 0, on)["ok"])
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

    def test_published_alias_beats_a_more_recent_model_link(self):
        self.spools[0].update(location="Snapmaker U1 T1", last_used="2026-12-28")
        tray = sp.head_tray(0, {"filament_exist": [True]}, {}, self.spools, U1, "http://u1a.example")
        self.assertEqual(tray["spool_id"], 7)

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


class SplitPublication:
    """The presence file can move a name before the same session updates its mesh entry."""

    def setUp(self):
        super().setUp()
        self.entries = {}
        self.enterContext(mock.patch.object(sp._mesh._registry(), "entries", self.entries))
        self.enterContext(mock.patch.dict(sp._live["links"]))
        self.enterContext(mock.patch.object(sp, "current_spools", return_value=self.spools))
        self.enterContext(mock.patch.object(sp, "get_settings", return_value={
            "spool_source": "spoolman", "spoolman_url": "https://stock.invalid"}))
        self.enterContext(mock.patch.dict(sp._spoolman_sync._origin, key=None, gen=0))
        self.spools.append(spool(7, self.location))
        self.link = ("PATCH", "spool/1", {"location": self.location})
        self.clear = ("PATCH", "spool/7", {"location": None})
        self.publish(self.a, mesh=True)

    def publish(self, host, *, mesh=False, device="", aliases=()):
        item = {"host": host, "name": self.location.rsplit(" ", 1)[0]}
        kobra = self.plugin == "kobracontrol"
        boxes = [{"id": 0, "slots": [{"index": 0, "type": "PLA", "color": [255, 0, 0], "status": 5}]}]
        hold = {"host": host, "connected": True, "boxes_reported": True, "boxes": boxes}
        if mesh:
            printer = dict(hold, name=item["name"], family="kobra-lan") if kobra else dict(item, family="moonraker")
            self.entries[self.plugin] = entry(self.plugin, [printer])
        self.write(self.plugin, presence(self.plugin, [item, *aliases], session=self.entries[self.plugin]["session"],
                                         printer=item if kobra else {}, printers=[dict(hold, device=device)] if kobra else []))

    def transfer(self, *, synced=False):
        self.publish(self.b, mesh=synced, device="second-device")

    def card(self):
        sp.watch_peer_links()
        state = sp._live["printers"][self.pid]
        if self.plugin == "u1control":
            config = {"filament_exist": [True], "filament_type": ["PLA"], "filament_color_rgba": ["FF0000FF"]}
            tray = sp.head_tray(0, config, {}, self.spools, U1, "http://" + self.a)
            state.update(units={0: {0: tray}})
            return tray
        held = sp.kobra_holds(self.a)
        self.assertTrue(held["connected"])
        self.assertEqual(held["device"], "")
        sp._kx_from_kobra(self.pid, {"ip": "http://" + self.a, "name": "Anycubic Kobra X"}, held)
        return state["units"][0][0]

    def check_action(self, action, *, during=None, expected=(), ok=False):
        read = sp._editor._slot_spool

        def get(sid):
            result = read(sid)
            if sid == during:
                self.transfer()
            return result

        with mock.patch.object(sp._editor, "_slot_spool", side_effect=get) as reads:
            result = sp.spool_action({"type": "spool_action", "action": action, "id": 1 if action == "bind" else 7,
                                      "printer": self.pid, "slot": 0, "origin": sp.current_origin()[1]})
        if during:
            reads.assert_any_call(during)
        self.assertEqual(self.calls, list(expected))
        self.assertIs(result["ok"], ok)
        self.assertEqual(bool(result.get("patched")), bool(expected))

    def test_session_swap_cannot_make_an_exclusive_name_shared(self):
        self.assertEqual(self.card()["spool_id"], 7)
        peer = self.entries[self.plugin]
        peer["session"] = "replacement"
        row = peer["printers"][0]
        peer["printers"] = [dict(row, name="Bench"), dict(row, host=self.b)]
        for action in ("bind", "unbind"):
            self.check_action(action)
        sp.watch_peer_links()
        self.assertEqual(sp._peer["locations"][self.plugin][0], (self.a, "Bench"))

    def test_stable_bind_without_device_id(self):
        self.assertEqual(self.card()["spool_id"], 7)
        self.check_action("bind", ok=True, expected=[self.link, self.clear])

    def test_stable_unbind_without_device_id(self):
        self.assertEqual(self.card()["spool_id"], 7)
        self.check_action("unbind", ok=True, expected=[self.clear])

    def test_file_ahead_before_card(self):
        self.publish(self.a, device="first-device")
        self.transfer()
        self.assertFalse(self.card().get("linked"))
        for action in ("bind", "unbind"):
            with self.subTest(action=action):
                self.check_action(action)

    def test_file_ahead_before_action(self):
        self.assertEqual(self.card()["spool_id"], 7)
        self.transfer()
        for action in ("bind", "unbind"):
            with self.subTest(action=action):
                self.check_action(action)

    def test_synchronized_before_action(self):
        self.assertEqual(self.card()["spool_id"], 7)
        self.transfer(synced=True)
        for action in ("bind", "unbind"):
            with self.subTest(action=action):
                self.check_action(action)

    def test_file_ahead_during_bind_get(self):
        self.assertEqual(self.card()["spool_id"], 7)
        self.check_action("bind", during=1)

    def test_file_ahead_during_unbind_get(self):
        self.assertEqual(self.card()["spool_id"], 7)
        self.check_action("unbind", during=7)

    def test_file_ahead_during_cleanup(self):
        self.assertEqual(self.card()["spool_id"], 7)
        self.check_action("bind", during=7, expected=[self.link])
        self.assertEqual(self.spools[1]["location"], self.location)

    def test_normalized_model_handover_blocks_fallback_until_the_name_returns(self):
        model = next(p["name"] for p in sp._auto_printers if p["id"] == self.pid)
        self.location = model + " " + self.location.split()[-1]
        self.spools[1]["location"] = self.location
        self.publish(self.a, mesh=True)
        self.entries[self.plugin]["printers"][0]["name"] = model.upper().replace(" ", "  ")
        self.transfer()
        self.assertFalse(self.card().get("linked"))
        self.check_action("bind")
        self.publish(self.a)
        self.assertEqual(self.card()["spool_id"], 7)
        self.check_action("unbind", ok=True, expected=[self.clear])

    def test_explicitly_shared_name_stays_valid(self):
        self.publish(self.b, aliases=[{"host": self.a, "name": self.location.rsplit(" ", 1)[0]}])
        self.assertEqual(self.card()["spool_id"], 7)
        self.check_action("unbind", ok=True, expected=[self.clear])


class SplitU1(SplitPublication, MultiBase):
    plugin, pid = "u1control", "auto-u1a"
    a, b = "u1a.example", "u1b.example"
    location = "Garage U1 T1"


class SplitKobra(SplitPublication, MultiBase):
    plugin, pid = "kobracontrol", "auto-kxa"
    a, b = "kxa.example", "kxb.example"
    location = "Kobra X Sala S1"

    def prepare_report(self, explicit):
        row = self.entries[self.plugin]["printers"][0]
        if explicit:
            row["link_name"] = row["name"]
        else:
            row["name"] = ""
            self.location = "Anycubic Kobra X S1"
            self.link = ("PATCH", "spool/1", {"location": self.location})
            self.spools[1]["location"] = self.location
            self.write(self.plugin, presence(self.plugin, [], printer={}, session=self.entries[self.plugin]["session"]))
        self.assertEqual(self.card()["spool_id"], 7)

    def transfer(self, *, synced=False):
        if self.entries[self.plugin]["printers"][0].get("link_name"):
            self.publish(self.b, aliases=[{"host": self.a, "name": "Bench"}])
        else:
            super().transfer(synced=synced)
        if not synced:
            held = sp.kobra_holds(self.a)
            self.assertTrue(held["connected"] and held["boxes_reported"] and held["boxes"])

    def test_unnamed_get(self):
        self.prepare_report(False)
        self.check_action("bind", during=1)
        self.prepare_report(False)
        self.check_action("unbind", during=7)

    def test_explicit_rename(self):
        self.prepare_report(True)
        self.transfer()
        for action in ("bind", "unbind"):
            self.check_action(action)

    def test_unnamed_cleanup(self):
        self.prepare_report(False)
        self.check_action("bind", during=7, expected=[self.link])

    def test_explicit_cleanup(self):
        self.prepare_report(True)
        self.check_action("bind", during=7, expected=[self.link])
