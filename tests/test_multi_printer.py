"""Several printers of one model: each card reads and writes only its own slot links (the printer names U1 Control
and Kobra Control publish per address in their presence "locations"), a slice plan books only the printer it was
sliced for, a rename keeps the live link, and a report in flight after removal is dropped. No printer and no
Spoolman is contacted: spoolman_call is a fake."""

import threading
import time
import unittest
from unittest import mock

from fake_locations import location_api
from test_slot_bind import KOBRA, U1, spool
from test_spool_sync import PeerFiles, kobra_presence, sp

ELEGOO = "Elegoo Centauri Carbon 0.4 nozzle"
PRINTERS = [{"target": U1, "label": "Snapmaker U1", "model": "Snapmaker U1",
             "hosts": ["http://u1a.example", "http://u1b.example"]},
            {"target": KOBRA, "label": "Anycubic Kobra X", "model": "Anycubic Kobra X",
             "hosts": ["http://kxa.example", "http://kxb.example"]},
            {"target": ELEGOO, "label": "Elegoo Centauri Carbon", "model": "Elegoo Centauri Carbon",
             "hosts": ["http://cca.example", "http://ccb.example"]}]
AUTO = [{"id": f"auto-{key}", "name": name, "ip": f"http://{key}.example", "units": [], "kind": "moonraker", "auto": True}
        for key, name in (("u1a", "Snapmaker U1"), ("u1b", "Snapmaker U1"), ("kxa", "Anycubic Kobra X"),
                          ("kxb", "Anycubic Kobra X"), ("cca", "CC Left"), ("ccb", "CC Right"))]
BIND = {"auto-u1a": "T", "auto-u1b": "T", "auto-kxa": "S", "auto-kxb": "S", "auto-cca": "C", "auto-ccb": "C"}


def presence(plugin, locations, **extra):
    return {**kobra_presence(), "plugin": plugin, "locations": locations, **extra}


class MultiBase(PeerFiles):
    def setUp(self):
        PeerFiles.setUp(self)
        sp._peer.update(locations={})
        self.calls = []
        self.spools = [spool(1)]
        for patch in (mock.patch.dict(sp._ui_snap, {"printers": PRINTERS}, clear=True),
                      mock.patch.object(sp, "spoolman_call", side_effect=location_api(self.spools, self.calls))):
            patch.start()
            self.addCleanup(patch.stop)
        before = list(sp._auto_printers)
        sp._auto_printers[:] = [dict(p) for p in AUTO]
        self.addCleanup(lambda: sp._auto_printers.__setitem__(slice(None), before))
        with sp._live_lock:
            for pid, letter in BIND.items():
                sp._live["printers"][pid] = {"name": pid, "units": {}, "ext": {}, "time": 0.0, "bind": letter}
        self.addCleanup(lambda: [sp._live["printers"].pop(pid, None) for pid in BIND])
        patch = mock.patch.dict(sp._spool_cache, {"spools": self.spools})
        patch.start()
        self.addCleanup(patch.stop)

    def u1_names(self):
        self.write("u1control", presence("u1control", [{"host": "http://u1a.example:7125", "name": "Garage U1"},
                                                        {"host": "u1b.example", "name": "Office U1"}]))
        sp.watch_peer_links()


class LocationsTest(MultiBase):
    def test_each_u1_reads_its_own_name_and_never_the_others(self):
        self.u1_names()
        garage = sp.location_names(U1, "http://u1a.example")
        self.assertEqual(garage[0], "Garage U1")
        self.assertNotIn("Office U1", garage)
        self.assertEqual(sp.location_others("http://u1a.example"), ("Office U1",))
        office_spool = [spool(7, "Office U1 T2")]
        self.assertIsNone(sp.spool_at_location(office_spool, garage, 2, sp.location_others("http://u1a.example")))
        self.assertEqual(sp.spool_at_location(office_spool, sp.location_names(U1, "http://u1b.example"), 2,
                                              sp.location_others("http://u1b.example"))["id"], 7)
        # A name only ending in "U1" that no printer publishes still binds loosely, as before.
        self.assertEqual(sp.spool_at_location([spool(8, "Shed U1 T2")], garage, 2,
                                              sp.location_others("http://u1a.example"))["id"], 8)

    def test_u1_card_reads_its_own_toolheads(self):
        self.u1_names()
        self.spools += [spool(7, "Office U1 T1"), spool(9, "Garage U1 T1")]
        config = {"filament_exist": [True], "filament_type": ["PLA"], "filament_color_rgba": ["FF0000FF"]}
        tray = sp.head_tray(0, config, {}, self.spools, U1, "http://u1a.example")
        self.assertEqual(tray["spool_id"], 9)
        tray = sp.head_tray(0, config, {}, [spool(7, "Office U1 T1")], U1, "http://u1a.example")
        self.assertNotEqual(tray.get("linked"), "u1control")   # Office's link is not this toolhead's

    def test_link_writes_this_printers_name_and_clears_only_its_exact_links(self):
        self.u1_names()
        self.spools += [spool(7, "Office U1 T1"), spool(8, "Garage U1 T1"), spool(9, "Shed U1 T1")]
        self.assertTrue(sp.slot_bind(1, "auto-u1a", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Garage U1 T1"}),
                                      ("PATCH", "spool/8", {"location": None})])

    def test_without_locations_the_clear_loop_stays_loose(self):
        # An older U1 Control publishes no names: "Workshop U1 T1" may be this U1's own link, so it is cleared
        # too, else two spools would show in one toolhead.
        self.spools += [spool(3, "Snapmaker U1 T1"), spool(9, "Workshop U1 T1")]
        self.assertTrue(sp.slot_bind(1, "auto-u1a", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Snapmaker U1 T1"}),
                                      ("PATCH", "spool/3", {"location": None}), ("PATCH", "spool/9", {"location": None})])

    def test_a_host_not_yet_published_keeps_the_model_name(self):
        # Kobra Control published only kxa, under the model name: kxb still reads and writes the model name.
        self.write("kobracontrol", presence("kobracontrol", [{"host": "kxa.example", "name": "Anycubic Kobra X"}]))
        sp.watch_peer_links()
        self.assertEqual(sp.location_names(KOBRA, "http://kxb.example"), ("Anycubic Kobra X",))
        self.assertTrue(sp.slot_bind(1, "auto-kxb", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Anycubic Kobra X S1"})])

    def test_kobra_printer_moves_before_the_mesh(self):
        from test_slot_handover import SplitKobra

        def run(case, listed, stage, action):
            case.setUp()
            sp._peer.update(listed={})
            self.assertEqual(case.card()["spool_id"], 7)
            entry = case.entries[case.plugin]
            printer = dict(host=case.b, name="Kobra   X Sala")
            hold = dict(entry["printers"][0], host=case.b, device="B")

            def move():
                case.write(case.plugin, presence(case.plugin, [printer] if listed else [], printer=printer,
                                                 printers=[hold], session=entry["session"]))

            if stage in ("before", "beat"):
                move()
            if stage == "beat":
                sp.watch_peer_links()
            during = (1 if action == "bind" else 7) if stage == "get" else None
            if stage == "cleanup":
                during = 7
            with mock.patch.object(case, "transfer", move):
                case.check_action(action, during=during, expected=[case.link] if stage == "cleanup" else [])
            self.assertEqual(sp.spoolman_call("GET", "spool/7")["location"], case.location)

        for listed in (False, True):
            for stage in ("before", "beat", "get", "cleanup"):
                for action in (("bind",) if stage == "cleanup" else ("bind", "unbind")):
                    with self.subTest(listed=listed, stage=stage, action=action):
                        case = SplitKobra()
                        try:
                            run(case, listed, stage, action)
                        finally:
                            case.doCleanups()

    def test_legacy_kobra_handover_protects_the_new_owner(self):
        a, b, model = "kxa.example", "kxb.example", "Anycubic Kobra X"
        slot = dict(index=0, type="PLA", color=[255, 0, 0], status=5)
        hold = dict(host=a, device="dev-A", connected=True, boxes_reported=True, boxes=[dict(id=0, slots=[slot])])
        self.enterContext(mock.patch.object(sp._mesh._registry(), "entries", {}))

        def publish(host, listed, holds):
            doc = kobra_presence(model, host=host, printers=holds)
            if listed:
                doc["locations"] = [doc["printer"]]
            self.write("kobracontrol", doc)
            sp.watch_peer_links()

        def owner():
            return sp.kx_tray(0, slot, self.spools, KOBRA, 1, "http://" + b).get("spool_id")

        for kind in ("tray", "direct", "legacy-history", "legacy-only", "tray-only"):
            for bind in (True, False):
                with self.subTest(kind=kind, bind=bind):
                    self.spools[:] = [spool(1), spool(7, model + " S1")]
                    self.calls.clear()
                    sp.spoolman_call.side_effect = location_api(self.spools, self.calls)
                    sp._peer.update(listed={})
                    holds = [hold] if kind in ("tray", "tray-only") else []
                    publish(a, kind in ("tray", "direct"), holds)
                    publish(b, kind == "legacy-history", holds)
                    sp.watch_peer_links()
                    state = sp._live["printers"]["auto-kxa"]
                    held = sp.kobra_holds(a)
                    if holds:
                        self.assertEqual(held["device"], "dev-A")
                        self.assertTrue(held["connected"] and held["boxes_reported"])
                        self.assertNotIn("names", held)
                        sp._kx_from_kobra("auto-kxa", dict(ip="http://" + a, name=model), held)
                    else:
                        self.assertIsNone(held)
                        tray = sp.kx_tray(0, slot, self.spools, KOBRA, 1, "http://" + a)
                        state.update(units={0: {0: tray}}, slot_source=None, via="")
                    self.assertEqual(owner(), 7)
                    result = sp.slot_bind(1 if bind else 7, "auto-kxa", 0, bind)
                    self.assertFalse(result["ok"])
                    self.assertEqual(self.calls, [])
                    self.assertEqual(owner(), 7)

    def test_two_kobras_one_unnamed(self):
        self.write("kobracontrol", presence("kobracontrol", [{"host": "kxa.example", "name": "Anycubic Kobra X"},
                                                             {"host": "kxb.example", "name": "Shop"}]))
        sp.watch_peer_links()
        self.assertEqual(sp.location_names(KOBRA, "http://kxa.example"), ("Anycubic Kobra X",))
        shop = sp.location_names(KOBRA, "http://kxb.example")
        self.assertEqual(shop, ("Shop",))
        self.assertIsNone(sp.spool_at_kx_slot([spool(5, "Anycubic Kobra X S1")], shop, 1))
        self.spools.append(spool(5, "Anycubic Kobra X S1"))
        self.assertTrue(sp.slot_bind(1, "auto-kxb", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "Shop S1"})])

    def test_kobra_bare_address_matches_its_card(self):
        # X6: Kobra Control publishes the address as typed; Spooler's presets hold http://host.
        self.write("kobracontrol", kobra_presence("Workshop", host="kxb.example"))
        sp.watch_peer_links()
        self.assertEqual(sp.target_for_host("kxb.example"), KOBRA)
        self.assertEqual(sp.location_names(KOBRA, "http://kxb.example"), ("Anycubic Kobra X", "Workshop"))
        self.assertEqual(sp.location_names(KOBRA, "http://kxa.example"), ("Anycubic Kobra X",))

    def test_bad_locations_are_ignored_and_capped(self):
        many = [{"host": f"10.0.{i // 250}.{i % 250}", "name": f"P{i}"} for i in range(500)]
        bad = ["x", {"host": 5, "name": "A"}, {"host": "h.example"}, {"host": "", "name": "B"},
               {"host": "h.example", "name": "   "}, {"host": "x" * 1000, "name": "C"}]
        self.write("u1control", presence("u1control", bad + many))
        sp.watch_peer_links()
        found = sp._peer["locations"]["u1control"]
        self.assertLessEqual(len(found), sp.PEER_LOCATIONS)
        self.assertTrue(all(isinstance(h, str) and h and isinstance(n, str) and n for h, n in found))
        self.write("u1control", presence("u1control", {"host": "a"}))
        sp.watch_peer_links()
        self.assertEqual(sp._peer["locations"]["u1control"], [])

    def test_stopped_peer_publishes_nothing(self):
        self.write("u1control", presence("u1control", [{"host": "u1a.example", "name": "Garage U1"}], state="stopped"))
        sp.watch_peer_links()
        self.assertEqual(sp.location_names(U1, "http://u1a.example"), ("Snapmaker U1",))

    def test_u1_bound_respects_other_printers(self):
        self.write("kobracontrol", presence("kobracontrol", [{"host": "kxa.example", "name": "Bench U1"}]))
        sp.watch_peer_links()
        self.assertFalse(sp.u1_bound("Bench U1 T1"))
        self.assertTrue(sp.u1_bound("Shed U1 T1"))
        self.u1_names()
        self.assertTrue(sp.u1_bound("Office U1 T3"))

    def test_two_centauri_carbons_link_under_their_own_names(self):
        left = sp.location_names(ELEGOO, "http://cca.example", "CC Left")
        self.assertEqual(left, ("CC Left",))   # the model label is shared by both: neither reads it
        self.assertTrue(sp.slot_bind(1, "auto-cca", 0, True)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "CC Left C1"})])
        self.assertIsNone(sp.spool_at_slot([spool(4, "CC Right C1")], left, "C", 1))

    def test_a_single_centauri_carbon_still_reads_links_under_its_model(self):
        sp._auto_printers[:] = [p for p in sp._auto_printers if p["id"] != "auto-ccb"]
        names = sp.location_names(ELEGOO, "http://cca.example", "CC Left")
        self.assertEqual(names, ("CC Left", "Elegoo Centauri Carbon"))
        self.assertEqual(sp.spool_at_slot([spool(4, "Elegoo Centauri Carbon C2")], names, "C", 2)["id"], 4)


class SlicePlanTest(unittest.TestCase):
    SLOTS = [{"n": 1, "grams": 10.0, "preset": "P", "colour": "FF0000", "material": "PLA"}]

    def setUp(self):
        for patch in (mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(sp, "_local_sync"),
                      mock.patch.object(sp, "usage_mode", return_value="auto"),
                      mock.patch.object(sp, "usage_load", return_value={"prints": [], "active": {}, "last": {}, "done": []}),
                      mock.patch.dict(sp._local, {"auto-a": {"link": {"ip": "http://a.example"}},
                                                  "auto-b": {"link": {"ip": "http://b.example"}}}),
                      mock.patch.dict(sp._usage, {"plan": None})):
            patch.start()
            self.addCleanup(patch.stop)

    def start(self, pid):
        state = {"name": pid, "link": pid, "units": {}, "ext": {}, "book_ok": True, "idle_seen": True,
                 "job": {"gcode_state": "RUNNING", "mc_percent": 1, "subtask_name": "cube", "gcode_file": "cube.gcode"}}
        sp.usage_track(pid, state, True)
        return state["run"]["plan"]

    def test_plan_goes_to_the_printer_sliced_for(self):
        sp.usage_plan(self.SLOTS, "http://b.example:7125", "Preset B")
        self.assertIsNone(self.start("auto-a"))
        self.assertEqual(self.start("auto-b")[0]["grams"], 10.0)
        self.assertIsNotNone(self.start("auto-b"))   # a reprint without a new slice keeps it

    def test_a_print_long_after_the_slice_gets_no_plan(self):
        """SPL-004 (owner): a print started more than 30 minutes after the last slice is not given its grams."""
        sp.usage_plan(self.SLOTS, "http://b.example:7125", "Preset B")
        with mock.patch.object(sp._netprinters.time, "time", return_value=time.time() + 31 * 60):
            self.assertIsNone(self.start("auto-b"))

    def test_plan_for_an_unlinked_host_or_a_single_printer_is_taken(self):
        sp.usage_plan(self.SLOTS, "http://c.example")
        self.assertIsNotNone(self.start("auto-a"))
        sp.usage_plan(self.SLOTS, "http://b.example")
        del sp._local["auto-b"]
        self.assertIsNotNone(self.start("auto-a"))

    def test_plan_for_the_printer_chosen_for_the_preset(self):
        with mock.patch.object(sp, "slice_map", return_value={"Preset B": "auto-b"}):
            sp.usage_plan(self.SLOTS, "", "Preset B")
        self.assertIsNone(self.start("auto-a"))
        self.assertIsNotNone(self.start("auto-b"))

    def test_plan_with_no_printer_named_goes_to_the_next_print(self):
        sp.usage_plan(self.SLOTS)
        self.assertIsNotNone(self.start("auto-a"))
        self.assertIsNotNone(self.start("auto-b"))


class RenameTest(unittest.TestCase):
    def test_rename_keeps_the_live_link(self):
        stop, thread = threading.Event(), mock.Mock(is_alive=lambda: True)
        link = {"ip": "http://k.example", "name": "Old", "kind": "moonraker"}
        cfg = [{"id": "auto-k", "kind": "moonraker", "ip": "http://k.example", "name": "New"}]
        with mock.patch.dict(sp._local, {"auto-k": {"link": link, "stop": stop, "thread": thread}}, clear=True), \
                mock.patch.object(sp, "printers_cfg", return_value=cfg), mock.patch.object(sp, "read_codes", return_value={}):
            with sp._live_lock:
                sp._live["printers"]["auto-k"] = {"name": "Old", "units": {}, "ext": {}, "time": 0.0, "book_ok": True}
            self.addCleanup(sp._live["printers"].pop, "auto-k", None)
            sp._local_sync()
            self.assertIs(sp._local["auto-k"]["link"], link)
        self.assertFalse(stop.is_set())
        self.assertEqual(link["name"], "New")
        self.assertEqual(sp._live["printers"]["auto-k"]["name"], "New")
        self.assertTrue(sp._live["printers"]["auto-k"]["book_ok"])


class RemovedReportTest(unittest.TestCase):
    def test_bambu_report_after_removal_is_dropped(self):
        stop = threading.Event()

        def fake_run(sock, user, code, topics, push, on_report, alive):
            stop.set()   # the printer was removed while this report was on its way
            on_report("SERIAL", {"print": {"ams": {"ams": []}}})

        context = mock.MagicMock()
        with mock.patch.object(sp.socket, "create_connection", return_value=mock.MagicMock()), \
                mock.patch.object(sp.ssl, "create_default_context", return_value=context), \
                mock.patch.object(sp, "_mqtt_run", fake_run):
            sp._local_session("bambu-x", {"ip": "192.0.2.9", "serial": "SERIAL", "code": "1", "name": "X1"}, stop)
        self.assertNotIn("bambu-x", sp._live["printers"])
        sp._live["links"].pop("bambu-x", None)

    def test_kobra_control_report_after_removal_is_dropped(self):
        stop = threading.Event()
        stop.set()
        sp._kx_from_kobra("auto-kgone", {"ip": "http://kgone.example", "name": "Gone"},
                          {"connected": True, "boxes": []}, stop)
        self.assertNotIn("auto-kgone", sp._live["printers"])
        sp._live["links"].pop("auto-kgone", None)

    def test_elegoo_report_after_removal_is_dropped(self):
        stop = threading.Event()
        stop.set()
        sp._apply("auto-gone", {"ip": "http://gone.example", "name": "Gone"}, {}, {}, stop)
        self.assertNotIn("auto-gone", sp._live["printers"])
        self.assertNotIn("auto-gone", sp._shown)


if __name__ == "__main__":
    unittest.main()


class TwoMoonrakersOnOneHost(unittest.TestCase):
    """SPL-136: two printers behind one host on different ports keep their own link names."""

    def test_each_port_reads_its_own_name(self):
        with mock.patch.dict(sp._peer, {"locations": {"u1control": [("pi.local:7125", "Left U1"), ("pi.local:7126", "Right U1")]}}):
            self.assertEqual(sp._peers.location_write("", "http://pi.local:7125"), "Left U1")
            self.assertEqual(sp._peers.location_write("", "http://pi.local:7126"), "Right U1")
            self.assertIn("Right U1", sp._peers.location_others("http://pi.local:7125"))
