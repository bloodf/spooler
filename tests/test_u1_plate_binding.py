"""A U1 plate may use a third-party spool explicitly linked to the sliced preset (#218)."""

import json
import unittest
from types import SimpleNamespace
from unittest import mock

from fake_bundle import U1, Collection, Preset
from plugin_loader import load
from test_stale_companion_locations import entry

sp, orca = load()
HOST = "http://press.invalid:7125"
MODEL = "Snapmaker U1"
PRESET = "PETG High Flow @Snapmaker U1"
COLOURS = ("FFFFFF", "DA2000", "0044AB", "222222")


def spool(n, weight):
    filament = {"id": 50 + n, "name": f"PETG {n}", "vendor": {"name": f"Other {n}"},
                "material": "PETG", "color_hex": COLOURS[n - 1]}
    item = {"id": 100 + n, "location": f"{MODEL} T{n}", "remaining_weight": weight,
            "initial_weight": 1000, "price": 30, "filament": filament}
    # Both forms of Spoolman's explicit field are supported.
    (filament if n == 3 else item)["extra"] = {"orca_filament_preset": json.dumps(PRESET)}
    return item


class U1PlateTest(unittest.TestCase):
    def setUp(self):
        self.settings = {"spoolman_url": "https://stock.invalid", "spool_source": "spoolman",
                         "stats": {"cur": "eur"}}
        self.stock = [spool(n, g) for n, g in enumerate((99, 500, 109.999, 110), 1)]
        self.config = {"printer_model": MODEL, "print_host": HOST, "printer_settings_id": U1,
                       "filament_settings_id": ";".join([f'"{PRESET}"'] * 4),
                       "filament_type": ";".join(["PETG"] * 4),
                       "filament_vendor": ";".join(["Snapmaker"] * 4),
                       "filament_colour": ";".join("#" + c for c in COLOURS)}
        printer = {"target": U1, "model": MODEL, "label": MODEL, "hosts": [HOST]}
        compat = {PRESET: {"now": True, "printers": [U1], "cond": ""}}
        self.enterContext(mock.patch.dict(sp._ui_snap, printers=[printer], host=HOST, selected=U1,
                                          preset=U1, user_compat=compat))
        self.enterContext(mock.patch.dict(sp._plate, payload=None, slots=[]))
        self.page = sp.SpoolerPage()
        self.page.post_message = mock.Mock()
        self.enterContext(mock.patch.dict(sp._spoolman_sync._origin, key=None, gen=0))
        self.enterContext(mock.patch.dict(sp._live, printers={}, links={}))
        self.enterContext(mock.patch.dict(sp._peer, locations={}))
        self.enterContext(mock.patch.dict(sp._spool_cache, url="", spools=[], time=0))
        self.enterContext(mock.patch.object(sp, "get_settings", return_value=self.settings))
        self.enterContext(mock.patch.object(sp, "plate_settings", return_value=(True, 10)))
        self.enterContext(mock.patch.object(sp, "push_notice"))
        requests = self.enterContext(mock.patch.object(sp, "_spoolman_open", side_effect=AssertionError))
        self.addCleanup(requests.assert_not_called)
        self.enterContext(mock.patch.object(sp.time, "sleep"))
        self.read = self.enterContext(mock.patch.object(sp, "load_spools",
                                                        return_value={"ok": True, "spools": self.stock}))
        printers = sp.auto_printers(sp._ui_snap)
        self.enterContext(mock.patch.object(sp, "_auto_printers", printers))
        self.pid = printers[0]["id"]
        self.enterContext(mock.patch.dict(sp._local, {self.pid: {"link": printers[0]}}))
        # Use the actual Moonraker and live-state producers, including zero-based tray indices.
        self.report()

    def report(self, **changes):
        status = {"print_task_config": {"filament_exist": [True] * 4,
                                        "filament_type": ["PETG"] * 4,
                                        "filament_color_rgba": [c + "FF" for c in COLOURS]}}
        status["print_task_config"].update(changes)
        doc, heads = sp.moon_report(status, None, self.stock, U1, host=HOST)
        sp.live_apply(self.pid, MODEL, doc, link=self.pid, full=True, track=False)
        sp.moon_mark(self.pid, dict(doc, u1=True), heads)
        sp._live["links"][self.pid] = "live"
        self.state = sp._live["printers"][self.pid]

    def slice(self, grams="100,100,100,100", before_check=None):
        ctx = SimpleNamespace(step=orca.slicing.Step.psGCodePostProcess, gcode_path="plate.gcode",
                              config_value=self.config.get)
        with (mock.patch.object(sp, "read_tail", return_value=["; filament used [g] = " + grams]),
              mock.patch.object(sp, "usage_plan") as plan, mock.patch.object(sp, "slice_fill_ctx") as fill,
              mock.patch.object(sp.threading, "Thread") as worker):
            self.assertEqual(sp.SpoolerFilamentCheck().execute(ctx)[0], "success")
            worker.return_value.start.assert_called_once()
        slots = plan.call_args.args[0]
        fill.assert_called_once_with(ctx, slots)
        self.assertEqual(set(slots[0]), {"n", "grams", "preset", "vendor", "material", "colour", "ams"})
        self.assertEqual(slots[0]["vendor"], "Snapmaker")
        job = worker.call_args.kwargs
        self.page.post_message.reset_mock()
        if before_check:
            before_check()
        job["target"](*job["args"])
        return self.rows()

    def recheck(self):
        self.page.post_message.reset_mock()
        with mock.patch.object(sp, "spawn", side_effect=lambda fn: fn()):
            self.page.on_message({"type": "plate_recheck"})
        return self.rows()

    def rows(self):
        payload = self.page.post_message.call_args.args[0]
        self.assertEqual(payload["type"], "plate")
        return [(row["ids"], row["status"]) for row in payload["rows"]]

    def test_recheck_refreshes_the_card_and_plate_from_the_same_read(self):
        self.stock[0]["remaining_weight"] = 42
        self.assertEqual(self.slice("25"), [([101], "ok")])
        self.stock[0]["remaining_weight"] = 8
        self.stock.append(dict(spool(2, 250), id=190, archived=True))
        self.assertEqual(self.recheck(), [([101], "short")])
        self.assertEqual(self.read.call_count, 2)
        stock, plate = (call.args[0] for call in self.page.post_message.call_args_list)
        self.assertEqual((stock["type"], stock["origin"], stock["cached"]),
                         ("spools", sp.current_origin()[1], True))
        self.assertEqual(stock["spools"][0]["remaining_weight"], 8)
        self.assertEqual(stock["spools"][-1]["id"], 190)
        self.assertNotIn("stock.invalid", str(stock))
        self.assertIn("8.0 g", plate["rows"][0]["detail"])

    def test_recheck_never_publishes_another_origin_or_a_failed_list(self):
        self.slice("25")
        self.read.return_value = {"ok": False}
        self.assertEqual(self.recheck(), [([], "unknown")])
        self.assertEqual(self.page.post_message.call_count, 1)

        def switched(**kwargs):
            self.settings["spoolman_url"] = "https://different.invalid"
            return {"ok": True, "spools": self.stock}

        self.read.side_effect = switched
        self.assertEqual(self.recheck(), [([], "unknown")])
        self.assertEqual(self.page.post_message.call_count, 1)

    def test_source_switch_during_recheck_currency_keeps_the_unverified_panel(self):
        self.slice("25")

        def switch():
            self.settings["spoolman_url"] = "https://different.invalid"
            return "EUR"

        with mock.patch.object(sp, "stats_currency", side_effect=switch):
            self.assertEqual(self.recheck(), [([], "unknown")])
        self.assertEqual(self.page.post_message.call_count, 1)

    def test_four_third_party_spools_and_recheck(self):
        self.assertEqual(self.slice(), [([101], "short"), ([102], "ok"), ([103], "barely"), ([104], "ok")])
        self.stock[0]["remaining_weight"] = 200
        self.stock[2]["remaining_weight"] = 20
        self.assertEqual(self.recheck(), [([101], "ok"), ([102], "ok"), ([103], "short"), ([104], "ok")])
        self.assertEqual(self.read.call_count, 2)

    def test_explicit_factory_preset_is_not_listed_as_a_user_preset(self):
        name = "Snapmaker PETG HF @U1 0.4 nozzle"
        factory = Preset(name, {"filament_vendor": "Snapmaker", "filament_type": "PETG",
                                "compatible_printers": [U1]}, system=True)
        catalog = Collection([factory])
        sp._ui_snap.update(parents=sp.parent_candidates(catalog), user_compat=sp.user_filament_compat(catalog))
        self.config["filament_settings_id"] = name
        self.stock[0]["extra"]["orca_filament_preset"] = name
        self.add_spare()
        self.report()
        self.assertEqual(self.state["units"][0][0]["profile"], "")
        self.assertEqual(self.slice("100"), [([101], "short")])
        parent, = sp._ui_snap["parents"]
        for parents in ([], [parent, parent], [dict(parent, printers=["Other"])], [dict(parent, type="PLA")]):
            with self.subTest(parents=parents):
                sp._ui_snap["parents"] = parents
                self.assertEqual(self.recheck(), [([], "unknown")])
        sp._ui_snap["parents"] = [parent]
        self.stock[0]["extra"].clear()
        self.assertEqual(self.recheck(), [([], "unknown")])

    def add_spare(self):
        spare = spool(1, 900)
        spare.update(id=901, location="Shelf")
        spare["filament"].update(id=901, vendor={"name": "Snapmaker Plus"})
        self.stock.append(spare)
        return spare

    def test_plain_u1_plate_still_checks_generic_stock_without_toolhead_links(self):
        self.add_spare()
        for reel in self.stock:
            reel["location"] = "Shelf"
        self.report()
        self.assertEqual(self.slice("100"), [([901], "ok")])
        self.config["print_host"] = ""
        sp._live["printers"].clear()
        self.assertEqual(self.slice("100"), [([901], "ok")])

    def test_one_bound_head_does_not_disable_an_unrelated_slot(self):
        self.stock[1]["location"] = "Shelf"
        self.stock[1]["filament"]["vendor"] = {"name": "Snapmaker"}
        self.report()
        self.assertEqual(self.slice("100,100"), [([101], "short"), ([102], "ok")])

    def test_a_spool_label_cannot_stand_in_for_the_printer_report(self):
        self.add_spare()
        for change in ({"filament_type": ["PLA"] * 4}, {"filament_type": []},
                       {"filament_color_rgba": []}, {"filament_color_rgba": ["FFFFFFinvalid"]}):
            with self.subTest(change=change):
                self.report(**change)
                self.assertEqual(self.slice("100"), [([], "unknown")])

    def test_loaded_white_beats_a_full_spool_of_the_preset_vendor(self):
        spare = self.add_spare()
        self.assertEqual(self.slice("100"), [([101], "short")])
        self.assertEqual(sp.match_spools(sp._plate["slots"][0], self.stock), [spare])

    def test_conflicts_never_fall_through_to_the_spare(self):
        self.add_spare()
        first = self.stock[0]
        tray = self.state["units"][0][0]
        for obj, changes in (
            (self.config, {"print_host": ""}),  # the UI still points at this U1
            (self.config, {"print_host": "press.invalid:7126"}),
            (self.config, {"filament_settings_id": PRESET + " Copy"}),
            (self.config, {"filament_colour": "#FFFFFE"}),
            (self.settings, {"slice_map": {U1: "different"}}),
            (sp._local, {self.pid: {}}), (sp._ui_snap, {"printers": sp._ui_snap["printers"] * 2}),
            (sp._live["links"], {self.pid: "unreachable"}),
            (self.state, {"time": 1}), (self.state, {"time": sp.time.time() + 60}),
            (self.state, {"bind": "S"}), (self.state, {"heads": False}), (self.state, {"hh": True}),
            (self.state, {"link": "another"}), (self.state, {"units": {}}),
            (tray, {"linked": "printer"}), (tray, {"linked": ""}), (tray, {"spool_id": 103}),
            (tray, {"tray_type": "PLA"}), (tray, {"tray_color": "FFFFFEFF"}), (tray, {"profile": ""}),
            (first, {"location": "Other U1 T1"}), (first, {"location": MODEL + " T3"}),
            (first, {"archived": True}), (first, {"remaining_weight": None}), (first, {"extra": {}}),
            (first, {"extra": {"orca_filament_preset": "PETG High Flow @Other"}}),
            (first["filament"], {"extra": {"orca_filament_preset": "Different PETG"}}),
            (first["filament"], {"color_hex": "FFFFFE"}), (first["filament"], {"material": "PETG Matte"}),
            (first["filament"], {"id": 12}), (first["filament"], {"name": "PETG Support"}),
            (first["filament"], {"color_hex": "##FFFFFF"}), (first["filament"], {"color_hex": None}),
            (first, {"extra": ["bad"]}), (self.state, {"head_count": None}),
            (self.state, {"ext": {"spool_id": 101}}), (tray, {"id": "2"}),
            (sp._ui_snap, {"user_compat": {}}),
        ):
            with self.subTest(changes=changes), mock.patch.dict(obj, changes):
                self.assertEqual(self.slice("100"), [([], "unknown")])

    def test_recheck_cannot_trust_a_duplicate_numeric_id_before_the_next_head_report(self):
        self.add_spare()
        self.stock[0]["remaining_weight"] = 111
        self.assertEqual(self.slice("100"), [([101], "ok")])
        other = dict(spool(1, 99), id=101.0, location="Shelf")
        for at in (len(self.stock), 0):
            with self.subTest(at=at):
                self.stock.insert(at, other)
                try:
                    self.assertEqual(self.recheck(), [([], "unknown")])
                    with mock.patch.dict(other, archived=True):
                        self.assertEqual(self.recheck(), [([101], "ok")])
                finally:
                    self.stock.remove(other)
        self.assertEqual(self.recheck(), [([101], "ok")])

    def test_duplicate_location_id_or_live_head_is_not_a_tie_to_break(self):
        self.add_spare()
        for other in (dict(spool(1, 700), id=717), dict(spool(1, 700), location="Shelf"),
                      dict(spool(1, 700), id="101", location="Shelf")):
            with self.subTest(other=other):
                self.stock.append(other)
                self.assertEqual(self.slice("100"), [([], "unknown")])
                self.stock.pop()
        self.state["units"][0][1]["spool_id"] = 101
        self.assertEqual(self.slice("100"), [([], "unknown")])

    def publish(self, plugin, names):
        printers = [{"host": host, "name": name} for host, name in names]
        self.enterContext(mock.patch.object(sp._mesh._registry(), "entries", {plugin: entry(plugin, printers)}))
        sp.watch_peer_links()

    def test_new_name_conflict_blocks_a_cached_head_before_the_beat_and_a_spare_after_it(self):
        self.add_spare()
        self.stock[1].update(location="Shelf")
        self.stock[1]["filament"]["vendor"] = {"name": "Snapmaker"}
        self.report()
        self.assertEqual(self.slice("25,25"), [([101], "ok"), ([102], "ok")])
        conflict = entry("crealitycontrol", [{"host": HOST, "name": "SNAPMAKER   U1"}])
        with mock.patch.object(sp._mesh._registry(), "entries", {"crealitycontrol": conflict}):
            self.assertEqual(self.recheck(), [([], "unknown"), ([102], "ok")])
            sp.watch_peer_links()
            self.report()
            self.assertFalse(self.state["units"][0][0].get("linked"))
            self.assertEqual(self.recheck(), [([], "unknown"), ([102], "ok")])
        sp.watch_peer_links()
        self.report()
        self.assertEqual(self.recheck(), [([101], "ok"), ([102], "ok")])

    def test_a_disputed_explicit_name_cannot_release_the_head_to_a_spare(self):
        self.add_spare()
        self.stock[0]["location"] = "Bench One T1"
        peers = {pid: entry(pid, [{"host": HOST, "name": "Bench One"}]) for pid in ("u1control", "flashforgecontrol")}
        with mock.patch.object(sp._mesh._registry(), "entries", peers):
            sp.watch_peer_links()
            self.report()
            self.assertFalse(self.state["units"][0][0].get("linked"))
            self.assertEqual(self.slice("25"), [([], "unknown")])

    def test_cached_head_cannot_confirm_a_name_now_claimed_by_another_publisher(self):
        self.assertEqual(self.slice("25"), [([101], "ok")])
        self.publish("crealitycontrol", [("press.invalid:7125", "SNAPMAKER   U1")])
        self.assertEqual(self.recheck(), [([], "unknown")])
        self.report()
        self.assertFalse(self.state["units"][0][0].get("linked"))
        self.assertEqual(self.recheck(), [([], "unknown")])

    def test_two_exact_location_aliases_cannot_choose_by_last_use(self):
        self.publish("u1control", [("press.invalid:7125", "Bench One")])
        self.stock[0].update(location="Bench One T1", last_used="2026-02-01")
        self.stock.append(dict(spool(1, 700), id=717, last_used="2026-01-01"))
        with self.assertLogs("spooler", "WARNING"):
            self.report()  # the printer card breaks this tie, the plate must not
        self.assertEqual(self.state["units"][0][0]["spool_id"], 101)
        self.assertEqual(self.slice("100"), [([], "unknown")])

    def test_another_live_u1_claiming_the_id_invalidates_the_link(self):
        sp._live["printers"]["second"] = dict(self.state, link="second")
        sp._live["links"]["second"] = "live"
        self.assertEqual(self.slice("100"), [([], "unknown")])

    def test_partial_footer_keeps_head_numbers_and_page_contract(self):
        self.assertEqual(self.slice("100, ,100,0"), [([101], "short"), ([], "unknown"), ([103], "barely")])
        payload = self.page.post_message.call_args.args[0]
        self.assertEqual(set(payload), {"type", "time", "rows"})
        self.assertIn("? g", payload["rows"][1]["detail"])
        self.assertNotIn("stock.invalid", repr(sp._plate["slots"]))
        for internal in ("press.invalid", self.pid, "stock.invalid", "u1control", "orca_filament_preset", "_u1"):
            self.assertNotIn(internal, json.dumps(payload, allow_nan=False))

    def test_recheck_keeps_destination_but_never_reuses_ids_after_a_source_change(self):
        self.assertEqual(self.slice("100"), [([101], "short")])
        sp._ui_snap.update(host="http://other.invalid", selected="Other", preset="Other")
        self.assertEqual(self.recheck(), [([101], "short")])
        self.add_spare()
        for address in ("https://other.invalid", "", "https://stock.invalid"):
            self.settings["spoolman_url"] = address
            self.assertEqual(self.recheck(), [([], "unknown")])
        self.assertEqual(self.read.call_count, 2)  # never ask a different server about this plate

    def test_multiple_u1s_need_a_unique_location_for_this_host_and_port(self):
        self.add_spare()
        printer = sp._ui_snap["printers"][0]
        printer["hosts"].append("http://press.invalid:7126")
        self.assertEqual(self.slice("100"), [([], "unknown")])
        self.stock[0]["location"] = "  bench   one t1 "
        names = [("press.invalid:7125", "Bench One"), ("press.invalid:7126", "Bench Two")]
        self.publish("u1control", names)
        self.assertEqual(self.recheck(), [([101], "short")])
        for other in ([names[0], ("press.invalid:7126", "Bench One")], [names[0], names[0]],
                      [("press.invalid", "Bench One")], [names[1]]):
            with self.subTest(names=other):
                self.publish("u1control", other)
                self.assertEqual(self.recheck(), [([], "unknown")])

    def test_change_before_the_delayed_worker_must_not_read_the_new_source(self):
        def change():
            self.settings["spoolman_url"] = "https://different.invalid"

        self.assertEqual(self.slice("100", before_check=change), [([], "unknown")])
        self.read.assert_not_called()

    def test_origin_change_while_reading_does_not_publish_the_old_spool(self):
        def moved(*, prepare_fields):
            self.assertFalse(prepare_fields)
            self.settings["spoolman_url"] = "https://elsewhere.invalid"
            return {"ok": True, "spools": self.stock}

        self.add_spare()
        self.read.side_effect = moved
        self.assertEqual(self.slice("100"), [([], "unknown")])

    def test_removing_then_reentering_the_address_invalidates_the_slice(self):
        self.assertEqual(self.slice("100"), [([101], "short")])
        original = self.settings["spoolman_url"]
        for address in ("", original):
            self.settings["spoolman_url"] = address
            self.assertEqual(self.recheck(), [([], "unknown")])
        self.assertEqual(self.slice("100"), [([101], "short")])

    def test_origin_change_during_pricing_discards_the_rows(self):
        def changed():
            self.settings["spoolman_url"] = "https://other.invalid"
            return "EUR"

        with mock.patch.object(sp, "stats_currency", side_effect=changed):
            self.assertEqual(self.slice("100"), [([], "unknown")])

    def test_recheck_follows_the_current_head_after_a_change_during_pricing(self):
        def replaced():
            self.stock[0] = dict(spool(1, 500), id=202)
            self.report()
            return "EUR"

        with mock.patch.object(sp, "stats_currency", side_effect=replaced):
            self.assertEqual(self.slice("100,100"), [([], "unknown"), ([102], "ok")])
        self.assertEqual(self.recheck(), [([202], "ok"), ([102], "ok")])
        self.assertEqual(self.read.call_count, 2)

    def test_recheck_does_not_lose_the_button_when_the_new_source_is_unavailable(self):
        self.assertEqual(self.slice("100"), [([101], "short")])
        self.read.return_value = {"ok": False}
        self.assertEqual(self.recheck(), [([], "unknown")])
        self.settings["spool_source"] = "bambu"
        self.assertEqual(self.recheck(), [([], "unknown")])
        self.assertEqual(self.read.call_count, 2)

    def test_weight_must_be_finite_and_zero_is_short(self):
        self.stock[0]["remaining_weight"] = 0
        self.assertEqual(self.slice("100"), [([101], "short")])
        for bad in (False, float("nan"), float("inf"), -1, "42"):
            with self.subTest(weight=bad):
                self.stock[0]["remaining_weight"] = bad
                self.assertEqual(self.recheck(), [([], "unknown")])

    def test_non_u1_and_ams_keep_normal_matching(self):
        self.add_spare()
        for model in ("Sovol SV06", "Bambu Lab X1", "Anycubic Kobra", "U10"):
            with self.subTest(model=model):
                self.config["printer_model"] = model
                self.assertEqual(self.slice("100"), [([901], "ok")])
