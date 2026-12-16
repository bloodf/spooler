"""Only a U1 spool identified while printing can supply a missing history estimate."""
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, _ = load()
DEV, HOST, SERVER = "auto-u1", "http://u1.invalid:7125", "https://stock.invalid"
FILE = "Parts/Torre PETG.gcode"
ITEM = {"n": 3, "grams": 27.5, "preset": "PETG Rubi", "colour": "DB172D", "material": "PETG"}
COLOURS = ["F7F7F7", "00B543", "DB172D", "2545DC"]


def spool(sid=19, colour="DB172D", material="PETG"):
    return {"id": sid, "price": 40, "initial_weight": 1000, "remaining_weight": 750,
            "location": "Desk U1 T3", "filament": {"name": "PETG Rubi", "material": material,
                                                    "color_hex": colour}}


class LateCatalogue(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.settings = {"spool_source": "spoolman", "spoolman_url": SERVER, "book_usage": "auto"}
        self.link = {"ip": HOST, "kind": "moonraker", "name": "Desk U1"}
        self.state = {"name": "Desk U1", "link": DEV, "units": {}, "ext": {}, "book_ok": False}
        self.catalogue = [spool()]
        self.item = dict(ITEM)
        for key, value in (("USAGE_FILE", root / "usage.json"), ("HISTORY_FILE", root / "history.json"),
                           ("_local", {DEV: {"link": self.link}}),
                           ("_live", {"printers": {DEV: self.state}}),
                           ("_spool_cache", {"url": "", "time": 0., "spools": []}),
                           ("get_settings", lambda: self.settings), ("_orca_data_dir", lambda: root),
                           ("_try_fetch", lambda *a: [self.item]), ("plate_spools", lambda url: self.catalogue),
                           ("spawn", lambda fn, *args: fn(*args))):
            self.enterContext(mock.patch.object(sp, key, value))
        self.denied = mock.Mock(side_effect=AssertionError("unexpected stock operation"))
        for key in ("spoolman_call", "spoolman_use", "spoolman_unuse", "usage_book", "usage_undo",
                    "slot_bind", "lan_urlopen"):
            self.enterContext(mock.patch.object(sp, key, self.denied))
        sp.current_origin()
        self.poll("standby")

    def warm(self, *rows):
        self.catalogue = list(rows) or [spool()]
        sp._spool_cache.update(url=SERVER, time=time.monotonic(), spools=self.catalogue)

    def poll(self, state="printing", sid=19, pct=1, file=FILE, colour="DB172D",
             material="PETG", present=True, head=2, duplicate=False, tag="", layer=None):
        cfg = {"filament_exist": [1, 1, int(present), 1],
               "filament_type": ["PETG", "PETG", material, "PETG"],
               "filament_color_rgba": [c + "FF" for c in (*COLOURS[:2], colour, COLOURS[3])]}
        if sid is not None:
            cfg["filament_spool_id"] = [41, 73, sid, sid if duplicate else 58]
        status = {"print_task_config": cfg, "toolhead": {"extruder": f"extruder{head}"},
                  "virtual_sdcard": {"progress": pct / 100},
                  "print_stats": {"state": state, "filename": file if state != "standby" else ""}}
        if layer is not None:
            status["print_stats"]["info"] = {"current_layer": layer}
        if tag:
            status["filament_detect"] = {"info": [{}, {}, {"CARD_UID": tag}, {}]}
        if not state:
            status.pop("print_stats")
        doc, heads = sp.moon_report(status, None, sp.current_spools(), host=HOST)
        doc["u1"] = heads
        doc["print"].update(sp.moon_progress(status))
        sp.live_apply(DEV, "Desk U1", doc, link=DEV, full=True)
        sp.moon_mark(DEV, doc, heads)

    def finish(self, expected=None, **kwargs):
        self.poll("complete", pct=100, **kwargs)
        self.poll("complete", pct=100, **kwargs)
        usage = sp.usage_load()
        self.assertEqual(usage["active"], {})
        self.assertEqual(usage["prints"], [])
        self.denied.assert_not_called()
        rows = [[(r["spool"], r["grams"], r["cost"]) for r in e["rows"]] for e in sp.hist_load()]
        self.assertEqual(rows, [] if expected is None else [[(expected, 27.5, 1.1)]])

    def load_during_print(self, *rows, **update):
        self.warm(*rows)
        self.poll(pct=16, **update)

    def late(self, *rows, **update):
        self.poll()
        self.load_during_print(*rows, **update)

    def reopen(self):
        self.state.clear()
        self.state.update(name="Desk U1", link=DEV, units={}, ext={}, book_ok=False)

    def round_trip(self):
        for url in ("https://other.invalid", SERVER):
            self.settings["spoolman_url"] = url
            sp.current_origin()

    def test_id_from_first_report_survives_cold_start(self):
        self.poll()
        start = sp.usage_load()["active"][DEV]
        self.assertIsNone(start["trays"][2]["spool_id"])
        self.warm()
        self.poll(pct=2)  # same progress bucket, no periodic save
        self.finish(19)
        self.assertEqual(sp.usage_load()["done"], [start["id"]])

    def test_late_confirmation_keeps_normal_per_layer_tray_tracking(self):
        self.poll()
        self.load_during_print(layer=2)
        self.assertEqual(self.state["run"].get("used"), [2])
        self.assertEqual(sp.usage_load()["active"][DEV].get("used"), [2])
        self.finish(19)

    def test_cold_head_does_not_hide_another_active_tray(self):
        self.poll(head=1)
        self.poll(pct=4, head=1, layer=1)
        self.warm()
        self.poll(pct=10, layer=2)
        self.assertEqual(self.state["run"].get("used"), [1, 2])
        # A single reported weight cannot be divided between the two active heads.
        self.finish()

    def test_mixed_heads_wait_for_the_receipt_after_reopening(self):
        self.warm()
        self.poll(layer=0)
        self.poll(head=1, layer=1, pct=5)
        self.poll(head=2, layer=1, pct=7)
        self.assertEqual(sp.usage_load()["active"][DEV]["used"], [1, 2])
        self.reopen()
        self.finish()

    def test_setup_head_cannot_claim_a_print_on_another_head(self):
        self.poll(layer=0)
        self.load_during_print(layer=0)
        for layer in range(1, 6):
            self.poll(pct=16 + 10 * layer, head=1, layer=layer)
        self.assertEqual(self.state["run"].get("used"), [1])
        self.assertEqual(sp.usage_load()["active"][DEV].get("used"), [1])
        self.finish(head=1)

    def test_first_printing_layer_counts_even_if_the_next_report_lacks_a_layer(self):
        self.poll(layer=1)
        self.assertEqual(sp.usage_load()["active"][DEV].get("used"), [2])
        self.assertTrue(sp.usage_load()["active"][DEV]["file"])
        self.load_during_print(head=1)
        self.assertIsNone(sp._live_prog(self.state)["layer"])
        self.assertEqual(self.state["run"]["used"], [2])

    def test_full_report_cannot_borrow_layer_or_head(self):
        self.poll(layer=0)
        self.poll(layer=1, pct=4)
        self.poll(pct=8, head=1)
        self.assertIsNone(sp._live_prog(self.state)["layer"])
        self.poll(pct=12, head=99, layer=2)
        self.assertIsNone(sp._live_prog(self.state)["tray"])
        self.assertEqual(self.state["run"].get("used"), [2])

    def test_invalid_layer_does_not_confirm_use(self):
        self.poll(layer=0)
        for layer in (False, True, -1, "2", 1.5, float("nan"), float("inf"), {}, []):
            with self.subTest(layer=layer):
                self.poll(layer=layer, head=1, pct=4)
                self.assertIsNone(sp._live_prog(self.state)["layer"])
                self.assertFalse(self.state["run"].get("used"))

    def test_positive_layer_on_a_new_file_belongs_to_the_new_run(self):
        self.poll(layer=0)
        former = self.state["run"]
        self.poll(file="Other/test.gcode", layer=1, head=1)
        self.assertFalse(former.get("used"))
        self.assertEqual(self.state["run"].get("used"), [1])

    def test_same_file_restart_keeps_the_previous_heads_separate(self):
        self.poll(layer=0)
        self.poll(head=1, pct=70, layer=3)
        former = self.state["run"]
        self.poll(head=2, pct=1, layer=1)
        self.assertEqual(former["used"], [1])
        self.assertEqual(self.state["run"]["used"], [2])
        self.assertEqual(sp.usage_load()["active"][DEV]["used"], [2])

    def test_missing_print_state_does_not_carry_a_layer_to_a_new_head(self):
        self.poll(layer=1)
        self.poll(state=None, head=1)
        self.assertEqual(self.state["run"]["used"], [2])
        self.assertIsNone(sp._live_prog(self.state)["layer"])

    def test_location_repeated_without_printer_id_is_insufficient(self):
        self.poll(sid=None)
        self.warm()
        for pct in (16, 28, 40, 55, 74, 93):
            self.poll(sid=None, pct=pct)
            self.assertEqual(self.state["units"][0][2]["spool_id"], 19)
        self.finish(sid=None)

    def test_id_first_reported_after_start_is_insufficient(self):
        self.poll(sid=None)
        self.load_during_print()
        self.poll(pct=28)
        self.finish()

    def test_catalogue_at_finish_is_too_late(self):
        self.poll()
        self.poll(pct=16)
        self.warm()
        self.finish()

    def test_known_spool_is_never_replaced(self):
        self.warm(spool(23))
        self.poll(sid=23)
        self.warm(spool(), spool(23))
        self.poll(pct=16)
        self.finish(23)

    def test_origin_round_trip_cannot_reuse_ids(self):
        self.poll()
        self.round_trip()
        self.load_during_print()
        self.finish()

    def test_host_changed_under_same_device_id(self):
        self.poll()
        self.link["ip"] = "http://other.invalid"
        self.load_during_print()
        self.finish()

    def test_raw_material_change_masked_by_catalogue(self):
        self.late(material="PLA")
        self.assertEqual(self.state["units"][0][2]["tray_type"], "PETG")
        self.poll(pct=28)
        self.finish()

    def test_catalogue_colour_hidden_by_printer_colour(self):
        self.late(spool(colour="DB172E"))
        self.finish()

    def test_temporarily_empty_head_breaks_continuity(self):
        self.poll()
        self.poll(pct=12, present=False)
        self.warm()
        self.poll(pct=28)
        self.finish()

    def test_duplicate_catalogue_id(self):
        self.late(spool(), spool())
        self.finish()

    def test_id_not_unique_across_heads(self):
        self.poll(duplicate=True)
        self.warm()
        self.poll(pct=16, duplicate=True)
        self.finish()

    def test_file_slot_colour_must_agree_even_inside_tolerance(self):
        self.item["colour"] = "DB172E"
        self.late()
        self.finish()

    def test_same_file_progress_reset_does_not_patch_previous_attempt(self):
        self.poll()
        self.poll(pct=65)
        self.warm()
        self.poll(pct=1)
        self.finish(19)
        self.assertEqual(len(sp.usage_load()["done"]), 2)

    def test_missing_print_state_cannot_borrow_running(self):
        self.poll()
        self.warm()
        self.poll(state=None)
        self.finish()

    def test_missing_active_head_cannot_borrow_previous_head(self):
        self.late(head=99)
        self.finish()

    def test_head_change_and_return_between_cold_polls(self):
        self.poll()
        self.poll(pct=8, sid=38)
        self.load_during_print()
        self.finish()

    def test_conflicting_reading_after_confirmation(self):
        self.late()
        self.poll(pct=30, colour="DB172E")
        self.poll(pct=45)
        self.finish()

    def test_new_file_cannot_supply_old_id(self):
        self.late(file="Other/Torre PETG.gcode")
        self.finish(19, file="Other/Torre PETG.gcode")
        [entry] = sp.hist_load()
        self.assertEqual(entry["job"]["file"], "Other/Torre PETG.gcode")

    def test_first_complete_for_another_file_cannot_confirm(self):
        self.late()
        self.finish(file="Other/Torre PETG.gcode")

    def test_printer_changed_after_confirmation(self):
        self.late()
        self.link["ip"] = "http://other.invalid"
        self.finish()

    def test_terminal_frame_cannot_replace_verified_id(self):
        self.late(spool(), spool(23))
        self.finish(19, sid=23)

    def test_cache_stale_or_invalidated_is_not_evidence(self):
        self.poll()
        self.warm()
        sp._spool_cache["time"] = float("-inf")
        self.poll(pct=16)
        self.finish()

    def test_no_transfer_to_a_booking(self):
        self.late()
        saved = sp.usage_load()["active"][DEV]
        self.assertIsNone(sp.run_tray(dict(saved, record=False, result="finished"), ITEM, 1).get("spool_id"))
        self.finish(19)

    def test_generation_changed_while_finish_worker_was_pending(self):
        self.late()
        with mock.patch.object(sp, "spawn") as spawn:
            self.poll("complete", pct=100)
        self.round_trip()
        self.warm()
        worker, *args = spawn.call_args.args
        worker(*args)
        self.finish()

    def test_disconnected_track_cannot_fill_from_first_poll_back(self):
        self.poll()
        self.state["fresh"] = True
        self.load_during_print()
        self.finish()

    def test_only_active_head_can_be_confirmed(self):
        self.poll(head=1)
        self.warm()
        self.poll(pct=16, head=1)
        self.finish()

    def test_ambiguous_file_match_is_not_resolved_by_position(self):
        self.poll(colour="F7F7F7")
        self.item["colour"] = "F7F7F7"
        self.warm(spool(colour="F7F7F7"))
        self.poll(pct=16, colour="F7F7F7")
        self.finish()

    def test_resume_with_already_verified_reading(self):
        self.poll()
        self.warm()
        self.poll(pct=2)
        self.reopen()
        self.finish(19)

    def test_resume_without_verified_reading(self):
        self.poll()
        self.reopen()
        self.load_during_print()
        self.poll(pct=28)
        self.finish()

    def test_no_catalogue_until_real_print_report(self):
        self.poll()
        self.poll(pct=16)
        self.poll(pct=28)
        self.warm()
        self.poll(pct=40)
        self.finish(19)

    def test_no_file_metadata_at_last_printing_report(self):
        with mock.patch.object(sp, "spawn"):
            self.late()
        self.finish()

    def test_already_loaded_empty_server_is_not_a_cold_start(self):
        sp._spool_cache.update(url=SERVER, time=time.monotonic(), spools=[])
        self.late()
        self.finish()

    def test_late_mapping_from_another_cache(self):
        self.poll()
        self.warm()
        sp._spool_cache["url"] = "https://elsewhere.invalid"
        self.poll(pct=16)
        self.finish()

    def test_catalogue_material_changed_before_finish(self):
        self.late()
        self.warm(spool(material="ABS"))
        self.finish()

    def test_verified_spool_is_not_lost_when_cache_ages(self):
        self.late()
        sp._spool_cache["time"] -= sp.CACHE_SECS + 1
        self.poll(pct=28)
        self.warm()
        self.finish(19)

    def test_file_material_disagrees(self):
        self.item["material"] = "PLA"
        self.late()
        self.finish()

    def test_file_slot_disagrees_even_if_colour_is_unique(self):
        self.item["n"] = 1
        self.late()
        self.assertNotIn("u1_heads", sp.usage_load()["active"][DEV])
        self.finish()

    def test_live_material_must_agree_at_start(self):
        self.poll(material="ABS")
        self.load_during_print()
        self.finish()

    def test_unchanged_displayed_location_cannot_mask_changed_printer_id(self):
        self.late(sid=99)
        self.assertEqual(self.state["units"][0][2]["spool_id"], 19)
        self.poll(pct=28)
        self.finish()

    def test_persisted_proof_cannot_move_to_another_run(self):
        self.late()
        saved = sp.usage_load()["active"][DEV]
        other = dict(saved, record=True, result="finished", printer_id=DEV, id="next-run")
        self.assertIsNone(sp.run_tray(other, ITEM, 1).get("spool_id"))
        self.finish(19)

    def test_different_head_id_after_active_resume(self):
        self.late()
        self.reopen()
        self.warm(spool(), spool(23))
        self.poll(pct=28, sid=23)
        self.finish(sid=23)

    def test_different_origin_during_print(self):
        self.poll()
        self.settings["spoolman_url"] = "https://other.invalid"
        sp.current_origin()
        self.warm()
        sp._spool_cache["url"] = self.settings["spoolman_url"]
        self.poll(pct=16)
        self.finish()

    def test_tag_match_already_works_without_a_reported_id(self):
        self.poll(sid=None, tag="A1B2C3D4")
        self.warm(dict(spool(), tags=["A1B2C3D4"]))
        self.poll(pct=16, sid=None, tag="A1B2C3D4")
        self.finish(19, sid=None)

    def test_duplicate_tag_is_still_ambiguous(self):
        self.poll(sid=None, tag="A1B2C3D4")
        self.warm(*(dict(spool(sid), tags=["A1B2C3D4"]) for sid in (19, 23)))
        self.poll(pct=16, sid=None, tag="A1B2C3D4")
        self.finish(sid=None)

    def test_cancelled_job_cannot_use_late_evidence(self):
        self.late()
        self.poll("cancelled", pct=60)
        self.finish()

    def test_overlapping_printer_link_with_same_host_is_not_the_same_run(self):
        self.late()
        saved = sp.usage_load()["active"][DEV]
        other = dict(saved, record=True, result="finished", printer_id="auto-other")
        with mock.patch.dict(sp._local, {"auto-other": {"link": self.link}}):
            self.assertIsNone(sp.run_tray(other, ITEM, 1).get("spool_id"))
        self.finish(19)

    def test_same_reported_head_after_active_resume(self):
        self.late()
        self.reopen()
        self.poll(pct=28)
        self.finish(19)
