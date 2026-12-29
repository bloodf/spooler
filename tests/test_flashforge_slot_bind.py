"""Assign spool on a Flashforge card (Live Link): the link "<card name> A<n>" is written only for a slot the card offers,
A1 to A16 within what the printer reported on its last poll. A slot past the printer's count, in a unit it didn't report,
or (to link) one it reports empty is refused before Spoolman is read or written. The printer's /detail answer goes
through the real poll loop (_ff_run) and live_apply, writes through the page's entry point (spool_action). Nothing
reaches a printer or Spoolman: the answer, the Spoolman API and the session are fakes."""

import json
import threading
import unittest
from unittest import mock

from fake_locations import location_api
from plugin_loader import load

sp, orca = load()

PID = "ff1"
CARD = "AD5X Shop"
CFG = [{"id": PID, "name": CARD, "type": "flashforge", "ip": "10.0.0.5", "serial": "SNFFTEST1234", "units": []},
       {"id": "b1", "name": "My A1", "type": "bambu", "ip": "10.0.0.9", "units": []}]
LINK = {"kind": "flashforge", "ip": "10.0.0.5", "serial": "SNFFTEST1234", "code": "c0de5ecret", "name": CARD}
REFUSED = "That slot isn't on the printer's card now. Refresh and check the slot before trying again."


def station(count, loaded):
    """An AD5X-style answer: one nozzle and a material station with count slots, the 1-based ones in loaded holding PLA."""
    return {"status": "ready", "nozzleCnt": 1, "matlStationInfo": {"slotCnt": count, "currentSlot": 0, "slotInfos": [
        {"slotId": i, "hasFilament": True, "materialName": "PLA", "materialColor": "#FF0000"} for i in loaded]}}


def toolheads(count):
    """A Creator 5 Pro-style answer: one nozzle per slot."""
    return dict(station(count, range(1, count + 1)), nozzleCnt=count)


def spool(sid, location=""):
    return {"id": sid, "archived": False, "remaining_weight": 500, "initial_weight": 1000, "location": location,
            "extra": {}, "last_used": "", "filament": {"id": sid, "name": f"F{sid}", "material": "PLA", "color_hex": "FF0000"}}


class Base(unittest.TestCase):
    def setUp(self):
        self.spools = [spool(1), spool(2, f"{CARD} A1"), spool(3, f"{CARD} A3"), spool(4, "Shelf"), spool(5, "My A1 A3")]
        self.writes, self.asked = [], []
        api = location_api(self.spools, self.writes)

        def call(method, path, body=None):
            self.asked.append((method, path))
            return api(method, path, body)
        self.placed = mock.MagicMock()
        self.changed = mock.MagicMock()
        for patch in (mock.patch.dict(sp._spool_cache, {"spools": self.spools}),
                      mock.patch.object(sp, "printers_cfg", side_effect=lambda: [dict(p) for p in CFG]),
                      mock.patch.object(sp, "source", return_value="spoolman"),
                      mock.patch.object(sp, "spoolman_call", side_effect=call),
                      mock.patch.object(sp, "place_spools", self.placed),
                      mock.patch.object(sp, "links_changed", self.changed),
                      mock.patch.dict(sp._live["printers"], clear=True), mock.patch.dict(sp._live["links"], clear=True)):
            patch.start()
            self.addCleanup(patch.stop)

    def poll(self, detail):
        """One pass of the real poll loop with the real live_apply."""
        stop = threading.Event()
        asked = []

        def answer(link):
            asked.append(1)
            if len(asked) > 1:
                stop.set()   # the second pass breaks before applying: the first stays
            return json.loads(json.dumps(detail))
        with mock.patch.object(sp, "_live_active", return_value=True), mock.patch.object(sp, "ff_detail", answer), \
             mock.patch.object(sp, "FF_POLL", 0), mock.patch.object(sp, "FF_IDLE", 0), mock.patch.object(sp, "_report"), \
             mock.patch.object(sp, "_link_done"), mock.patch.object(sp, "drop_stopped", lambda pid, s: None):
            sp._ff_run(PID, dict(LINK), stop)

    def act(self, action, sid, slot, printer=PID):
        return sp.spool_action({"action": action, "id": sid, "printer": printer, "slot": slot})

    def offered(self):
        """The 0-based slots the card offers Assign spool on, as the page decides (a loaded slot)."""
        card = next(p for p in sp.live_snapshot()["printers"] if p["id"] == PID)
        return [int(u["id"]) * 4 + i if not card["heads"] else i
                for u in card["units"] for i, t in enumerate(u["trays"]) if not t.get("empty")]

    def reset(self):
        self.writes.clear()
        self.asked.clear()
        self.placed.reset_mock()
        self.changed.reset_mock()

    def assert_untouched(self, result):
        self.assertFalse(result["ok"], result)
        self.assertEqual((self.asked, self.writes), ([], []))
        self.placed.assert_not_called()
        self.changed.assert_not_called()


class IfsTest(Base):
    def setUp(self):
        super().setUp()
        self.poll(station(4, (1, 3, 4)))   # slot 2 empty: a gap

    def test_the_card_offers_the_loaded_slots(self):
        self.assertEqual(self.offered(), [0, 2, 3])

    def test_a_loaded_slot_links_and_frees_the_spool_that_held_it(self):
        result = self.act("bind", 1, 0)
        self.assertTrue(result["ok"], result)
        self.assertEqual(self.writes, [("PATCH", "spool/1", {"location": f"{CARD} A1"}), ("PATCH", "spool/2", {"location": None})])

    def test_last_slot(self):
        self.assertTrue(self.act("bind", 4, 3)["ok"])
        self.assertEqual(self.writes, [("PATCH", "spool/4", {"location": f"{CARD} A4"})])

    def test_change_spool_moves_the_link(self):
        self.assertTrue(self.act("bind", 3, 0)["ok"])   # the spool in A3 goes to A1, the spool in A1 is freed
        self.assertEqual(self.writes, [("PATCH", "spool/3", {"location": f"{CARD} A1"}), ("PATCH", "spool/2", {"location": None})])

    def test_unassign(self):
        result = self.act("unbind", 2, 0)
        self.assertTrue(result["ok"], result)
        self.assertEqual(self.writes, [("PATCH", "spool/2", {"location": None})])

    def test_an_empty_slot_is_not_linked(self):
        result = self.act("bind", 1, 1)
        self.assertEqual(result["text"], REFUSED)
        self.assert_untouched(result)

    def test_a_link_left_on_an_empty_slot_can_still_be_removed(self):
        self.poll(station(4, (1, 4)))   # the spool in A3 was unloaded
        self.assertTrue(self.act("unbind", 3, 2)["ok"])
        self.assertEqual(self.writes, [("PATCH", "spool/3", {"location": None})])

    def test_slots_the_printer_does_not_have(self):
        for slot in (4, 15):   # A5 and A16 on a 4-slot station: no such unit
            for action in ("bind", "unbind"):
                with self.subTest(slot=slot, action=action):
                    self.reset()
                    result = self.act(action, 2, slot)
                    self.assertEqual(result["text"], REFUSED)
                    self.assert_untouched(result)

    def test_past_a16_or_not_a_slot(self):
        for slot in (16, 254, 255, -1, True, "1", 1.0, None):
            with self.subTest(slot=slot):
                self.reset()
                self.assert_untouched(self.act("bind", 1, slot))


class FourStationsTest(Base):
    def test_a16_is_the_last(self):
        self.poll(station(16, range(1, 17)))
        self.assertEqual(self.offered(), list(range(16)))
        self.assertTrue(self.act("bind", 1, 15)["ok"])
        self.assertEqual(self.writes[0], ("PATCH", "spool/1", {"location": f"{CARD} A16"}))
        self.reset()
        self.assert_untouched(self.act("bind", 4, 16))   # A17 never

    def test_a_partial_station_ends_at_its_count(self):
        self.poll(station(6, range(1, 7)))   # the second unit has 2 slots: A7 and A8 are not there
        self.assertEqual(self.offered(), [0, 1, 2, 3, 4, 5])
        self.assertTrue(self.act("bind", 1, 5)["ok"])
        self.assertEqual(self.writes[0], ("PATCH", "spool/1", {"location": f"{CARD} A6"}))
        self.reset()
        for slot in (6, 7, 8):
            self.reset()
            self.assert_untouched(self.act("bind", 4, slot))


class ToolheadsTest(Base):
    def test_creator_5_pro_takes_t1_to_t4_as_a1_to_a4(self):
        self.poll(toolheads(4))
        self.assertEqual(self.offered(), [0, 1, 2, 3])
        self.assertTrue(self.act("bind", 4, 3)["ok"])
        self.assertEqual(self.writes, [("PATCH", "spool/4", {"location": f"{CARD} A4"})])
        self.reset()
        self.assert_untouched(self.act("bind", 1, 4))

    def test_single_nozzle_has_one_slot(self):
        self.poll({"status": "ready", "rightFilamentType": "PLA"})
        self.assertTrue(self.act("bind", 1, 0)["ok"])
        self.reset()
        self.assert_untouched(self.act("bind", 4, 1))

    def card(self):
        return next(p for p in sp.live_snapshot()["printers"] if p["id"] == PID)

    def test_single_nozzle_without_a_filament_type_still_takes_a_spool(self):
        self.poll({"status": "ready"})   # an Adventurer 5M with no filament type set on its screen
        card = self.card()
        self.assertEqual((card["single"], card["heads"], len(card["units"][0]["trays"])), (True, True, 1))
        # Spool 2 is already at "AD5X Shop A1": shown with its own colour and name although the nozzle reads empty.
        tray = card["units"][0]["trays"][0]
        self.assertEqual((tray["spool"], tray["linked"], tray["empty"], tray["colour"], tray["name"]),
                         (2, "spooler", False, "FF0000", "F2"))
        self.assertTrue(self.act("bind", 1, 0)["ok"])   # Change spool: the one there is unlinked
        self.assertEqual(self.writes, [("PATCH", "spool/1", {"location": f"{CARD} A1"}), ("PATCH", "spool/2", {"location": None})])
        self.spools[0]["location"], self.spools[1]["location"] = f"{CARD} A1", None   # the cache as place_spools leaves it
        self.assertEqual(self.card()["units"][0]["trays"][0]["spool"], 1)
        self.reset()
        self.assertTrue(self.act("unbind", 1, 0)["ok"])
        self.assertEqual(self.writes, [("PATCH", "spool/1", {"location": None})])
        self.spools[0]["location"] = None
        tray = self.card()["units"][0]["trays"][0]
        self.assertEqual((tray["spool"], tray["empty"]), (None, True))
        self.reset()
        self.assert_untouched(self.act("bind", 4, 1))   # still one slot

    def test_a_station_slot_reported_empty_stays_closed(self):
        self.poll(station(4, (1, 3, 4)))
        card = self.card()
        self.assertFalse(card["single"])
        self.assertEqual((card["units"][0]["trays"][1]["empty"], card["units"][0]["trays"][1]["spool"]), (True, None))
        self.assertEqual(self.act("bind", 1, 1)["text"], REFUSED)


class NotLiveTest(Base):
    def test_without_live_link_the_refusal_names_flashforge(self):
        result = self.act("bind", 1, 0)
        self.assertIn("Bambu or Flashforge printer on Live Link", result["text"])
        self.assert_untouched(result)


class OtherPrintersTest(Base):
    def test_a_bambu_printer_keeps_its_trays(self):
        self.poll(station(4, (1, 2, 3, 4)))
        with sp._live_lock:
            sp._live["printers"]["b1"] = {"name": "My A1", "time": 0.0, "link": "b1", "bind": "A", "units": {}, "ext": {}}
        try:
            result = self.act("bind", 1, 20, printer="b1")   # AMS 6 slot 1: no slot count to keep to
            self.assertTrue(result["ok"], result)
            self.assertEqual(self.writes, [("PATCH", "spool/1", {"location": "My A1 A21"})])
            self.assertTrue(self.act("unbind", 5, 2, printer="b1")["ok"])
        finally:
            with sp._live_lock:
                sp._live["printers"].pop("b1", None)


if __name__ == "__main__":
    unittest.main()
