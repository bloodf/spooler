"""#133: a Bambu printer without an AMS (A2L) reports its external spool in print.vir_slot, not vt_tray."""
import copy
import json
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()

PUSHALL = json.loads((Path(__file__).parent / "fixtures" / "bambu_a2l_pushall.json").read_text(encoding="utf-8"))
PID = "a2l"


class VirSlotTest(unittest.TestCase):
    def setUp(self):
        sp._live["printers"].pop(PID, None)
        self.addCleanup(sp._live["printers"].pop, PID, None)

    def snapshot(self, doc):
        with mock.patch.object(sp, "usage_track", return_value=[]):
            sp.live_apply(PID, "A2L", doc, link=PID)
        return next(p for p in sp.live_snapshot()["printers"] if p["id"] == PID)

    def test_vir_slot_without_ams_is_the_external_spool(self):
        printer = self.snapshot(copy.deepcopy(PUSHALL))
        self.assertEqual(printer["units"], [])
        self.assertIsNotNone(printer["ext"])  # one slot, not "Waiting for the printer to report its slots"
        self.assertEqual((printer["ext"]["type"], printer["ext"]["colour"], printer["ext"]["empty"]), ("PLA", "F2754E", False))
        # The slot a print is booked from (_loaded) is the external one, key 254.
        with sp._live_lock:
            self.assertEqual([t["key"] for t in sp._loaded(sp._live["printers"][PID])], [254])

    def test_legacy_vt_tray_only(self):
        doc = copy.deepcopy(PUSHALL)
        doc["print"]["vt_tray"] = doc["print"].pop("vir_slot")[0]
        printer = self.snapshot(doc)
        self.assertEqual((printer["ext"]["type"], printer["ext"]["colour"]), ("PLA", "F2754E"))

    def test_both_show_one_external_slot(self):
        doc = copy.deepcopy(PUSHALL)
        doc["print"]["vt_tray"] = dict(doc["print"]["vir_slot"][0], tray_type="PETG")
        printer = self.snapshot(doc)
        self.assertEqual(printer["units"], [])
        self.assertEqual(printer["ext"]["type"], "PETG")  # vt_tray, when sent, is the one read
        with sp._live_lock:
            self.assertEqual(len(sp._loaded(sp._live["printers"][PID])), 1)

    def test_dual_nozzle_and_odd_entries(self):
        self.assertEqual(sp.vir_ext([{"id": "255", "tray_type": "PLA"}]), {"id": "255", "tray_type": "PLA"})
        self.assertEqual(sp.vir_ext([{"id": "255"}, {"id": "254", "tray_type": "ABS"}])["tray_type"], "ABS")
        for odd in (None, {}, [], ["x", {"id": None}, {"id": "0"}]):
            self.assertIsNone(sp.vir_ext(odd), odd)

    def test_later_delta_without_vir_slot_keeps_the_slot(self):
        self.snapshot(copy.deepcopy(PUSHALL))
        printer = self.snapshot({"print": {"gcode_state": "IDLE", "mc_percent": 0}})
        self.assertEqual(printer["ext"]["type"], "PLA")


if __name__ == "__main__":
    unittest.main()
