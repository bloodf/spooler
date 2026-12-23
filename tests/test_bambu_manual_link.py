"""Assign spool on a Bambu printer's live slots (asked for by Venari on Orca Cloud): a spool without an RFID tag
is linked to an AMS slot or the external spool through its Spoolman location "<printer> A<n>", n being the
printer's tray number + 1. The slot shows it, and a print from that slot is booked to it. A spool matched by its
RFID tag always wins. Nothing reaches a printer or Spoolman: spoolman_call, the link and the session are fakes."""

import threading
import unittest
from unittest import mock

from fake_locations import location_api
from plugin_loader import load

sp, orca = load()

CFG = [{"id": "b1", "name": "My A1", "type": "bambu", "ip": "10.0.0.9", "units": []}]
TAG = "AABBCCDD11223344"


def spool(sid, location="", tag=""):
    return {"id": sid, "archived": False, "remaining_weight": 500, "initial_weight": 1000, "location": location,
            "extra": {"tag": f'"{tag}"'} if tag else {}, "last_used": "",
            "filament": {"id": sid, "name": f"F{sid}", "material": "PLA", "color_hex": "FF0000", "weight": 1000}}


class Base(unittest.TestCase):
    def setUp(self):
        self.spools = [spool(1), spool(2, "My A1 A3"), spool(3, "Shelf"), spool(7, "My A1 A1", tag=TAG), spool(8, "My A1 A255")]
        for patch in (mock.patch.dict(sp._spool_cache, {"spools": self.spools}),
                      mock.patch.object(sp, "printers_cfg", return_value=[dict(p) for p in CFG]),
                      mock.patch.object(sp, "source", return_value="spoolman")):
            patch.start()
            self.addCleanup(patch.stop)
        self.calls = []
        call = mock.patch.object(sp, "spoolman_call", side_effect=location_api(self.spools, self.calls))
        call.start()
        self.addCleanup(call.stop)
        with sp._live_lock:
            sp._live["printers"]["b1"] = {
                "name": "My A1", "time": 0.0, "link": "b1", "bind": "A",
                "units": {0: {0: {"id": "0", "tray_type": "PLA", "tray_color": "FF0000FF", "tag_uid": TAG},
                              1: {"id": "1", "tray_type": "PLA", "tray_color": "FF0000FF", "tag_uid": "0000000000000000"},
                              2: {"id": "2", "tray_type": "PLA", "tray_color": "FF0000FF"}}},
                "ext": {"id": "254", "tray_type": "PETG", "tray_color": "00FF00FF"}}

    def tearDown(self):
        with sp._live_lock:
            sp._live["printers"].pop("b1", None)


class BindTest(Base):
    def test_ams_slot_takes_the_printers_location_and_frees_the_old_spool(self):
        result = sp.slot_bind(1, "b1", 2, True)
        self.assertTrue(result["ok"], result)
        self.assertEqual(self.calls, [("PATCH", "spool/1", {"location": "My A1 A3"}),
                                      ("PATCH", "spool/2", {"location": None})])

    def test_external_spool_is_tray_254(self):
        self.assertTrue(sp.slot_bind(1, "b1", 254, True)["ok"])
        self.assertEqual(self.calls[0], ("PATCH", "spool/1", {"location": "My A1 A255"}))

    def test_unbind(self):
        self.assertTrue(sp.slot_bind(2, "b1", 2, False)["ok"])
        self.assertEqual(self.calls, [("PATCH", "spool/2", {"location": None})])

    def test_refused_without_live_link_or_for_a_bad_tray(self):
        for slot in (-1, 255, True, "2"):
            self.assertFalse(sp.slot_bind(1, "b1", slot, True)["ok"], slot)
        with sp._live_lock:
            sp._live["printers"]["b1"]["bind"] = ""
        self.assertFalse(sp.slot_bind(1, "b1", 2, True)["ok"])
        self.assertEqual(self.calls, [])


class ShowTest(Base):
    def printer(self):
        return next(p for p in sp.live_snapshot()["printers"] if p["id"] == "b1")

    def test_slots_show_the_rfid_spool_first_then_the_linked_one(self):
        printer = self.printer()
        trays = printer["units"][0]["trays"]
        self.assertEqual(printer["bind"], "A")
        self.assertEqual((trays[0]["spool"], trays[0]["linked"]), (7, "rfid"))   # tag wins
        self.assertEqual((trays[1]["spool"], trays[1]["linked"]), (None, ""))    # nothing linked to A2
        self.assertEqual((trays[2]["spool"], trays[2]["linked"]), (2, "spooler"))
        self.assertEqual((printer["ext"]["spool"], printer["ext"]["linked"]), (8, "spooler"))

    def test_other_printers_are_untouched(self):
        with sp._live_lock:
            sp._live["printers"]["b1"]["bind"] = ""
        trays = self.printer()["units"][0]["trays"]
        self.assertEqual([(t["spool"], t["linked"]) for t in trays], [(None, "")] * 3 + [(None, "")])

    def test_bambu_cloud_as_the_source_matches_nothing(self):
        with mock.patch.object(sp, "source", return_value="bambu"):
            trays = self.printer()["units"][0]["trays"]
        self.assertEqual([t["spool"] for t in trays], [None] * 4)

    def test_live_link_marks_the_printer_linkable(self):
        def fake_run(sock, user, code, topics, push, on_report, alive):
            on_report("DEV1", {"print": {"ams": {"ams": []}}})
        wrapped = mock.MagicMock()
        wrapped.__enter__.return_value = wrapped
        wrapped.getpeercert.return_value = b""
        with sp._live_lock:
            sp._live["printers"]["b1"]["bind"] = ""
        with mock.patch.object(sp.socket, "create_connection", return_value=mock.MagicMock()), \
                mock.patch.object(sp.ssl, "create_default_context", return_value=mock.Mock(wrap_socket=mock.Mock(return_value=wrapped))), \
                mock.patch.object(sp, "_mqtt_run", fake_run):
            sp._local_session("b1", {"name": "My A1", "ip": "10.0.0.9", "serial": "SER1", "code": "12345678"}, threading.Event())
        self.assertEqual(sp._live["printers"]["b1"]["bind"], "A")


class LinkedColourTest(Base):
    """#226: a slot linked by hand shows the linked spool's colour, material and name, not what the printer's tray
    still reads of the spool loaded before; the swatch never flashes back to it after the bind."""
    def setUp(self):
        super().setUp()
        self.spools.append({"id": 9, "archived": False, "remaining_weight": 700, "initial_weight": 1000,
                            "location": "My A1 A3", "extra": {}, "last_used": "",
                            "filament": {"id": 9, "name": "Green PETG", "material": "PETG", "color_hex": "00FF00"}})
        self.spools[1]["location"] = ""   # spool 9 holds A3 now
        with sp._live_lock:
            sp._live["printers"]["b1"]["units"][0][2] = {"id": "2", "tray_type": "PLA", "tray_color": "FFFF00FF",
                                                         "tray_sub_brands": "Yellow PLA", "remain": 40}

    def slot(self):
        printer = next(p for p in sp.live_snapshot()["printers"] if p["id"] == "b1")
        return printer["units"][0]["trays"][2]

    def test_linked_spool_paints_the_slot(self):
        tray = self.slot()
        self.assertEqual((tray["colour"], tray["type"], tray["name"]), ("00FF00", "PETG", "Green PETG"))
        self.assertEqual((tray["spool"], tray["linked"], tray["remain"], tray["empty"]), (9, "spooler", 40, False))

    def test_what_the_filament_lacks_stays_the_printers(self):
        self.spools[-1]["filament"] = {"id": 9, "name": "", "material": "", "color_hex": ""}
        tray = self.slot()
        self.assertEqual((tray["colour"], tray["type"]), ("FFFF00", "PLA"))   # never a made-up white
        self.assertEqual(tray["spool"], 9)

    def test_multi_colour_spool_shows_its_first_colour(self):
        self.spools[-1]["filament"] = {"id": 9, "name": "Duo", "material": "PLA", "multi_color_hexes": "#00ff00, 0000FF"}
        self.assertEqual(self.slot()["colour"], "00FF00")

    def test_unbound_slot_shows_the_printer_again(self):
        self.assertEqual(self.slot()["colour"], "00FF00")
        self.spools[-1]["location"] = ""
        tray = self.slot()
        self.assertEqual((tray["colour"], tray["type"], tray["name"], tray["spool"]), ("FFFF00", "PLA", "Yellow PLA", None))
        self.assertEqual(sp._live["printers"]["b1"]["units"][0][2]["tray_color"], "FFFF00FF")   # report never mutated

    def test_an_empty_tray_stays_empty(self):
        with sp._live_lock:
            sp._live["printers"]["b1"]["units"][0][2] = {"id": "2"}
        tray = self.slot()
        self.assertEqual((tray["empty"], tray["colour"], tray["spool"]), (True, "", 9))


class BookTest(Base):
    RUN = {"id": "r", "file": [{"n": 1, "grams": 10.0, "preset": "", "material": "PLA", "colour": "FF0000"}],
           "plan": None, "job": {}, "pct": 100, "result": "finished", "printer": "My A1", "printer_id": "b1",
           "name": "x", "late": False}

    def rows(self, trays):
        store = {"prints": [], "done": [], "active": {}}
        with mock.patch.object(sp, "usage_load", return_value=store), mock.patch.object(sp, "usage_save"), \
                mock.patch.object(sp, "current_origin", return_value=("http://sm", 1)), \
                mock.patch.object(sp, "plate_spools", return_value=self.spools), \
                mock.patch.object(sp, "usage_mode", return_value="ask"), mock.patch.object(sp, "hist_note"):
            sp.usage_finish(dict(self.RUN, trays=trays, used=[t["key"] for t in trays]))
        return store["prints"][0]["rows"]

    def test_a_linked_slot_is_booked_to_its_spool(self):
        row = self.rows([{"key": 2, "tray_type": "PLA", "tray_color": "FF0000FF"}])[0]
        self.assertEqual((row["spool"], row["how"]), (2, "link"))

    def test_the_rfid_spool_wins_over_a_link(self):
        row = self.rows([{"key": 0, "tray_type": "PLA", "tray_color": "FF0000FF", "tag_uid": TAG}])[0]
        self.assertEqual((row["spool"], row["how"]), (7, "rfid"))

    def test_external_spool(self):
        row = self.rows([{"key": 254, "tray_type": "PLA", "tray_color": "FF0000FF"}])[0]
        self.assertEqual(row["spool"], 8)

    def test_an_empty_slot_is_not_booked_to_an_old_link(self):
        row = self.rows([{"key": 2}])[0]
        self.assertEqual((row["spool"], row["how"]), (None, ""))

    def test_nothing_linked_stays_open(self):
        row = self.rows([{"key": 1, "tray_type": "PLA", "tray_color": "FF0000FF"}])[0]
        self.assertEqual((row["spool"], row["how"]), (None, ""))


if __name__ == "__main__":
    unittest.main()
