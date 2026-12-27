"""A slot matched by material and colour never takes a spool linked by hand to another printer's slot (#236).

Z-Mod on a Flashforge AD5X publishes its IFS slots to Moonraker's lane_data with only material and colour
(spool_id null unless a spool is set on the printer). The colour guess named the spool linked to a Creator 5 Pro
toolhead ("Drucker 2 A2"), so the AD5X card showed it loaded there and a print could book it."""
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()
mr = sp._moonraker

PRO_RED = {"id": 11, "location": "Drucker 2 A2", "remaining_weight": 713, "filament":
           {"id": 1, "name": "Pro Red", "material": "PLA", "color_hex": "D0201B", "vendor": {"name": "R3D"}}}
SHELF_RED = {"id": 12, "location": "Regal A2", "remaining_weight": 500, "filament":
             {"id": 2, "name": "Pro Red", "material": "PLA", "color_hex": "D0201B", "vendor": {"name": "R3D"}}}
LANE = {"lane0": {"lane": "0", "material": "PLA", "color": "#D0201B", "name": "PLA", "spool_id": None}}


class BoundSpoolGuessTest(unittest.TestCase):
    def setUp(self):
        cfg = mock.patch.object(mr._printers, "printers_cfg", return_value=[{"id": "p1", "name": "Drucker 2", "units": []}])
        cfg.start()
        self.addCleanup(cfg.stop)

    def slot(self, spools, lanes=LANE):
        return mr.lane_units(lanes, spools, "")[0]["tray"][0]

    def test_lane_guess_skips_a_spool_linked_to_another_printer(self):
        tray = self.slot([PRO_RED])
        self.assertIsNone(tray.get("spool_id"))
        self.assertEqual((tray["tray_type"], tray["tray_color"]), ("PLA", "D0201BFF"))

    def test_lane_guess_still_takes_a_spool_on_a_shelf(self):
        # "Regal A2" looks like a slot link but names no printer: a plain storage place, still guessed.
        self.assertEqual(self.slot([PRO_RED, SHELF_RED])["spool_id"], 12)

    def test_spool_the_printer_names_is_kept(self):
        tray = self.slot([PRO_RED], {"lane0": dict(LANE["lane0"], spool_id=11)})
        self.assertEqual((tray["spool_id"], tray["linked"]), (11, "printer"))

    def test_other_link_owners_and_letters(self):
        for location in ("drucker 2 a2", "Drucker  2 C1", "Kobra S3", "Snapmaker U1 T1", "Live Card A4"):
            spool = dict(PRO_RED, location=location)
            with mock.patch.dict(mr._live_updates._live["printers"], {"x": {"name": "Live Card"}}), \
                 mock.patch.object(mr._peers, "_published", return_value=[("10.0.0.9", "Kobra")]):
                self.assertEqual(mr.unbound([spool]), [], location)
        for location in ("", None, "Drucker 2", "Drucker 2 B2", "Other A2", "Drucker 2 A2000"):
            spool = dict(PRO_RED, location=location)
            self.assertEqual(mr.unbound([spool]), [spool], location)

    def test_anycubic_guess_skips_it_too(self):
        tray = sp._anycubic.kx_tray(0, {"type": "PLA", "color": [208, 32, 27], "status": 5}, [PRO_RED], "")
        self.assertIsNone(tray["spool_id"])


if __name__ == "__main__":
    unittest.main()
