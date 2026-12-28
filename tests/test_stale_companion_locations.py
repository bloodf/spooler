"""A companion outside the catalog (Flashforge Control, Creality Control) that leaves the mesh, or keeps running with
no printers, must not keep its link names in Spooler: a printer that later takes over its address would read and
write slot links under the gone printer's name. Names count only while their companion publishes them, as after a
restart; other companions' names stay."""
import os
import time
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()
mr = sp._moonraker


def entry(pid, printers=()):
    return {"mesh": 1, "id": pid, "name": pid, "version": "9.9.9", "session": pid + "-s", "started": 0,
            "ts": time.time(), "pid": os.getpid(), "state": "ready", "caps": {}, "printers": list(printers),
            "page": {"kind": "tab"}, "wizard": {}}


FF = [{"host": "10.0.0.5", "name": "Drucker 2", "family": "flashforge"}]
CR = [{"host": "10.0.0.6", "name": "K1 Max", "family": "creality"}]
KB = [{"host": "10.0.0.8", "name": "Kobra S1", "family": "kobra-lan", "connected": True}]
FF_A2 = {"id": 11, "location": "Drucker 2 A2", "remaining_weight": 713, "filament":
         {"id": 1, "name": "Pro Red", "material": "PLA", "color_hex": "D0201B", "vendor": {"name": "R3D"}}}
CR_S5 = {"id": 21, "location": "K1 Max S5", "remaining_weight": 600, "filament":
         {"id": 2, "name": "Blue", "material": "PLA", "color_hex": "1020D0", "vendor": {"name": "X"}}}


class StaleCompanionLocations(unittest.TestCase):
    def setUp(self):
        reg = sp._mesh._registry()
        self.addCleanup(lambda: setattr(reg, "entries", {}))
        self.addCleanup(sp._peer.update, locations={}, seen={}, kobra=None)
        cfg = mock.patch.object(mr._printers, "printers_cfg", return_value=[])
        cfg.start()
        self.addCleanup(cfg.stop)
        sp._peer.update(locations={}, seen={}, kobra=None)
        self.publish(flashforgecontrol=FF, crealitycontrol=CR, kobracontrol=KB)
        self.assertEqual(sorted(sp._published()),
                         [("10.0.0.5", "Drucker 2"), ("10.0.0.6", "K1 Max"), ("10.0.0.8", "Kobra S1")])

    def publish(self, **printers):
        sp._mesh._registry().entries = {pid: entry(pid, listed) for pid, listed in printers.items()}
        sp.watch_peer_links()

    def test_same_address_never_merges_two_companions_slot_names(self):
        host = KB[0]["host"]
        self.publish(kobracontrol=KB, crealitycontrol=[dict(CR[0], host=host + ":9999", link_name="K2 Oficina")])
        self.assertEqual(sp.location_write("", host), "")
        self.assertEqual(sp.location_names("", host), ())
        stock = [dict(CR_S5, location="K2 Oficina S5"), dict(CR_S5, id=22, location="Kobra S1 S5")]
        for plugin, name, sid in (("crealitycontrol", "K2 Oficina", 21), ("kobracontrol", "Kobra S1", 22)):
            with self.subTest(plugin=plugin):
                names = sp.location_names("", host, plugin=plugin)
                self.assertEqual(names, (name,))
                self.assertEqual(sp.location_write("", host, plugin=plugin), name)
                self.assertEqual(mr.spool_at_slot(stock, names, "S", 5)["id"], sid)

    def test_names_go_when_the_companion_leaves(self):
        self.publish(crealitycontrol=CR, kobracontrol=KB)
        self.assertEqual(sorted(sp._published()), [("10.0.0.6", "K1 Max"), ("10.0.0.8", "Kobra S1")])
        self.assertEqual(sp.location_write("", "10.0.0.5"), "")
        self.assertEqual(sorted(sp.location_others("10.0.0.9")), ["K1 Max", "Kobra S1"])
        self.assertEqual(sp.location_write("", "10.0.0.6"), "K1 Max")   # the companions still running keep theirs

    def test_names_go_when_the_companion_lists_no_printer(self):
        self.publish(flashforgecontrol=(), crealitycontrol=CR, kobracontrol=KB)
        self.assertNotIn("Drucker 2", sp.location_names("", "10.0.0.5"))
        self.assertEqual(sp.location_write("", "10.0.0.6"), "K1 Max")

    def test_the_last_companion_leaving_goes_back_to_no_names(self):
        self.publish(flashforgecontrol=(), crealitycontrol=())
        self.assertEqual(sp._published(), [])
        # Nothing published: linking clears every link that binds the slot again, as documented.
        self.assertFalse(sp.location_known("10.0.0.9"))

    def test_a_companion_coming_back_publishes_its_names_again(self):
        self.publish(crealitycontrol=CR)
        self.publish(flashforgecontrol=FF, crealitycontrol=CR)
        self.assertEqual(sp.location_write("", "10.0.0.5"), "Drucker 2")
        self.assertIn("Drucker 2", sp.location_names("", "10.0.0.5"))

    def test_a_reused_address_reads_and_writes_only_the_new_printers_name(self):
        self.publish(crealitycontrol=CR + [{"host": "10.0.0.5", "name": "K2 Plus", "family": "creality"}])
        self.assertEqual(sp.location_write("", "10.0.0.5"), "K2 Plus")
        self.assertNotIn("Drucker 2", sp.location_names("", "10.0.0.5"))
        self.assertIsNone(mr.spool_at_slot([FF_A2], sp.location_names("", "10.0.0.5"), "A", 2))

    def test_the_catalog_companion_keeps_its_names_and_printer(self):
        self.publish(kobracontrol=KB)
        self.assertEqual(sp._published(), [("10.0.0.8", "Kobra S1")])
        self.assertEqual(sp.location_write("", "10.0.0.8"), "Kobra S1")

    def test_colour_guess_after_a_companion_leaves(self):
        # #236: a spool linked to a printer Spooler still knows is never guessed; one linked under a name only the
        # gone companion published is a free location again, as after a restart.
        self.assertEqual(mr.unbound([FF_A2, CR_S5]), [])
        self.publish(crealitycontrol=CR)
        self.assertEqual(mr.unbound([FF_A2, CR_S5]), [FF_A2])
        with mock.patch.object(mr._printers, "printers_cfg", return_value=[{"id": "p1", "name": "Drucker 2"}]):
            self.assertEqual(mr.unbound([FF_A2, CR_S5]), [])


if __name__ == "__main__":
    unittest.main()
