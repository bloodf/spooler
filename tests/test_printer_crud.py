"""Printers found from the presets can be removed in the Printer tab, stay removed across a new preset read and a
restart, and come back only when added back (owner bug 2026-12-02: "in spooler after adding we cant remove").
Hand-added printers: add, rename, edit the address, remove. Settings are in memory; no printer is contacted."""

import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()

BASE = "http://10.0.0.9"
OTHER = "http://10.0.0.10"
SNAP = {"printers": [{"label": "Generic Klipper Printer", "hosts": [BASE, OTHER], "names": {BASE: "Voron", OTHER: "Trident"}}]}


class PrinterCrudCase(unittest.TestCase):
    def store(self, settings: dict) -> bool:
        self.settings = settings
        return True

    def setUp(self):
        self.settings = {"printers": {"spoolman": []}}
        self.synced = 0
        patches = [mock.patch.object(sp, "get_settings", lambda: self.settings),
                   mock.patch.object(sp, "save_settings", self.store),
                   mock.patch.object(sp, "source", return_value="spoolman"),
                   mock.patch.object(sp, "prune_codes"),
                   mock.patch.object(sp, "_local_sync", side_effect=self.sync)]
        for p in patches:
            p.start()
            self.addCleanup(p.stop)
        self.read_presets()
        self.addCleanup(sp._auto_printers.clear)
        self.addCleanup(sp._removed_printers.clear)

    def sync(self):
        self.synced += 1

    def read_presets(self):
        """What refresh_snapshot does with OrcaSlicer's presets (on start and on every preset change)."""
        sp._auto_printers[:] = sp.auto_printers(SNAP)
        sp._removed_printers[:] = sp.auto_printers(SNAP, removed=True)

    def listed(self):
        return [p["name"] for p in sp.printer_state()["printers"]]


class RemoveFoundPrinterTest(PrinterCrudCase):
    def test_both_found_printers_are_listed(self):
        self.assertEqual(self.listed(), ["Voron", "Trident"])
        self.assertEqual(sp.printer_state()["removed_printers"], [])

    def test_removed_printer_leaves_the_list_and_its_connection_stops(self):
        self.assertTrue(sp.remove_auto(BASE))
        self.assertEqual(self.listed(), ["Trident"])
        self.assertEqual(self.settings["printer_removed"], [BASE])
        self.assertEqual(self.synced, 1)
        self.assertEqual(sp.printer_state()["removed_printers"], [{"ip": BASE, "name": "Voron"}])

    def test_a_new_preset_read_does_not_bring_it_back(self):
        sp.remove_auto(BASE)
        self.read_presets()
        self.assertEqual(self.listed(), ["Trident"])

    def test_it_stays_removed_after_a_restart(self):
        sp.remove_auto(BASE)
        sp._auto_printers.clear()
        sp._removed_printers.clear()  # a fresh start: only the settings file is left
        self.read_presets()
        self.assertEqual(self.listed(), ["Trident"])

    def test_removing_the_last_printer_leaves_none(self):
        sp.remove_auto(BASE)
        sp.remove_auto(OTHER)
        self.assertEqual(self.listed(), [])
        self.assertEqual(self.settings["printer_removed"], sorted([BASE, OTHER]))

    def test_added_back_it_is_listed_again_and_stays(self):
        sp.remove_auto(BASE)
        self.assertTrue(sp.remove_auto(BASE, gone=False))
        self.assertEqual(sorted(self.listed()), ["Trident", "Voron"])
        self.assertEqual(self.settings["printer_removed"], [])
        self.read_presets()
        self.assertEqual(sorted(self.listed()), ["Trident", "Voron"])

    def test_its_id_survives_removal_so_saved_slots_come_back(self):
        before = {p["ip"]: p["id"] for p in sp._auto_printers}
        sp.remove_auto(BASE)
        self.read_presets()
        sp.remove_auto(BASE, gone=False)
        self.assertEqual({p["ip"]: p["id"] for p in sp._auto_printers}, before)

    def test_unknown_or_bad_hosts_change_nothing(self):
        for host in ("http://10.9.9.9", None, 5, ["x"]):
            self.assertFalse(sp.remove_auto(host))
        self.assertFalse(sp.remove_auto(BASE, gone=False), "not removed, so nothing to add back")
        self.assertNotIn("printer_removed", self.settings)
        self.assertEqual(self.synced, 0)

    def test_a_custom_name_survives_removal(self):
        sp.save_printers([dict(sp._auto_printers[0], custom_name="Bench")])
        sp.remove_auto(BASE)
        self.assertEqual(sp.printer_state()["removed_printers"], [{"ip": BASE, "name": "Bench"}])
        sp.remove_auto(BASE, gone=False)
        self.assertIn("Bench", self.listed())

    def test_the_page_learns_of_it_on_its_next_poll(self):
        rev = sp.printer_state()["printers_rev"]
        sp.remove_auto(BASE)
        msg = sp.live_message()
        self.assertGreater(msg["printers_rev"], rev)
        self.assertEqual([p["name"] for p in msg["printers"]], ["Trident"])
        self.assertEqual(msg["removed_printers"], [{"ip": BASE, "name": "Voron"}])


class HandAddedPrinterTest(PrinterCrudCase):
    def save(self, printers):
        sp.save_printers(printers)
        return sp.printer_state()["printers"]

    def test_add_rename_edit_address_remove(self):
        listed = self.save([{"id": "p1", "name": "Printer", "units": []}])
        self.assertEqual([p["name"] for p in listed], ["Printer", "Voron", "Trident"])
        listed = self.save([{"id": "p1", "name": "Bench", "units": [], "type": "prusalink", "ip": "10.0.0.5"}])
        self.assertEqual((listed[0]["name"], listed[0]["ip"]), ("Bench", "10.0.0.5"))
        listed = self.save([{"id": "p1", "name": "Bench", "units": [], "type": "prusalink", "ip": "10.0.0.6:8080"}])
        self.assertEqual(listed[0]["ip"], "10.0.0.6:8080")
        listed = self.save([])
        self.assertEqual([p["name"] for p in listed], ["Voron", "Trident"], "removed; the found printers stay")

    def test_saving_the_hand_added_list_never_removes_a_found_printer(self):
        self.save([{"id": "p1", "name": "Printer", "units": []}])
        self.save([])
        self.assertNotIn("printer_removed", self.settings)

    def test_an_address_spooler_cannot_use_is_not_saved(self):
        listed = self.save([{"id": "p1", "name": "X1", "units": [], "ip": "10.0.0.5:80"}])
        self.assertEqual(listed[0]["ip"], "", "a Bambu printer takes no port: the page refuses it before saving")


class SettingsNotWrittenTest(PrinterCrudCase):
    """A settings write that fails (another window holds the file, a full disk) must not pass for a save: the page
    redraws from what is saved, and no connection starts on a printer list that was never written."""

    def setUp(self):
        super().setUp()
        self.enterContext(mock.patch.object(sp, "save_settings", return_value=False))
        self.before = dict(self.settings)
        self.rev = sp._printers_rev["n"]

    def test_printer_tab_save(self):
        self.assertFalse(sp.save_from_page({"printers": [{"id": "p1", "name": "Printer", "units": []}]}))
        self.assertEqual(sp._printers_rev["n"], self.rev + 1)
        self.assertEqual((self.settings, self.synced), (self.before, 0))

    def test_remove_found_printer(self):
        self.assertFalse(sp.remove_auto(BASE))
        self.assertEqual(self.listed(), ["Voron", "Trident"])
        self.assertEqual(sp.printer_state()["removed_printers"], [])
        self.assertEqual(self.synced, 0)

    def test_slice_map(self):
        sp.save_slice_map({"My MK4": "mk4"})
        self.assertEqual(sp._printers_rev["n"], self.rev + 1)
        self.assertEqual(sp.slice_map(), {})


if __name__ == "__main__":
    unittest.main()
