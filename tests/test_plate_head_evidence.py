"""A U1 link can veto a spare even when it can no longer confirm a spool."""

import unittest
from types import SimpleNamespace
from unittest import mock

from plugin_loader import load
from test_u1_plate_binding import COLOURS, HOST, MODEL, PRESET, U1, spool

sp, _ = load()
LOCAL = ("press.invalid:7125", "Linha Azul")
OTHER = ("press.invalid:7126", "Linha Verde U1")
SHORT = ([412], "short", 11)
UNKNOWN = ([], "unknown", None)
SPARE = ([812], "ok", 711)


class PlateHeadEvidence(unittest.TestCase):
    def setUp(self):
        self.reel = dict(spool(2, 11), id=412, location="Linha Azul T2")
        spare = dict(spool(2, 711), id=812, location="Shelf")
        spare["filament"].update(id=812, vendor={"name": "Snapmaker"})
        self.stock = [self.reel, spare]
        self.names = [LOCAL]
        settings = {"spoolman_url": "https://stock.invalid", "stats": {"cur": "eur"}}
        self.enterContext(mock.patch.object(sp, "get_settings", return_value=settings))
        self.enterContext(mock.patch.object(sp, "plate_spools", return_value=self.stock))
        self.enterContext(mock.patch.dict(sp._spoolman_sync._origin, key=None, gen=0))
        self.enterContext(mock.patch.dict(sp._peer, locations={"u1control": self.names}))

        def publication(plugin):
            if plugin == "u1control":
                return {"locations": [{"host": host, "name": name} for host, name in self.names]}

        self.enterContext(mock.patch.object(sp._peers, "_read_peer", side_effect=publication))
        self.enterContext(mock.patch.dict(sp._live, printers={}, links={}))
        printer = {"target": U1, "model": MODEL, "label": MODEL, "hosts": [HOST]}
        compat = {PRESET: {"now": True, "printers": [U1], "cond": ""}}
        self.enterContext(mock.patch.dict(sp._ui_snap, printers=[printer], user_compat=compat, selected=U1))
        printers = sp.auto_printers(sp._ui_snap)
        self.enterContext(mock.patch.object(sp, "_auto_printers", printers))
        self.pid = printers[0]["id"]
        self.enterContext(mock.patch.dict(sp._local, {self.pid: {"link": printers[0]}}))
        config = {"printer_model": MODEL, "printer_settings_id": U1, "print_host": HOST}
        slot = dict(n=2, grams=75.5, preset=PRESET, material="PETG", colour=COLOURS[1],
                    vendor="Snapmaker", ams=False)
        self.slots = sp.for_plate(SimpleNamespace(config_value=config.get), [slot])

    def report(self):
        config = dict(filament_exist=[False, True], filament_type=["", "PETG"],
                      filament_color_rgba=["", COLOURS[1] + "FF"], filament_vendor=["", "Snapmaker"])
        doc, heads = sp.moon_report({"print_task_config": config}, None, self.stock, U1, host=HOST)
        sp.live_apply(self.pid, MODEL, doc, link=self.pid, full=True, track=False)
        sp.moon_mark(self.pid, dict(doc, u1=True), heads)
        sp._live["links"][self.pid] = "live"
        self.state = sp._live["printers"][self.pid]
        return self.state["units"][0][1]

    def check(self, age=0):
        with mock.patch.object(sp.plate_check, "time") as clock:
            clock.time.return_value = self.state["time"] + age
            _, (row,) = sp.check_plate(self.slots, 10)
        return row["ids"], row["status"], row.get("have")

    def test_expiry_does_not_release_a_head_when_its_alias_disappears(self):
        self.report()
        self.assertEqual(self.check(35), SHORT)
        self.names.clear()
        self.assertEqual(self.check(35), UNKNOWN)
        self.assertEqual(self.check(35.001), UNKNOWN)
        self.names.append(LOCAL)
        self.assertEqual(self.check(36), UNKNOWN)
        self.report()
        self.assertEqual(self.check(), SHORT)

    def test_only_a_new_report_releases_a_moved_spool(self):
        self.assertEqual(self.report()["linked"], "u1control")
        self.reel["location"] = "Shelf"
        self.assertEqual(self.check(36), UNKNOWN)
        self.assertFalse(self.report().get("linked"))
        self.assertEqual(self.check(), SPARE)
        self.assertEqual(self.check(36), SPARE)

    def test_other_printers_u1_suffix_does_not_block_an_unbound_head(self):
        self.reel["location"] = "  linha   verde u1 t2 "
        for host in ("other.invalid:7125", OTHER[0]):
            with self.subTest(host=host):
                self.names[:] = [LOCAL, (host, OTHER[1])]
                self.assertFalse(self.report().get("linked"))
                self.assertEqual(self.check(), SPARE)

    def test_foreign_name_requires_an_unambiguous_destination(self):
        self.reel["location"] = "Linha Verde U1 T2"
        self.names.append(OTHER)
        self.assertFalse(self.report().get("linked"))
        sp._ui_snap["printers"] *= 2
        self.assertEqual(self.check(), UNKNOWN)

    def test_unknown_or_shared_u1_name_still_blocks_the_spare(self):
        self.reel["location"] = "Linha Verde U1 T2"
        for names in ([LOCAL], [(LOCAL[0], "linha  verde U1"), OTHER]):
            with self.subTest(names=names):
                self.names[:] = [LOCAL, OTHER]
                self.assertFalse(self.report().get("linked"))
                self.names[:] = names
                self.assertEqual(self.check(), UNKNOWN)
                self.assertEqual(self.report()["linked"], "u1control")
                self.assertEqual(self.check(), UNKNOWN)
