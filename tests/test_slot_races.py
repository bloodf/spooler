"""Changing one AMS slot never brings back another slot's earlier spool (GitHub #226): a spool list read while Spooler
writes a location can answer with the locations from before the write. Spoolman is a fake whose answers can be held
back; nothing reaches a server or a printer."""

import copy
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()

URL = "http://spoolman.test:7912"
CFG = [{"id": "b1", "name": "P1S", "type": "bambu", "ip": "10.0.0.9", "units": []}]
TRAY = {"tray_type": "PLA", "tray_color": "FF0000FF"}


def spool(sid, location=None, used=None):
    return {"id": sid, "archived": False, "remaining_weight": 500, "initial_weight": 1000, "location": location, "extra": {},
            "last_used": used, "filament": {"id": sid, "name": f"F{sid}", "material": "PLA", "color_hex": "FF0000", "weight": 1000}}


class Case(unittest.TestCase):
    """Slot 3 holds spool 1 and slot 4 spool 2, both printed with; spools 3 and 4 are new."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.server = {s["id"]: s for s in (spool(1, "P1S A3", "2026-12-01"), spool(2, "P1S A4", "2026-12-02"), spool(3), spool(4))}
        self.hook = lambda method, path, body: None   # runs after the server answered, before the plugin has the answer
        settings = {"spool_source": "spoolman", "spoolman_url": URL}
        for patch in (mock.patch.object(sp, "DATA_DIR", Path(tmp.name)), mock.patch.object(sp, "get_settings", lambda: settings),
                      mock.patch.object(sp, "printers_cfg", return_value=[dict(p) for p in CFG]),
                      mock.patch.object(sp, "_spoolman_open", self.open), mock.patch.object(sp, "ensure_fields", lambda: None),
                      mock.patch.object(sp, "links_changed", lambda: None),
                      mock.patch.dict(sp._placed, clear=True),
                      mock.patch.dict(sp._listed, key="", spools=None, sig="", at=0.0),
                      mock.patch.dict(sp._spool_cache, url="", time=0.0, spools=[])):
            patch.start()
            self.addCleanup(patch.stop)
        with sp._live_lock:
            sp._live["printers"]["b1"] = {"name": "P1S", "time": 0.0, "link": "b1", "bind": "A", "ext": {},
                                          "units": {0: {i: {"id": str(i), **TRAY} for i in range(4)}}}
        self.addCleanup(lambda: sp._live["printers"].pop("b1", None))
        self.assertTrue(sp.fresh_spools(None)["ok"])

    def open(self, base, path, method="GET", body=None):
        path = path.partition("?")[0]
        if path == "spool":
            answer = copy.deepcopy(list(self.server.values()))
        else:
            row = self.server[int(path.removeprefix("spool/"))]
            if method == "PATCH":
                row.update(body)
            answer = copy.deepcopy(row)
        self.hook(method, path, body)
        return answer

    def slots(self):
        trays = next(p for p in sp.live_snapshot()["printers"] if p["id"] == "b1")["units"][0]["trays"]
        return trays[2]["spool"], trays[3]["spool"]

    def kept(self):
        return {s["id"]: s["location"] for s in sp.cached_spools()["spools"]}

    def held_read(self, read=lambda: sp.fresh_spools(None)):
        """Start a list read whose answer is made now and arrives when the returned function is called."""
        made, release = threading.Event(), threading.Event()

        def hold(method, path, body):
            if path == "spool" and threading.current_thread() is thread:
                made.set()
                self.assertTrue(release.wait(10))
        thread = threading.Thread(target=read, daemon=True)
        self.hook = hold
        thread.start()
        self.assertTrue(made.wait(10))

        def arrive():
            release.set()
            thread.join(10)
            self.assertFalse(thread.is_alive())
        self.addCleanup(arrive)
        return arrive


class LateReadTest(Case):
    def test_a_list_read_before_a_change_does_not_bring_the_old_spool_back(self):
        arrive = self.held_read()
        self.assertTrue(sp.slot_bind(3, "b1", 2, True)["ok"])
        arrive()
        self.assertEqual(self.slots(), (3, 2))
        self.assertEqual((self.kept()[3], self.kept()[1]), ("P1S A3", None), "nor in the list the page shows first")
        self.assertTrue(sp.slot_bind(4, "b1", 3, True)["ok"])
        self.assertEqual(self.slots(), (3, 4), "changing slot 4 leaves slot 3 alone")

    def test_a_spool_moved_from_slot_3_to_slot_4_stays_there(self):
        arrive = self.held_read()
        self.assertTrue(sp.slot_bind(1, "b1", 3, True)["ok"])
        self.assertTrue(sp.slot_bind(3, "b1", 2, True)["ok"])
        arrive()
        self.assertEqual(self.slots(), (3, 1))

    def test_a_list_that_arrives_during_the_change_is_corrected_too(self):
        # Read by another part of Spooler between the link and the removal of the old one: both spools name slot 3.
        for step in (("PATCH", "spool/3"), ("GET", "spool"), ("GET", "spool/1"), ("PATCH", "spool/1")):
            with self.subTest(step=step):
                self.server.update({1: spool(1, "P1S A3", "2026-12-01"), 3: spool(3)})
                self.hook = lambda *a: None
                sp.fresh_spools(None)
                busy = []

                def read(method, path, body, step=step):
                    if (method, path) == step and not busy:
                        busy.append(1)
                        sp.get_spools(URL)
                self.hook = read
                self.assertTrue(sp.slot_bind(3, "b1", 2, True)["ok"])
                self.assertTrue(busy)
                self.assertEqual(self.slots(), (3, 2))
                self.assertEqual((self.kept()[3], self.kept()[1]), ("P1S A3", None))

    def test_unassign_and_move_survive_a_late_read(self):
        arrive = self.held_read()
        self.assertTrue(sp.slot_bind(1, "b1", 2, False)["ok"])
        self.assertTrue(sp._spool_write("move", 2, {"location": "Dry box"})["ok"])
        arrive()
        self.assertEqual(self.slots(), (None, None))
        self.assertEqual((self.kept()[1], self.kept()[2]), (None, "Dry box"))

    def test_a_location_changed_in_spoolman_afterwards_is_taken(self):
        self.assertTrue(sp.slot_bind(3, "b1", 2, True)["ok"])
        self.server[3]["location"], self.server[1]["location"] = None, "P1S A3"
        sp.fresh_spools(None)
        self.assertEqual(self.slots(), (1, 2))

    def test_reads_and_writes_within_one_clock_tick_keep_their_order(self):
        # Windows' clock moves every 15.6 ms: a read and a write can carry the same time.
        with mock.patch.object(sp.time, "monotonic", return_value=sp.time.monotonic()):
            arrive = self.held_read(lambda: sp.get_spools(URL))
            self.assertTrue(sp.slot_bind(3, "b1", 2, True)["ok"])
            arrive()
            self.assertEqual(self.slots(), (3, 2), "a read begun before the write keeps the write")
            self.server[3]["location"], self.server[1]["location"] = None, "P1S A3"
            self.assertTrue(sp.get_spools(URL)["ok"])
            self.assertEqual(self.slots(), (1, 2), "a read begun after it takes Spoolman's newer locations")


class SwitchTest(Case):
    def test_the_old_and_the_new_spool_change_places_in_one_step(self):
        seen = []
        self.hook = lambda method, path, body: seen.append(self.slots())
        self.assertTrue(sp.slot_bind(3, "b1", 2, True)["ok"])
        self.assertEqual(set(seen), {(1, 2)}, "a report made meanwhile shows the slot as it was")
        rows = [s for s in sp._spool_cache["spools"] if s["location"] == "P1S A3"]
        self.assertEqual([s["id"] for s in rows], [3])
        self.assertEqual(self.slots(), (3, 2))

    def test_the_new_spool_never_shares_the_slot_in_the_list(self):
        seen = []
        self.hook = lambda method, path, body: seen.append(
            sum(s["location"] == "P1S A3" for s in sp._spool_cache["spools"]))
        self.assertTrue(sp.slot_bind(3, "b1", 2, True)["ok"])
        self.assertEqual(set(seen), {1})


if __name__ == "__main__":
    unittest.main()
