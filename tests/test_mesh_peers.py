"""Spooler on the foundation's plugin mesh (mesh.py): it joins with spool_source and stock, reads U1 Control, Kobra
Control and any other companion from their mesh entries, still serves older ones through the presence and stock
files, and two OrcaSlicer windows no longer take turns over presence.json."""

import json
import os
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()
URL = "http://alice:s3cret@Box:7912/"
SPOOLS = [
    {"id": 7, "archived": False, "remaining_weight": 500.0, "initial_weight": 1000.0, "location": "Shelf",
     "filament": {"id": 70, "name": "Matte Black", "material": "PLA", "color_hex": "111111", "vendor": {"name": "Acme"}}},
]


def registry():
    return sp._mesh._registry()


def entry(pid, printers=(), caps=None, ts=None):
    """A companion's mesh entry, as a newer U1 Control or Kobra Control publishes it."""
    return {"mesh": 1, "id": pid, "name": pid, "version": "9.9.9", "session": pid + "-s", "started": 0,
            "ts": time.time() if ts is None else ts, "pid": os.getpid(), "state": "ready", "caps": caps or {},
            "printers": list(printers), "page": {"kind": "tab"}, "wizard": {}}


class MeshCase(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        settings = {"spool_source": "spoolman", "spoolman_url": URL, "low_stock_grams": 100}
        for patch in (mock.patch.object(sp, "_orca_data_dir", lambda: self.root),
                      mock.patch.object(sp, "get_settings", lambda: settings),
                      mock.patch.object(sp, "PEER_BEAT", 60.0)):
            patch.start()
            self.addCleanup(patch.stop)
        reg = registry()
        self.addCleanup(lambda: setattr(reg, "entries", {}))
        self.addCleanup(lambda: setattr(reg, "inbox", {}))
        reg.entries, reg.inbox = {}, {}
        sp._peer.update(locations={}, seen={}, kobra=None, links=0, served=None, stock_at=0.0)

    def start(self):
        sp.start_presence()
        self.addCleanup(lambda: sp.stop_presence() if sp._peer["users"] else None)

    def put(self, plugin, name, doc):
        folder = self.root / plugin
        folder.mkdir(exist_ok=True)
        (folder / name).write_text(json.dumps(doc), encoding="utf-8")

    def legacy(self, plugin, pid=None, ts=None, wants=True, **more):
        now = time.time()
        doc = {"schema": "orca-plugin-presence", "version": 1, "plugin": plugin, "session": plugin + "-s",
               "pid": os.getpid() if pid is None else pid, "ts": now if ts is None else ts, "state": "active", **more}
        if wants:
            doc["wants"] = {"stock_until": now + 30, "stock_request": 3}
        self.put(plugin, "presence.json", doc)

    def read(self, plugin, name):
        path = self.root / plugin / name
        return json.loads(path.read_text(encoding="utf-8")) if path.exists() else None


class JoinsTheMesh(MeshCase):
    def test_spooler_joins_with_its_capabilities_and_leaves(self):
        self.start()
        mine = registry().entries["spooler"]
        self.assertEqual((mine["mesh"], mine["version"], mine["page"]["kind"]), (1, sp.PLUGIN_VERSION, "tab"))
        self.assertEqual(mine["caps"]["stock"], {"v": 1})
        self.assertEqual(mine["foundation"], sp._ui_build.UI_FOUNDATION)
        sp.stop_presence()
        self.assertNotIn("spooler", registry().entries)

    def test_a_spoolman_read_is_published_as_spool_source_without_credentials(self):
        self.start()
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(sp.clean_url(URL), 4)):
            sp.publish_stock(URL, SPOOLS)
        cap = registry().entries["spooler"]["caps"]["spool_source"]
        self.assertEqual((cap["v"], cap["source"], cap["origin"], cap["gen"], cap["count"], cap["low_stock_grams"]),
                         (1, "spoolman", "http://box:7912", 4, 1, 100.0))
        self.assertEqual((cap["rows"][0]["id"], cap["rows"][0]["name"]), (7, "Matte Black"))
        self.assertNotIn("s3cret", json.dumps(registry().entries["spooler"]))
        self.assertIsNone(self.read("spooler", "stock.json"), "no older peer asked: no file")

    def test_a_beat_keeps_the_rows_of_the_same_read(self):
        self.start()
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(sp.clean_url(URL), 4)):
            sp.publish_stock(URL, SPOOLS)
            sp.peer_tick()
        self.assertEqual(registry().entries["spooler"]["caps"]["spool_source"]["count"], 1)
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(sp.clean_url(URL), 5)):
            sp.peer_tick()   # the source changed: those rows are no longer of it
        cap = registry().entries["spooler"]["caps"]["spool_source"]
        self.assertEqual((cap["gen"], cap["count"], cap["rows"]), (5, 0, []))


class OddMeshEntries(MeshCase):
    def test_an_entry_of_an_odd_shape_raises_out_of_no_reader(self):
        """SPL-105: caps a list, printers a dict: readers documented as never raising. Since foundation 5.27.0 the
        mesh reads a field of the wrong shape as empty, so the companion's presence file still answers."""
        registry().entries["kobracontrol"] = dict(entry("kobracontrol"), caps=["slot_links"], printers={"a": 1})
        self.legacy("kobracontrol", printers=[{"host": "10.0.0.5", "connected": True}])
        read = sp._peers._read_peer("kobracontrol")
        self.assertEqual(read["printers"], [{"host": "10.0.0.5", "connected": True}])
        sp.kobra_holds("10.0.0.5")
        sp.peer_wants("kobracontrol")
        sp.watch_peer_links()


class ReadsCompanionsFromTheMesh(MeshCase):
    """A companion that publishes everything on the mesh (slot_links capability, printers with their slots)."""

    def setUp(self):
        super().setUp()
        reg = registry()
        reg.entries = {
            "u1control": entry("u1control", [{"host": "http://10.0.0.7", "name": "U1", "link_name": "Workshop U1",
                                              "family": "u1", "connected": True}],
                               caps={"slot_links": {"v": 1, "links": 1000}}),
            "kobracontrol": entry("kobracontrol", [{"host": "10.0.0.5", "name": "Kobra S1", "family": "kobra-lan",
                                                    "connected": True, "device": "dev1", "boxes": [{"id": 0}]}]),
        }

    def test_u1_runs_and_kobra_holds_its_printer(self):
        self.assertEqual(sp.peer_context(), {"peers": {"u1control": True}})
        self.assertEqual(sp.kobra_holds("http://10.0.0.5:18910"), {"connected": True, "device": "dev1", "boxes": [{"id": 0}],
                                                               "names": ("Kobra S1",)})
        self.assertIsNone(sp.kobra_holds("10.0.0.7"), "a U1 is not a printer whose MQTT client a plugin holds")

    def test_link_names_and_moves_come_from_the_entries(self):
        with mock.patch.object(sp, "_ws_notify") as notify:
            sp.watch_peer_links()
            self.assertEqual(sp._peer["locations"]["u1control"], [("10.0.0.7", "Workshop U1")])
            self.assertEqual(sp._peer["locations"]["kobracontrol"], [("10.0.0.5", "Kobra S1")])
            notify.assert_not_called()
            reg = registry()
            reg.entries = {**reg.entries, "u1control": entry("u1control", caps={"slot_links": {"v": 1, "links": 2000}})}
            sp.watch_peer_links()
            notify.assert_called_once()

    def test_any_companion_with_printers_is_read_not_only_u1_and_kobra(self):
        reg = registry()
        reg.entries = {"acme_printers": entry("acme_printers", [{"host": "10.0.0.9", "name": "Acme", "family": "kobra-lan",
                                                                  "connected": True, "boxes": []}])}
        self.assertIn("acme_printers", sp.companion_ids())
        self.assertEqual(sp.kobra_holds("10.0.0.9")["connected"], True)

    def test_a_companion_that_stopped_answering_is_not_running(self):
        reg = registry()
        reg.entries = {"u1control": entry("u1control", ts=time.time() - 120)}
        self.assertEqual(sp.peer_context(), {"peers": {"u1control": False}})

    def test_mailbox_refresh_reads_spoolman_again(self):
        self.start()
        other = sp._mesh.Mesh("u1control", "U1 Control", "9.9.9")
        other.join()
        self.addCleanup(other.leave)
        self.assertTrue(other.send("spooler", "refresh"))
        sp._core._spool_cache["time"] = 99.0
        with mock.patch.object(sp, "_ws_notify") as notify:
            sp.peer_tick()
        self.assertEqual(sp._core._spool_cache["time"], float("-inf"))
        notify.assert_called_once()


class MeshCompanionsWithPresenceFiles(MeshCase):
    """U1 Control 0.33.0+ and Kobra Control 0.24.0+ as released: they join the mesh with only a "printers" capability
    and printers {host, name, family, connected}, and keep "wants", "links", "printer", the slots and every saved
    printer's link name in their presence file (mesh.sync_legacy(Presence.fields())). SPL-001, SPL-002."""

    BOX = [{"id": 0, "slots": [{"index": 0, "type": "PLA", "color": [255, 0, 0], "status": 5}]}]

    def setUp(self):
        super().setUp()
        registry().entries = {
            "u1control": entry("u1control", [{"host": "http://10.0.0.7", "name": "U1", "family": "u1", "connected": True}],
                               caps={"printers": {"v": 1, "family": "u1"}}),
            "kobracontrol": entry("kobracontrol", [{"host": "10.0.0.5", "name": "My Kobra", "family": "kobra-lan",
                                                    "connected": True}],
                                  caps={"printers": {"v": 1, "family": "kobra-lan"}}),
        }
        self.legacy("u1control", links=1000, locations=[{"host": "http://10.0.0.7", "name": "Workshop U1"}])
        self.legacy("kobracontrol", wants=False, links=5, printer={"host": "10.0.0.5", "name": "My Kobra"},
                    printers=[{"host": "10.0.0.5", "device": "dev1", "connected": True, "boxes": self.BOX}],
                    locations=[{"host": "10.0.0.5", "name": "My Kobra"}, {"host": "10.0.0.6", "name": "Garage Kobra"}])

    def test_the_u1_stock_request_in_its_presence_gets_stock_json(self):
        self.start()
        self.assertEqual(sp.peer_wants("u1control"), {"request": 3})
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(sp.clean_url(URL), 2)):
            self.assertTrue(sp.publish_stock(URL, SPOOLS))
        self.assertEqual(self.read("spooler", "stock.json")["spools"][0]["id"], 7)

    def test_a_link_change_in_the_presence_is_followed(self):
        with mock.patch.object(sp, "_ws_notify") as notify:
            sp.watch_peer_links()
            notify.assert_not_called()
            self.legacy("u1control", links=2000)
            sp.watch_peer_links()
            notify.assert_called_once()

    def test_kobra_slots_shown_printer_and_saved_link_names_come_from_the_file(self):
        sp.watch_peer_links()
        self.assertEqual(sp.kobra_holds("10.0.0.5"), {"connected": True, "device": "dev1", "boxes": self.BOX,
                                                  "names": ("My Kobra",)})
        self.assertEqual(sp._peer["kobra"], {"host": "10.0.0.5", "name": "My Kobra"})
        self.assertEqual(sp._peer["locations"]["kobracontrol"], [("10.0.0.5", "My Kobra"), ("10.0.0.6", "Garage Kobra")])
        self.assertEqual(sp._peer["locations"]["u1control"], [("10.0.0.7", "Workshop U1")])

    def test_slot_names_follow_the_report_even_when_the_file_and_mesh_differ(self):
        self.legacy("kobracontrol", locations=[{"host": "10.0.0.5", "name": "Workshop"}],
                    printers=[{"host": "10.0.0.5", "connected": True, "boxes": self.BOX}])
        self.assertEqual(sp.kobra_holds("10.0.0.5")["names"], ("Workshop",))
        registry().entries["kobracontrol"]["printers"][0].update(boxes=self.BOX, link_name="Second Kobra")
        self.assertEqual(sp.kobra_holds("10.0.0.5")["names"], ("Workshop",))
        self.legacy("kobracontrol", session="previous", locations=[{"host": "10.0.0.5", "name": "Workshop"}])
        self.assertEqual(sp.kobra_holds("10.0.0.5")["names"], ("Second Kobra",))

    def test_port_of_the_report_excludes_names_at_a_different_port(self):
        self.legacy("kobracontrol", locations=[{"host": "lab.example:7125", "name": "Left"},
                                             {"host": "lab.example:7126", "name": "Right"}],
                    printers=[{"host": "lab.example:7126", "connected": True, "boxes": self.BOX}])
        self.assertEqual(sp.kobra_holds("lab.example")["names"], ("Right",))

    def test_a_file_of_another_process_is_not_read(self):
        self.legacy("kobracontrol", pid=os.getpid() + 1, wants=False,
                    printers=[{"host": "10.0.0.5", "device": "dev1", "connected": True, "boxes": self.BOX}])
        self.assertEqual(sp.kobra_holds("10.0.0.5"), {"connected": True, "device": "", "boxes": [], "names": ("My Kobra",)})

    def test_a_partial_file_never_releases_a_reservation_in_memory(self):
        for listed in ([], [{"host": "workshop.example", "connected": True, "boxes": self.BOX}]):
            self.legacy("kobracontrol", printers=listed)
            self.assertEqual(sp.kobra_holds("10.0.0.5"), {"connected": True, "device": "", "boxes": [], "names": ("My Kobra",)})
            if listed:
                self.assertEqual(sp.kobra_holds("workshop.example")["boxes"], self.BOX)

    def test_a_mesh_report_only_supersedes_its_own_printer(self):
        known = {"host": "lab.example:7125", "family": "kobra-lan", "connected": True, "boxes": [], "boxes_reported": True}
        waiting = {"host": "lab.example:7126", "family": "kobra-lan", "connected": True}
        registry().entries["kobracontrol"]["printers"] = [known, waiting]
        self.legacy("kobracontrol", printers=[{**p, "boxes": self.BOX} for p in (known, waiting)])
        self.assertEqual(sp.kobra_holds("lab.example:7125")["boxes"], [])
        self.assertTrue(sp.kobra_holds("lab.example:7125")["boxes_reported"])
        self.assertEqual(sp.kobra_holds("http://LAB.example:7126/")["boxes"], self.BOX)
        self.assertIsNone(sp.kobra_holds("lab.example:7127"))
        self.assertFalse(sp.kobra_holds("lab.example")["connected"], "hold an ambiguous address without guessing a printer")
        self.legacy("kobracontrol", printers=[{"host": "lab.example", "connected": True, "boxes": self.BOX}])
        self.assertEqual(sp.kobra_holds("lab.example:7126")["boxes"], [], "a shared host cannot supply either port")

    def test_slots_or_a_manual_holder_from_the_mesh_do_not_depend_on_a_file(self):
        self.legacy("kobracontrol", pid=os.getpid() + 1, printers=[])
        live = registry().entries["kobracontrol"]["printers"][0]
        live.update(boxes=self.BOX, boxes_reported=True)
        self.assertEqual(sp.kobra_holds("10.0.0.5")["boxes"], self.BOX)
        live.update(boxes=[], holder={"type": "PLA", "color": [0, 0, 255], "other": "ignored"})
        self.assertEqual(sp.kobra_holds("10.0.0.5")["holder"], {"type": "PLA", "color": [0, 0, 255]})
        live.update(boxes_reported=False)
        self.assertNotIn("holder", sp.kobra_holds("10.0.0.5"))
        live.update(connected=False, boxes=self.BOX, boxes_reported=True)
        self.assertEqual(sp.kobra_holds("10.0.0.5")["boxes"], [])

    def test_stale_presence_does_not_override_or_supplement_a_live_mesh(self):
        self.legacy("kobracontrol", ts=time.time() - 1000,
                    printers=[{"host": "10.0.0.5", "connected": True, "boxes": self.BOX}])
        self.assertEqual(sp.kobra_holds("10.0.0.5")["boxes"], [])

    def test_unreadable_legacy_data_cannot_release_an_active_ipv6_printer(self):
        live = registry().entries["kobracontrol"]["printers"][0]
        live.update(host="[2001:db8::5]", boxes=self.BOX)
        self.assertIsNotNone(sp.kobra_holds("http://[2001:db8::5]:18910"))
        self.assertIsNone(sp.kobra_holds("http://[2001:db8::6]:18910"))
        with mock.patch.object(sp._mesh.Mesh, "_legacy_peer", side_effect=OSError("read failed")), \
                mock.patch.object(sp._core.log, "exception"):
            self.assertEqual(sp.kobra_holds("http://[2001:db8::5]:18910")["boxes"], self.BOX)


class OlderCompanionsThroughFiles(MeshCase):
    def test_ambiguous_spools_cannot_reach_either_stock_channel_or_win_use_first(self):
        self.start()
        self.legacy("kobracontrol")
        one = dict(SPOOLS[0], used_weight=10)
        spare = dict(one, id=8, remaining_weight=45)
        other = dict(one, id=9, archived=True)

        def publish(rows):
            with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(sp.clean_url(URL), 2)):
                self.assertTrue(sp.publish_stock(URL, rows))
            shared = registry().entries["spooler"]["caps"]["spool_source"]
            self.assertEqual(self.read("spooler", "stock.json")["spools"], shared["rows"])
            self.assertEqual(shared["count"], len(shared["rows"]))
            return [(r["id"], r["remaining"], r["use_first"]) for r in shared["rows"]]

        for sid in (7, "7", 7.0):
            conflict = dict(one, id=sid, remaining_weight=11, used_weight=0)
            for rows in ([one, spare, conflict], [conflict, one, spare], [one, spare, conflict, conflict]):
                with self.subTest(sid=repr(sid), order=[r["remaining_weight"] for r in rows]):
                    self.assertEqual(publish(rows), [(8, 45, False)])
        with mock.patch.object(sp._peers, "STOCK_ROWS", 2):
            self.assertEqual(publish([one, spare, one]), [(8, 45, False)])
        self.assertEqual(publish([dict(one, archived=True), one, other, spare]), [(7, 500, True), (8, 45, False)])

    def test_an_older_u1_that_asks_gets_stock_json(self):
        self.start()
        self.legacy("u1control")
        self.assertEqual(sp.peer_context(), {"peers": {"u1control": True}})
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(sp.clean_url(URL), 2)):
            self.assertTrue(sp.publish_stock(URL, SPOOLS))
        stock, presence = self.read("spooler", "stock.json"), self.read("spooler", "presence.json")
        self.assertEqual((stock["session"], stock["request"], stock["spools"][0]["id"]), (presence["session"], 3, 7))
        self.assertEqual((presence["provides"], presence["state"], presence["plugin"]), ({"stock": 1}, "active", "spooler"))

    def test_an_older_kobra_printer_is_still_held(self):
        self.legacy("kobracontrol", wants=False, printers=[{"host": "10.0.0.5", "connected": True, "boxes": [1]}])
        self.assertEqual(sp.kobra_holds("10.0.0.5")["boxes"], [1])


class TwoWindows(MeshCase):
    """A second OrcaSlicer window is another process on the same data folder."""

    def other_window(self, ts=None, state="active"):
        self.put("spooler", "presence.json", {"schema": "orca-plugin-presence", "version": 1, "plugin": "spooler",
                                              "session": "other", "pid": os.getpid() + 1, "started": 0,
                                              "ts": time.time() if ts is None else ts, "state": state,
                                              "provides": {"stock": 1}})

    def test_the_follower_never_overwrites_the_leaders_presence(self):
        """Before, each window rewrote presence.json every beat, so older readers saw it alternate between them."""
        self.other_window()
        self.start()
        for _ in range(3):
            sp.peer_tick()
        doc = self.read("spooler", "presence.json")
        self.assertEqual((doc["pid"], doc["session"]), (os.getpid() + 1, "other"))

    def test_the_follower_writes_no_stock_for_the_leaders_readers(self):
        self.other_window()
        self.start()
        self.legacy("u1control")
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(sp.clean_url(URL), 2)):
            self.assertFalse(sp.publish_stock(URL, SPOOLS))
        self.assertIsNone(self.read("spooler", "stock.json"))

    def test_the_follower_reads_spoolman_once_per_interval_not_every_beat(self):
        """SPL-039: stock_at moves after a read even when no stock.json was written."""
        self.other_window()
        self.start()
        self.legacy("u1control")
        with mock.patch.object(sp._spoolman_sync, "current_origin", return_value=(sp.clean_url(URL), 2)), \
                mock.patch.object(sp._core, "get_spools", return_value={"ok": True, "spools": SPOOLS}) as reads:
            for _ in range(4):
                sp.peer_tick()
        self.assertEqual(reads.call_count, 1)

    def test_the_follower_takes_over_once_the_leader_is_gone(self):
        self.other_window(ts=time.time() - 60)
        self.start()
        sp.peer_tick()
        self.assertEqual(self.read("spooler", "presence.json")["pid"], os.getpid())

    def test_closing_a_window_never_marks_the_others_presence_stopped(self):
        self.start()
        self.other_window()
        sp.stop_presence()
        doc = self.read("spooler", "presence.json")
        self.assertEqual((doc["pid"], doc["state"]), (os.getpid() + 1, "active"))

    def test_closing_the_leader_marks_its_own_presence_stopped(self):
        self.start()
        sp.stop_presence()
        doc = self.read("spooler", "presence.json")
        self.assertEqual((doc["pid"], doc["state"]), (os.getpid(), "stopped"))


if __name__ == "__main__":
    unittest.main()
