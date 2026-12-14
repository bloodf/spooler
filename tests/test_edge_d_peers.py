"""Lane d: peers edges: presence files corrupt, from a newer version, stale or from the future; files that can't
be written; odd addresses; Kobra Control's prints file; the heartbeat's start and stop."""

import json
import os
import tempfile
import threading
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()


def presence(plugin="u1control", **over):
    doc = {"schema": "orca-plugin-presence", "version": 1, "plugin": plugin, "session": "s", "pid": os.getpid(),
           "ts": time.time(), "state": "active"}
    return {**doc, **over}


class Alive(unittest.TestCase):
    def test_newer_or_odd_presence_is_not_alive(self):
        now = time.time()
        for doc in (presence(version=2), presence(schema="other"), presence(ts=now - 60), presence(ts=now + 60),
                    presence(ts=True), presence(ts="1"), presence(session=""), presence(session=5),
                    presence(pid=os.getpid() + 1), presence(state="stopped"), [presence()], None):
            with self.subTest(doc=doc):
                self.assertFalse(sp.peer_alive(doc, "u1control", now))
        self.assertTrue(sp.peer_alive(presence(ts=now + 4), "u1control", now))   # a few seconds of clock skew


class Files(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        settings = {"spool_source": "spoolman", "spoolman_url": "http://pi:7912", "low_stock_grams": 100}
        for patch in (mock.patch.object(sp, "_orca_data_dir", lambda: self.root),
                      mock.patch.object(sp, "get_settings", lambda: settings)):
            patch.start()
            self.addCleanup(patch.stop)
        sp._peer.update(session="sess", seq=0, stock_at=0.0, served=None, prints=None)
        self.addCleanup(sp._peer.update, session="", users=0, thread=None, stop=None, prints=None)

    def put(self, plugin, name, text):
        folder = self.root / plugin
        folder.mkdir(exist_ok=True)
        (folder / name).write_text(text, encoding="utf-8")

    def test_corrupt_and_non_dict_presence(self):
        self.put("u1control", "presence.json", "{oops")
        self.assertIsNone(sp._read_peer("u1control"))
        self.put("u1control", "presence.json", "[1]")
        self.assertIsNone(sp._read_peer("u1control"))
        self.put("u1control", "presence.json", "\xff")
        self.assertIsNone(sp.peer_wants("u1control"))
        with mock.patch.object(sp, "_orca_data_dir", lambda: None):
            self.assertIsNone(sp._read_peer("u1control"))

    def test_wants_with_odd_values(self):
        for wants in ({"stock_until": True}, {"stock_until": "9e99"}, {"stock_until": time.time() - 1}, "x"):
            with self.subTest(wants=wants):
                self.put("u1control", "presence.json", json.dumps(presence(wants=wants)))
                self.assertIsNone(sp.peer_wants("u1control"))
        self.put("u1control", "presence.json", json.dumps(presence(wants={"stock_until": time.time() + 9, "stock_request": True})))
        self.assertEqual(sp.peer_wants("u1control"), {"request": 0})

    def test_peer_context_never_raises(self):
        with mock.patch.object(sp, "_read_peer", side_effect=RuntimeError("x")):
            self.assertEqual(sp.peer_context(), {"peers": {"u1control": False}})

    def test_writes_that_fail_are_logged(self):
        with mock.patch.object(sp, "_write_json", side_effect=PermissionError("denied")):
            sp.mark_keep_slots(True, "U1")
            self.assertFalse(sp.publish_presence())
            sp.publish_profiles({}, [])
            with mock.patch.object(sp, "stock_wants", return_value={"request": 1, "requests": {}}), \
                    mock.patch.object(sp, "current_origin", return_value=("http://pi:7912", 1)):
                self.assertFalse(sp.publish_stock("http://pi:7912", []))
            with mock.patch.object(sp, "current_origin", return_value=("", 1)):
                sp.refresh_stock({"request": 1, "requests": {}})
        self.assertGreater(sp._peer["stock_at"], 0)

    def test_refresh_stock_without_a_data_folder(self):
        with mock.patch.object(sp, "current_origin", return_value=(sp.BAMBU_KEY, 1)), \
                mock.patch.object(sp, "_write_json") as write, mock.patch.object(sp, "_orca_data_dir", lambda: None):
            sp.refresh_stock({"request": 1, "requests": {}})
        write.assert_not_called()

    def test_newer_kobra_prints_file_ignored_until_it_changes(self):
        self.put("kobracontrol", "prints.json", json.dumps({"schema": "kobracontrol-prints", "version": 2, "prints": []}))
        with mock.patch.object(sp, "hist_note") as note:
            sp.note_kobra_prints()
        note.assert_not_called()
        self.assertIsNotNone(sp._peer["prints"])

    def test_corrupt_kobra_prints_retried(self):
        self.put("kobracontrol", "prints.json", "{")
        sp.note_kobra_prints()
        self.assertIsNone(sp._peer["prints"])
        with mock.patch.object(sp, "_orca_data_dir", lambda: None):
            sp.note_kobra_prints()

    def test_kobra_print_history_unwritable_is_retried(self):
        rec = {"id": "k1", "finished_at": time.time(), "file": "/a/b.gcode", "spoolman": "http://elsewhere",
               "slots": [{"slot": 0, "grams": 3.21, "spool": 4}, {"spool": True, "grams": 1}, {"spool": 5, "grams": float("nan")}]}
        self.put("kobracontrol", "prints.json", json.dumps({"schema": "kobracontrol-prints", "version": 1, "prints": [rec, "junk"]}))
        with mock.patch.object(sp._stats, "hist_note_many", side_effect=OSError("disk full")), mock.patch.object(sp._stats, "hist_raw", return_value=[]), \
                mock.patch.object(sp, "current_origin", return_value=("http://pi:7912", 1)):
            sp.note_kobra_prints()
        self.assertIsNone(sp._peer["prints"])

    def test_kobra_entry_rejects(self):
        for rec in ({"id": "", "finished_at": 5}, {"id": "a", "finished_at": 1e13}, {"id": "a", "finished_at": 0},
                    {"id": "a", "finished_at": True}, "x"):
            with self.subTest(rec=rec):
                self.assertIsNone(sp.kobra_entry(rec))
        entry = sp.kobra_entry({"id": "a", "finished_at": 5, "model": "  Kobra  3 ", "file": 5})
        self.assertEqual((entry["printer"], entry["name"], entry["rows"]), ("Kobra 3", "", []))


class Addresses(unittest.TestCase):
    def test_public_url(self):
        self.assertEqual(sp.public_url("http://u:p@[fe80::1]:7912/x/"), "http://[fe80::1]:7912/x")
        self.assertEqual(sp.public_url("http://[::1"), "")
        self.assertEqual(sp.public_url("http://pi:port"), "")
        self.assertEqual(sp.public_url("pi"), "pi")

    def test_hostname(self):
        self.assertEqual(sp._hostname(" http://[::1"), "")
        self.assertEqual(sp._hostname(5), "")
        self.assertEqual(sp._hostname("10.0.0.5:7125"), "10.0.0.5:7125")
        self.assertEqual(sp._hostname("HTTP://Box.local/"), "box.local")

    def test_same_host(self):
        """SPL-136: the port counts when both addresses name one; a side without a port matches any."""
        key = sp._hostname
        self.assertFalse(sp.same_host(key("http://192.0.2.7:7125"), key("192.0.2.7:7126")))
        self.assertTrue(sp.same_host(key("http://192.0.2.7:7125"), key("192.0.2.7:7125")))
        self.assertTrue(sp.same_host(key("10.0.0.5"), key("http://10.0.0.5:18910")))   # Kobra Control types no port
        self.assertFalse(sp.same_host(key("10.0.0.5"), key("10.0.0.6")))
        self.assertFalse(sp.same_host("", key("10.0.0.5")))

    def test_kobra_holds_odd_files(self):
        for doc in (None, presence("kobracontrol", printers="x"), presence("kobracontrol", printers=["x", {"host": "10.0.0.9"}])):
            with self.subTest(doc=doc), mock.patch.object(sp, "_read_peer", return_value=doc):
                self.assertIsNone(sp.kobra_holds("10.0.0.5"))
        held = presence("kobracontrol", printers=[{"host": "http://10.0.0.5", "connected": "yes", "boxes": [1] * 40}])
        with mock.patch.object(sp, "_read_peer", return_value=held):
            self.assertEqual(sp.kobra_holds("10.0.0.5"), {"connected": False, "device": "", "boxes": []})
        self.assertIsNone(sp.kobra_holds(""))

    def test_peer_locations_bounds(self):
        doc = presence(locations=[{"host": "h" * 300, "name": "x"}, {"host": "10.0.0.1", "name": 5}, "x",
                                  {"host": "10.0.0.2", "name": "  My   U1 "}, {"host": "", "name": "x"}])
        self.assertEqual(sp.peer_locations(doc, "u1control"), [("10.0.0.2", "My U1")])
        self.assertEqual(sp.peer_locations(presence(locations="x"), "u1control"), [])


class Heartbeat(unittest.TestCase):
    def tearDown(self):
        sp._peer.update(session="", users=0, thread=None, stop=None)

    def test_two_loads_one_thread_stops_with_the_last(self):
        with mock.patch.object(sp, "publish_presence"), mock.patch.object(sp, "PEER_BEAT", 60.0):
            sp.start_presence()
            thread = sp._peer["thread"]
            sp.start_presence()
            self.assertIs(sp._peer["thread"], thread)
            sp.stop_presence()
            self.assertTrue(thread.is_alive())
            sp.stop_presence()
            thread.join(2)
            self.assertFalse(thread.is_alive())
            sp.stop_presence()   # one more unload than loads: nothing below zero
        self.assertEqual(sp._peer["users"], 0)
        self.assertIsNone(sp._peer["mesh"], "the last unload leaves the mesh (and marks its presence stopped)")

    def test_stop_from_the_heartbeat_thread_does_not_join_itself(self):
        stop = threading.Event()
        sp._peer.update(users=1, thread=threading.current_thread(), stop=stop)
        with mock.patch.object(sp, "publish_presence"):
            sp.stop_presence()
        self.assertTrue(stop.is_set())

    def test_tick_never_raises(self):
        with mock.patch.object(sp, "publish_presence", side_effect=RuntimeError("x")):
            sp.peer_tick()


class Sync(unittest.TestCase):
    def test_profile_sync_without_snapshot_or_data_folder(self):
        self.assertEqual(sp.profile_sync([], None), dict(sp._profiles))
        with mock.patch.object(sp, "_orca_data_dir", lambda: None), mock.patch.object(sp, "profile_files", return_value=({}, {})), \
                mock.patch.dict(sp._profiles, {"failed": ("", 0.0)}):
            state = sp.profile_sync([], {"printers": []})
            self.assertIn("data folder", state["error"])
            again = sp.profile_sync([], {"printers": []})   # same digest, backing off
            self.assertEqual(again["error"], state["error"])

    def test_fresh_spools_gives_up_when_the_source_keeps_changing(self):
        with mock.patch.object(sp, "load_spools_synced", return_value={"ok": True, "spools": []}), \
                mock.patch.object(sp, "origin_live", return_value=False):
            self.assertFalse(sp.fresh_spools(None)["ok"])

    def test_preset_sync_needs_presets(self):
        posted = []
        with mock.patch.object(sp, "source", return_value="spoolman"), mock.patch.object(sp, "refresh_snapshot", return_value=None):
            sp.start_preset_sync(posted.append)
        self.assertFalse(posted[0]["ok"])


if __name__ == "__main__":
    unittest.main()
