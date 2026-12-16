"""Presence and stock files for u1control: Spooler says it runs, and publishes its stock only while
u1control runs in this OrcaSlicer and its tab shows the stock. Read-only towards Spoolman."""

import json
import os
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import join_mesh, load

sp, orca = load()

SPOOLS = [
    {"id": 7, "archived": False, "remaining_weight": 500.0, "initial_weight": 1000.0, "location": "Shelf A",
     "first_used": "2026-01-01T00:00:00",
     "filament": {"id": 70, "name": "Matte Black", "material": "PLA", "color_hex": "111111", "vendor": {"name": "Acme"}}},
    {"id": 8, "archived": False, "remaining_weight": 40.0, "initial_weight": 1000.0, "location": "Snapmaker U1 T2",
     "filament": {"id": 70, "name": "Matte Black", "material": "PLA", "color_hex": "111111", "vendor": {"name": "Acme"}}},
    {"id": 9, "archived": True, "remaining_weight": 0, "filament": {"id": 71, "name": "Old"}},
]


class PeerCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        settings = {"spool_source": "spoolman", "spoolman_url": "http://alice:secret@Box:7912/", "low_stock_grams": 100}
        for patch in (mock.patch.object(sp, "_orca_data_dir", lambda: self.root),
                      mock.patch.object(sp, "get_settings", lambda: settings)):
            patch.start()
            self.addCleanup(patch.stop)
        self.settings = settings
        self.requests = []

        def spoolman(base, path, method="GET", body=None):
            self.requests.append((method, path))
            return [dict(s) for s in SPOOLS] if path.startswith("spool") else {"version": "0.26.0"}
        patch = mock.patch.object(sp, "_spoolman_open", spoolman)
        patch.start()
        self.addCleanup(patch.stop)
        sp._peer.update(started=time.time(), seq=0, stock_at=0.0, served=None)
        self.addCleanup(sp._peer.update, session="", users=0, thread=None, stop=None)
        self.addCleanup(join_mesh(sp, self.root))

    def u1control(self, ts=None, state="active", pid=None, until=None, request=0):
        now = time.time()
        doc = {"schema": "orca-plugin-presence", "version": 1, "plugin": "u1control", "session": "u1s",
               "pid": os.getpid() if pid is None else pid, "ts": now if ts is None else ts, "state": state,
               "wants": {"stock_until": now + 10 if until is None else until, "stock_request": request}}
        folder = self.root / "u1control"
        folder.mkdir(exist_ok=True)
        (folder / "presence.json").write_text(json.dumps(doc), encoding="utf-8")

    def stock(self):
        path = self.root / "spooler" / "stock.json"
        return json.loads(path.read_text(encoding="utf-8")) if path.exists() else None

    def presence(self):
        return json.loads((self.root / "spooler" / "presence.json").read_text(encoding="utf-8"))


class PresenceTest(PeerCase):
    def test_presence_names_spooler_without_credentials(self):
        self.assertTrue(sp.publish_presence())
        doc = self.presence()
        self.assertEqual((doc["plugin"], doc["state"], doc["pid"], doc["session"], doc["provides"]),
                         ("spooler", "active", os.getpid(), "sess1", {"stock": 1}))
        self.assertEqual(doc["spoolman"], {"source": "spoolman", "origin": "http://box:7912"})
        self.assertNotIn("secret", json.dumps(doc))

    def test_public_url(self):
        self.assertEqual(sp.public_url("https://u:p@[::1]:7912/x/"), "https://[::1]:7912/x")
        self.assertEqual(sp.public_url("http://box"), "http://box")

    def test_start_and_stop_count_capabilities_and_say_stopped(self):
        sp._peer["mesh"].leave()
        sp._peer.update(session="", users=0, mesh=None)
        with mock.patch.object(sp, "PEER_BEAT", 0.05):
            sp.start_presence()
            sp.start_presence()
            first = self.presence()
            self.assertEqual(first["state"], "active")
            sp.stop_presence()
            self.assertEqual(self.presence()["state"], "active")     # another capability still loaded
            sp.stop_presence()
        last = self.presence()
        self.assertEqual((last["state"], last["session"]), ("stopped", first["session"]))
        sp.start_presence()                                           # a reload is a new session
        self.addCleanup(sp.stop_presence)
        self.assertNotEqual(self.presence()["session"], first["session"])

    def test_alive_only_for_fresh_active_file_of_this_process(self):
        now = time.time()
        good = {"schema": "orca-plugin-presence", "version": 1, "plugin": "u1control", "session": "x",
                "pid": os.getpid(), "ts": now, "state": "active"}
        self.assertTrue(sp.peer_alive(good, "u1control", now))
        for bad in ({**good, "pid": os.getpid() + 1}, {**good, "state": "stopped"}, {**good, "ts": now - 60},
                    {**good, "ts": now + 60}, {**good, "version": 2}, {**good, "session": ""}, {**good, "plugin": "x"},
                    {**good, "ts": True}, None, []):
            self.assertFalse(sp.peer_alive(bad, "u1control", now), bad)


class StockTest(PeerCase):
    def test_no_stock_file_without_a_running_u1control_that_asks(self):
        for setup in (lambda: None, lambda: self.u1control(pid=os.getpid() + 1), lambda: self.u1control(state="stopped"),
                      lambda: self.u1control(ts=time.time() - 120), lambda: self.u1control(until=time.time() - 1)):
            setup()
            sp.peer_tick()
            self.assertIsNone(self.stock())
        self.assertEqual(self.requests, [])

    def test_shown_stock_is_published_read_only(self):
        self.u1control(request=3)
        sp.peer_tick()
        doc = self.stock()
        self.assertEqual((doc["schema"], doc["version"], doc["session"], doc["request"]), ("spooler-stock", 1, "sess1", 3))
        self.assertEqual(doc["origin"]["url"], "http://box:7912")
        self.assertEqual(doc["origin"]["gen"], sp.current_origin()[1])
        self.assertEqual([r["id"] for r in doc["spools"]], [7, 8])           # archived left out
        r7, r8 = doc["spools"]
        self.assertEqual((r7["filament_id"], r7["vendor"], r7["colour"], r7["low"], r7["location"]), (70, "Acme", "111111", False, "Shelf A"))
        self.assertEqual((r8["low"], r8["u1_bound"]), (True, True))
        self.assertTrue(r7["use_first"] or r8["use_first"])
        self.assertEqual({m for m, _ in self.requests}, {"GET"})               # nothing written to Spoolman
        self.assertNotIn("secret", json.dumps(doc))

    def test_stock_row_full_weight_falls_back_to_the_filament(self):
        # U1 Control draws each spool's fill from remaining / full: the spool's initial weight, else the filament's.
        def row(spool):
            return sp.stock_row(spool, 100, {})
        self.assertEqual(row({"id": 1, "remaining_weight": 300, "initial_weight": 750, "filament": {"weight": 1000}})["initial"], 750)
        self.assertEqual(row({"id": 1, "remaining_weight": 300, "filament": {"weight": 1000}})["initial"], 1000)
        self.assertIsNone(row({"id": 1, "remaining_weight": 300, "filament": {}})["initial"])

    def test_refresh_follows_requests_and_otherwise_waits(self):
        self.u1control(request=1)
        sp.peer_tick()
        sp.peer_tick()
        self.assertEqual(len(self.requests), 1)                                # not before STOCK_EVERY
        self.u1control(request=2)
        sp.peer_tick()
        self.assertEqual((len(self.requests), self.stock()["request"]), (2, 2))

    def test_page_reads_publish_while_u1control_asks(self):
        with sp.pinned_origin() as origin:
            sp.get_spools(origin[0])                  # Spooler's own refresh, nobody asking
        self.assertIsNone(self.stock())
        self.u1control()
        with sp.pinned_origin() as origin:
            sp.get_spools(origin[0])
        self.assertEqual(len(self.stock()["spools"]), 2)

    def test_read_from_a_source_the_settings_left_is_not_published(self):
        self.u1control()
        old = sp.current_origin()[0]
        self.settings["spoolman_url"] = "http://other:7912"
        self.assertFalse(sp.publish_stock(old, SPOOLS))
        self.assertIsNone(self.stock())

    def test_spoolman_error_is_published_as_such(self):
        self.u1control()
        with mock.patch.object(sp, "_spoolman_open", side_effect=OSError("refused")):
            sp.peer_tick()
        doc = self.stock()
        self.assertEqual(doc["spools"], [])
        self.assertEqual(doc["error"], "Spooler couldn't reach Spoolman at http://Box:7912.")   # a sentence, not the system's error

    def test_bambu_source_says_there_is_no_spoolman_stock(self):
        self.settings["spool_source"] = "bambu"
        self.u1control()
        sp.peer_tick()
        doc = self.stock()
        self.assertEqual((doc["origin"]["source"], doc["spools"]), ("bambu", []))
        self.assertEqual(self.requests, [])
        self.assertEqual(self.presence()["spoolman"], {"source": "bambu", "origin": ""})

    def test_tick_never_raises(self):
        with mock.patch.object(sp, "publish_presence", side_effect=RuntimeError("boom")):
            sp.peer_tick()


if __name__ == "__main__":
    unittest.main()


class PeerHintTest(PeerCase):
    """The page's hint about U1 Control: only a running, fresh U1 Control in this process counts."""

    def test_hint_follows_u1control_presence(self):
        self.assertEqual(sp.peer_context(), {"peers": {"u1control": False}})          # not installed / never ran
        self.u1control()
        self.assertEqual(sp.peer_context(), {"peers": {"u1control": True}})
        self.u1control(state="stopped")
        self.assertFalse(sp.peer_context()["peers"]["u1control"])
        self.u1control(pid=os.getpid() + 1)                                          # another OrcaSlicer
        self.assertFalse(sp.peer_context()["peers"]["u1control"])
        self.u1control(ts=time.time() - 120)                                          # stopped answering
        self.assertFalse(sp.peer_context()["peers"]["u1control"])

    def test_hint_reads_files_only(self):
        self.u1control()
        self.requests.clear()
        sp.peer_context()
        self.assertEqual(self.requests, [])   # no Spoolman call, and nothing sent anywhere

    def test_message_extras_code_failed_reads(self):
        self.assertEqual(sp.spools_message_extras({"ok": False, "error": "x"})["error_code"], "read_failed")
        self.assertNotIn("error_code", sp.spools_message_extras({"ok": True, "spools": []}))
        self.assertEqual(sp.spools_message_extras({"ok": False, "error_code": "other"}).get("error_code"), None)


class KobraControlStockTest(PeerCase):
    """kobracontrol (Anycubic Kobra X) speaks the same presence and stock contract as u1control; one
    stock.json serves both."""

    def kobracontrol(self, ts=None, state="active", pid=None, until=None, request=0):
        now = time.time()
        doc = {"schema": "orca-plugin-presence", "version": 1, "plugin": "kobracontrol", "session": "kxs",
               "pid": os.getpid() if pid is None else pid, "ts": now if ts is None else ts, "state": state,
               "wants": {"stock_until": now + 10 if until is None else until, "stock_request": request}}
        folder = self.root / "kobracontrol"
        folder.mkdir(exist_ok=True)
        (folder / "presence.json").write_text(json.dumps(doc), encoding="utf-8")

    def test_running_kobracontrol_that_asks_gets_the_stock(self):
        self.kobracontrol(request=4)
        sp.peer_tick()
        doc = self.stock()
        self.assertEqual((doc["schema"], doc["session"], doc["request"]), ("spooler-stock", "sess1", 4))
        self.assertEqual([r["id"] for r in doc["spools"]], [7, 8])
        self.assertEqual({m for m, _ in self.requests}, {"GET"})

    def test_dead_or_stale_kobracontrol_is_ignored(self):
        for setup in (lambda: self.kobracontrol(pid=os.getpid() + 1), lambda: self.kobracontrol(state="stopped"),
                      lambda: self.kobracontrol(ts=time.time() - 120), lambda: self.kobracontrol(until=time.time() - 1)):
            setup()
            sp.peer_tick()
            self.assertIsNone(self.stock())
        self.assertEqual(self.requests, [])

    def test_both_peers_share_one_stock_file(self):
        self.u1control(request=1)
        self.kobracontrol(request=5)
        sp.peer_tick()
        self.assertEqual((len(self.requests), self.stock()["request"]), (1, 1))   # u1control's request, as before
        sp.peer_tick()
        self.assertEqual(len(self.requests), 1)                                   # not before STOCK_EVERY
        self.kobracontrol(request=6)                                              # Refresh on the Kobra tab
        sp.peer_tick()
        self.assertEqual(len(self.requests), 2)
        self.u1control(state="stopped")                                           # still served for kobracontrol
        sp.peer_tick()
        self.assertEqual((len(self.requests), self.stock()["request"]), (3, 6))
        self.assertEqual(sorted(p.name for p in (self.root / "spooler").iterdir() if not p.name.startswith(".")), ["presence.json", "stock.json"])

    def test_kobra_slot_location_is_not_a_u1_binding(self):
        self.assertFalse(sp.u1_bound("Anycubic Kobra X S1"))
        self.assertFalse(sp.stock_row({"id": 1, "location": "Anycubic Kobra X S2"}, 0, {})["u1_bound"])



class SpoolsMessageTest(PeerCase):
    def test_no_url_message_has_a_code_and_the_peer_hint_in_both_hosts(self):
        self.settings["spoolman_url"] = ""
        self.u1control()
        posted = []
        window = sp.SpoolerWindow()
        window._panel = mock.Mock(is_open=lambda: True, post=posted.append)
        page = sp.SpoolerPage()
        with mock.patch.object(sp, "ws_sync", lambda post: None), mock.patch.object(sp, "source", lambda: "spoolman"):
            window._push_data()
            page._push_data()
        msgs = [m for m in posted + page.posted if m.get("type") == "spools"]
        self.assertEqual(len(msgs), 2)
        for m in msgs:
            self.assertEqual((m["ok"], m["error_code"], m["peers"]), (False, "no_url", {"u1control": True}))
        self.assertEqual(self.requests, [])


class RefreshRecoversTest(PeerCase):
    def test_a_failed_read_does_not_stop_later_refreshes(self):
        self.settings["spoolman_url"] = "http://spoolman.test:7912"
        posted = []
        window = sp.SpoolerWindow()
        window._panel = mock.Mock(is_open=lambda: True, post=posted.append)
        page = sp.SpoolerPage()
        boom = mock.Mock(side_effect=RuntimeError("Spoolman said 500"))

        def sync(fn, *a, **k):
            fn(*a)
            return mock.Mock()
        with mock.patch.object(sp, "ws_sync", lambda post: None), mock.patch.object(sp, "source", lambda: "spoolman"), \
             mock.patch.object(sp, "refresh_snapshot", lambda: None), mock.patch.object(sp, "_local_sync", lambda: None), \
             mock.patch.object(sp, "fresh_spools", boom), mock.patch.object(sp, "spawn", sync), \
             self.assertLogs(sp.log, "ERROR"):
            for host in (window, page):
                host._push_data()
                host._push_data()
                self.assertFalse(host._refreshing)
        self.assertEqual(boom.call_count, 4)
        msgs = [m for m in posted + page.posted if m.get("type") == "spools"]
        # A sentence for the page; the error's own text is its detail (behind Details).
        self.assertTrue(all(m["ok"] is False and m["error"] == "Spooler couldn't read the answer." and "Spoolman said 500" in m["detail"] for m in msgs))

    def test_a_failure_before_the_read_starts_does_not_stop_later_refreshes(self):
        self.settings["spoolman_url"] = "http://spoolman.test:7912"
        window = sp.SpoolerWindow()
        window._panel = mock.Mock(is_open=lambda: True, post=lambda m: None)
        page = sp.SpoolerPage()
        with mock.patch.object(sp, "ws_sync", lambda post: None), mock.patch.object(sp, "source", lambda: "spoolman"), \
             mock.patch.object(sp, "refresh_snapshot", mock.Mock(side_effect=RuntimeError("printer gone"))):
            for host in (window, page):
                with self.assertRaises(RuntimeError):
                    host._push_data()
                self.assertFalse(host._refreshing, "the next refresh still runs")


class KobraPrintsTest(PeerCase):
    """Kobra Control's prints.json: each finished print is noted in Spooler's history once, never booked."""

    def setUp(self):
        super().setUp()
        for patch in (mock.patch.object(sp, "HISTORY_FILE", self.root / "history.json"),
                      mock.patch.object(sp, "spoolman_use", side_effect=AssertionError("booked")),
                      mock.patch.object(sp, "usage_book", side_effect=AssertionError("booked"))):
            patch.start()
            self.addCleanup(patch.stop)
        saved = dict(sp._spool_cache)
        self.addCleanup(sp._spool_cache.update, saved)
        sp._peer["prints"] = None
        self.addCleanup(sp._peer.update, prints=None)

    def write_prints(self, prints, mtime):
        path = self.root / "kobracontrol" / "prints.json"
        path.parent.mkdir(exist_ok=True)
        path.write_text(json.dumps({"schema": "kobracontrol-prints", "version": 1, "prints": prints}), encoding="utf-8")
        os.utime(path, (mtime, mtime))

    def record(self, rid, spoolman="http://box:7912"):
        return {"id": rid, "finished_at": 1_800_000_000.0, "file": "parts/cube.gcode", "printer": "Workshop",
                "model": "Kobra X", "spoolman": spoolman,
                "slots": [{"slot": 0, "grams": 12.34, "spool": 7}, {"slot": 1, "grams": 3.0, "spool": None}]}

    def history(self):
        return json.loads((self.root / "history.json").read_text(encoding="utf-8"))

    def test_each_print_is_noted_once_with_spoolers_labels(self):
        own = sp.current_origin()[0]
        sp._spool_cache.update(url="", spools=[])
        self.write_prints([self.record("a")], 1000)
        sp.note_kobra_prints()   # Spooler hasn't read its spools yet: waits, so labels and costs aren't lost
        self.assertFalse((self.root / "history.json").exists())
        sp._spool_cache.update(url=own, spools=[dict(s) for s in SPOOLS])
        sp.note_kobra_prints()
        self.write_prints([self.record("a"), self.record("b", spoolman="http://other:7912")], 2000)
        sp.note_kobra_prints()
        sp.note_kobra_prints()
        hist = self.history()
        self.assertEqual([e["id"] for e in hist], ["kobra-a", "kobra-b"])
        a, b = hist
        # Kept without Spoolman's user name and password (Neon #9)
        self.assertEqual((a["name"], a["printer"], a["result"], a["origin"]), ("cube.gcode", "Workshop", "finished", "http://box:7912"))
        self.assertEqual([(r["spool"], r["grams"], r["label"]) for r in a["rows"]], [(7, 12.34, "Acme Matte Black")])
        self.assertEqual(b["origin"], "http://other:7912")   # another Spoolman: kept apart, not labelled from this one
        self.assertEqual([e["id"] for e in sp.hist_here(hist)], ["kobra-a"])
        self.assertEqual(self.requests, [])   # nothing asked of Spoolman

    def test_an_address_spelled_differently_is_still_spoolers_own(self):
        """SPL-044: Kobra Control drops a default port and adds http://; a long address is not cut before comparing."""
        for own, written in (("http://Box:80", "http://box"), ("box:7912", "http://box:7912"),
                             ("http://box:7912/" + "p" * 90, "http://box:7912/" + "p" * 90)):
            self.assertTrue(sp._peers.same_origin(own, written), (own, written))
            self.assertEqual(sp.kobra_entry(self.record("a", spoolman=written))["origin"], written)
        self.assertFalse(sp._peers.same_origin("http://box:7912", "http://box:7913"))
        self.assertFalse(sp._peers.same_origin("", ""))

    def test_a_backlog_is_read_and_written_once(self):
        """SPL-043: 200 prints, half without a linked spool: one history read and one write; no read again for the
        ones without rows when the file changes."""
        own = sp.current_origin()[0]
        sp._spool_cache.update(url=own, spools=[dict(s) for s in SPOOLS])
        prints = [{**self.record(f"p{i}"), "slots": [{"slot": 0, "grams": 1.0, "spool": 7 if i % 2 else None}]}
                  for i in range(200)]
        self.write_prints(prints, 1000)
        real_raw, real_write = sp._stats.hist_raw, sp._filament_profiles._write_json
        with mock.patch.object(sp._stats, "hist_raw", side_effect=real_raw) as reads, \
                mock.patch.object(sp._filament_profiles, "_write_json", side_effect=real_write) as writes:
            sp.note_kobra_prints()
            self.assertEqual((reads.call_count, len([c for c in writes.call_args_list if c.args[0] == sp.HISTORY_FILE])), (2, 1))
            self.write_prints(prints, 2000)
            writes.reset_mock()
            sp.note_kobra_prints()
            self.assertEqual(len([c for c in writes.call_args_list if c.args[0] == sp.HISTORY_FILE]), 0)
        self.assertEqual(len(self.history()), 100)

    def test_the_heartbeat_never_waits_on_the_booking_lock(self):
        self.write_prints([self.record("a")], 1000)
        with mock.patch.object(sp._netprinters._usage_lock, "acquire", return_value=False) as acquire:
            sp.note_kobra_prints()
        acquire.assert_called_once_with(blocking=False)
        self.assertIsNone(sp._peer["prints"], "tried again on the next beat")

    def test_a_foreign_or_broken_file_is_ignored(self):
        path = self.root / "kobracontrol" / "prints.json"
        path.parent.mkdir()
        for n, text in enumerate(("{", json.dumps({"schema": "other", "version": 1, "prints": [self.record("a")]}),
                     json.dumps({"schema": "kobracontrol-prints", "version": 1,
                                 "prints": [{"id": "x"}, "y", {**self.record("z"), "slots": [{"spool": True, "grams": 1}]}]}))):
            path.write_text(text, encoding="utf-8")
            os.utime(path, (1000 + n, 1000 + n))
            sp.note_kobra_prints()
        self.assertFalse((self.root / "history.json").exists())
