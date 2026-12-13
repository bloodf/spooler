"""Multi-printer leftovers (audit 2026-12-02): a printer removed mid-print leaves its run in Recent bookings as
Not booked, hosts that slug alike get distinct ids, printers get distinct names, history keeps the printer's
id, and a Spoolman failure shows a sentence, never Python's own text. No printer and no Spoolman is contacted."""

import socket
import threading
import unittest
from unittest import mock

from test_multi_printer import sp
from test_net_printers import SPOOLS

PLAN = [{"n": 1, "grams": 12.5, "preset": "P", "material": "PLA", "colour": "FF0000"}]


class RemovedMidPrintTest(unittest.TestCase):
    def setUp(self):
        self.store = {"prints": [], "active": {}, "last": {}, "done": []}
        self.notices = []
        for patch in (mock.patch.object(sp, "source", return_value="spoolman"),
                      mock.patch.object(sp, "usage_mode", return_value="auto"),
                      mock.patch.object(sp, "usage_load", return_value=self.store), mock.patch.object(sp, "usage_save"),
                      mock.patch.object(sp, "current_origin", return_value=("http://sm", 1)),
                      mock.patch.object(sp, "plate_spools", return_value=SPOOLS),
                      mock.patch.object(sp, "usage_book", side_effect=AssertionError("never booked by itself")),
                      mock.patch.object(sp, "push_notice", side_effect=lambda *a: self.notices.append(a)),
                      mock.patch.object(sp, "read_codes", return_value={}),
                      mock.patch.object(sp, "spawn", side_effect=lambda fn, *a, **k: fn(*a))):
            patch.start()
            self.addCleanup(patch.stop)

    def remove(self, pid, run, book_ok=True):
        self.store["active"][pid] = run
        link = {"ip": "http://k.example", "name": "Workshop", "kind": "moonraker"}
        thread = mock.Mock(is_alive=lambda: True)
        with mock.patch.dict(sp._local, {pid: {"link": link, "stop": threading.Event(), "thread": thread}}, clear=True), \
                mock.patch.object(sp, "printers_cfg", return_value=[]):
            with sp._live_lock:
                sp._live["printers"][pid] = {"name": "Workshop", "units": {}, "ext": {}, "time": 0.0, "book_ok": book_ok}
            sp._local_sync()
        self.assertNotIn(pid, sp._live["printers"])

    def run_of(self, pid, **extra):
        return {"id": f"{pid}-1", "plan": None, "file": None, "job": {"name": "cube", "file": "cube.gcode"},
                "name": "cube", "trays": [], "pct": 40, "late": False, **extra}

    def test_run_waits_in_recent_bookings_as_not_booked(self):
        self.remove("auto-k", self.run_of("auto-k", plan=PLAN))
        self.assertEqual(self.store["active"], {})
        entry = self.store["prints"][0]
        self.assertEqual((entry["state"], entry["late"], entry["result"]), ("pending", True, "unknown"))
        self.assertEqual((entry["printer"], entry["printer_id"]), ("Workshop", "auto-k"))
        self.assertEqual(self.notices, [])

    def test_no_filament_data_says_so(self):
        self.remove("auto-k", self.run_of("auto-k"))
        self.assertEqual(self.store["active"], {})
        self.assertEqual(self.store["prints"], [])
        self.assertEqual(len(self.notices), 1)
        self.assertIn("Workshop", self.notices[0][1])

    def test_a_print_booked_by_another_tool_is_not_offered(self):
        self.remove("auto-k", self.run_of("auto-k", plan=PLAN), book_ok=False)
        self.assertEqual((self.store["active"], self.store["prints"], self.notices), ({}, [], []))

    def test_an_edited_printer_keeps_its_run(self):
        self.store["active"]["auto-k"] = self.run_of("auto-k", plan=PLAN)
        link = {"ip": "http://k.example", "name": "Workshop", "kind": "moonraker"}
        cfg = [{"id": "auto-k", "kind": "moonraker", "ip": "http://k2.example", "name": "Workshop"}]
        with mock.patch.dict(sp._local, {"auto-k": {"link": link, "stop": threading.Event(),
                                                    "thread": mock.Mock(is_alive=lambda: True)}}, clear=True), \
                mock.patch.object(sp, "printers_cfg", return_value=cfg), \
                mock.patch.object(sp.threading, "Thread", return_value=mock.Mock()):
            sp._local_sync()
        self.assertIn("auto-k", self.store["active"])
        self.assertEqual(self.store["prints"], [])


class AutoIdTest(unittest.TestCase):
    def ids(self, hosts):
        snapshot = {"printers": [{"label": "Klipper", "hosts": hosts}]}
        with mock.patch.object(sp, "printer_names", return_value={}):
            return [p["id"] for p in sp.auto_printers(snapshot)]

    def test_single_host_keeps_its_id(self):
        self.assertEqual(self.ids(["http://printer-name.long.domain:7125"]), ["auto-printer-name-long-domain"])

    def test_hosts_that_slug_alike_get_distinct_stable_ids(self):
        hosts = ["http://printer-name.long.domain:7125", "http://printer-name.long.domain:7126", "http://a.b", "http://a-b"]
        ids = self.ids(hosts)
        self.assertEqual(len(set(ids)), 4)
        self.assertEqual(ids[0], "auto-printer-name-long-domain")   # the first in address order keeps the plain id
        self.assertEqual(ids[3], "auto-a-b")   # "http://a-b" sorts before "http://a.b"
        self.assertEqual(ids, self.ids(hosts))
        self.assertEqual(dict(zip(hosts, ids)), dict(zip(hosts[::-1], self.ids(hosts[::-1]))))   # any preset order (SPL-059)
        self.assertTrue(all(i.startswith("auto-") and len(i) <= 32 for i in ids))


class NetPrinterTakesThePresetAddress(unittest.TestCase):
    """SPL-014: an OctoPrint printer added for a preset's address replaces the card found from that preset."""

    def test_the_preset_card_goes(self):
        auto = [{"id": "auto-pi", "name": "Pi", "ip": "http://octopi.local", "kind": "moonraker", "auto": True, "units": []},
                {"id": "auto-v", "name": "Voron", "ip": "http://voron.local:7125", "kind": "moonraker", "auto": True, "units": []}]
        saved = {"printers": {"spoolman": [{"id": "p1", "name": "Octo", "type": "octoprint", "ip": "OctoPi.local", "units": []}]}}
        with mock.patch.object(sp._moonraker, "_auto_printers", auto), mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(sp._printers._core, "get_settings", return_value=saved):
            self.assertEqual([p["id"] for p in sp.printers_cfg()], ["p1", "auto-v"])


class UniqueNameTest(unittest.TestCase):
    def test_repeated_names_get_the_first_free_number(self):
        names = [p["name"] for p in sp.unique_names([{"name": n} for n in ("Prusa MK4", "Printer", "prusa mk4", "Printer 2", "Printer")])]
        self.assertEqual(names, ["Prusa MK4", "Printer", "prusa mk4 2", "Printer 2", "Printer 3"])

    def test_history_keeps_the_printer_id(self):
        written = []
        with mock.patch.object(sp, "hist_load", return_value=[]), \
                mock.patch.object(sp, "_write_json", side_effect=lambda path, data, **kw: written.append(data)):
            sp.hist_note({"id": "r1", "printer": "Prusa MK4 2", "printer_id": "p2", "name": "cube", "result": "finished",
                          "rows": [{"spool": 5, "grams": 3.0, "state": "booked", "label": "PLA", "colour": "FF0000"}]}, {})
        self.assertEqual(written[0][0]["printer_id"], "p2")


class SpoolmanErrorTest(unittest.TestCase):
    def test_no_raw_python_text(self):
        with mock.patch.dict(sp.get_settings(), {"spoolman_url": "http://sm:7912"}):
            for exc in (TimeoutError("The read operation timed out"), socket.timeout("timed out"),
                        ConnectionResetError(54, "Connection reset by peer"), ValueError("Expecting value: line 1")):
                text = sp._spoolman_error(exc)
                self.assertNotIn("Errno", text)
                self.assertNotIn("Expecting", text)
                self.assertNotIn("operation timed out", text)
        self.assertEqual(sp._spoolman_error(ValueError("x")), "Spoolman didn't answer as expected.")
        self.assertEqual(sp._spoolman_error(RuntimeError("Spoolman is not the spool source.")), "Spoolman is not the spool source.")


if __name__ == "__main__":
    unittest.main()
