"""One print booked twice in Spoolman (Orca Cloud report). Two OrcaSlicer windows each run Spooler, and each keeps
its own live link to the printer. Both saw the print start, each made a run of its own (ids from the second each
saw it), and both booked it when it ended: usage.json's "done" list only stops a run id seen twice. A print is now
one run, whichever window sees it first, and is booked once."""
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()

SPOOLS = [{"id": 5, "remaining_weight": 800, "filament": {"id": 1, "name": "PLA Red", "material": "PLA",
                                                         "color_hex": "FF0000", "vendor": {"name": "Acme"}}}]
ITEMS = [{"n": 1, "grams": 12.5, "preset": "", "material": "PLA", "colour": "FF0000"}]


def window(dev_id: str) -> dict:
    """One OrcaSlicer window's live state for the printer, its link up while the printer is idle."""
    return {"name": "X1C", "link": dev_id, "units": {}, "ext": {},
            "job": {"gcode_state": "IDLE", "mc_percent": 0, "subtask_name": "", "gcode_file": ""}}


class DoubleBookingTest(unittest.TestCase):
    DEV = "p-x1c"

    def setUp(self):
        sp.usage_save({"prints": [], "active": {}, "last": {}, "done": []})
        self.booked = []
        for patcher in (mock.patch.object(sp, "source", return_value="spoolman"),
                        mock.patch.object(sp, "usage_mode", return_value="auto"),
                        mock.patch.object(sp, "current_origin", return_value=("http://sm", 1)),
                        mock.patch.object(sp, "plate_spools", return_value=SPOOLS),
                        mock.patch.object(sp, "_link_kind", return_value="bambu"),
                        mock.patch.object(sp, "take_plan", return_value=None),
                        mock.patch.object(sp._filament_profiles, "spawn"),   # no job-file fetch thread
                        mock.patch.object(sp, "usage_book", side_effect=lambda run_id, chosen: self.booked.append(run_id) or "")):
            patcher.start()
            self.addCleanup(patcher.stop)

    def step(self, dev_id: str, state: dict, job: dict, now: float) -> list:
        """One poll in one window: the printer's report, then what Spooler does with the events."""
        state["job"] = dict(state["job"], **job)
        with mock.patch.object(sp.time, "time", return_value=now):
            events = sp.usage_track(dev_id, state, True)
            for kind, dev, data in events:
                if kind == "end":
                    sp.usage_finish(dict(data, file=ITEMS), dev)
                else:
                    sp.usage_event(kind, dev, data)
        return events

    def print_seen_by(self, *starts: float, job_ids: dict | None = None):
        windows = [window(self.DEV) for _ in starts]
        for state in windows:   # both links up while the printer is idle
            self.step(self.DEV, state, {}, 900.0)
        job = {"subtask_name": "cube", "gcode_file": "cube.gcode", **(job_ids or {})}
        for state, at in zip(windows, starts):
            self.step(self.DEV, state, {**job, "gcode_state": "RUNNING", "mc_percent": 1}, at)
        for state, at in zip(windows, starts):
            self.step(self.DEV, state, {**job, "gcode_state": "FINISH", "mc_percent": 100}, at + 3600)
        return windows

    def test_two_windows_book_one_print_once(self):
        self.print_seen_by(1000.0, 1012.0)
        self.assertEqual(len(self.booked), 1, self.booked)
        self.assertEqual(len(sp.usage_load()["prints"]), 1)

    def test_two_windows_same_second_book_once(self):
        self.print_seen_by(1000.0, 1000.0, job_ids={"task_id": "77"})
        self.assertEqual(len(self.booked), 1, self.booked)

    def test_two_windows_starting_at_once_book_once(self):
        # Both windows make their run before either has saved it: the booking itself sees the twin.
        a, b = window(self.DEV), window(self.DEV)
        for state in (a, b):
            self.step(self.DEV, state, {}, 900.0)
        job = {"subtask_name": "cube", "gcode_file": "cube.gcode", "gcode_state": "RUNNING", "mc_percent": 1}
        pending = []
        for state, at in ((a, 1000.0), (b, 1004.0)):
            state["job"] = dict(state["job"], **job)
            with mock.patch.object(sp.time, "time", return_value=at):
                pending += sp.usage_track(self.DEV, state, True)
        for kind, dev, data in pending:
            sp.usage_event(kind, dev, data)
        for state in (a, b):
            self.step(self.DEV, state, {**job, "gcode_state": "FINISH", "mc_percent": 100}, 4600.0)
        self.assertEqual(len(self.booked), 1, self.booked)

    def test_the_window_that_sliced_it_adds_its_plan(self):
        plan = [{"n": 1, "grams": 12.5}]
        other, mine = window(self.DEV), window(self.DEV)
        for state in (other, mine):
            self.step(self.DEV, state, {}, 900.0)
        job = {"subtask_name": "cube", "gcode_file": "cube.gcode", "gcode_state": "RUNNING", "mc_percent": 1}
        self.step(self.DEV, other, job, 1000.0)   # the other window has no slice plan
        with mock.patch.object(sp, "take_plan", return_value=plan):
            self.step(self.DEV, mine, job, 1003.0)
        self.assertEqual(mine["run"]["id"], other["run"]["id"])
        self.assertEqual(sp.usage_load()["active"][self.DEV]["plan"], plan)

    def test_a_window_back_from_a_drop_adds_no_second_copy(self):
        # Both windows saw print A end; the second one's link dropped while the first saw print B run and end. Back,
        # the second window finds B finished, a print it never saw: the first window already noted it.
        first, second = self.print_seen_by(1000.0, 1004.0)
        job = {"subtask_name": "vase", "gcode_file": "vase.gcode"}
        self.step(self.DEV, first, {**job, "gcode_state": "RUNNING", "mc_percent": 1}, 6000.0)
        self.step(self.DEV, first, {**job, "gcode_state": "FINISH", "mc_percent": 100}, 9600.0)
        second["fresh"] = True
        events = self.step(self.DEV, second, {**job, "gcode_state": "FINISH", "mc_percent": 100}, 9700.0)
        missed = [data for kind, _, data in events if kind == "missed"]
        self.assertTrue(missed, events)
        with mock.patch.object(sp, "_try_fetch", return_value=ITEMS):
            sp._missed(self.DEV, missed[0])
        vases = [e for e in sp.usage_load()["prints"] if (e.get("job") or {}).get("name") == "vase"]
        self.assertEqual(len(vases), 1, "one entry for print B")

    def test_a_print_missed_by_the_only_window_is_noted(self):
        # One window: its link dropped while print B ran and ended. Its own note of B as the last print must not
        # make B look noted by another window (the events run in order, the job file read after them).
        (only,) = self.print_seen_by(1000.0)
        only["fresh"] = True
        job = {"subtask_name": "vase", "gcode_file": "vase.gcode"}
        spawned = []
        with mock.patch.object(sp._filament_profiles, "spawn", side_effect=lambda fn, *args: spawned.append((fn, args))):
            self.step(self.DEV, only, {**job, "gcode_state": "FINISH", "mc_percent": 100}, 9700.0)
        with mock.patch.object(sp, "_try_fetch", return_value=ITEMS):
            for fn, args in spawned:
                fn(*args)
        vases = [e for e in sp.usage_load()["prints"] if (e.get("job") or {}).get("name") == "vase"]
        self.assertEqual(len(vases), 1, "print B is noted once")
        self.assertEqual(sp.usage_load()["last"][self.DEV]["name"], "vase", "and is the printer's last print")

    def test_a_print_missed_after_the_last_one_ended_elsewhere_is_noted_once(self):
        # The other window's entry was already pruned, but usage.json names print B as the printer's last print.
        store = sp.usage_load()
        ident = sp.job_ident({"subtask_name": "vase", "gcode_file": "vase.gcode"})
        store["last"][self.DEV] = ident
        sp.usage_save(store)
        info = {"job": ident, "printer": "X1C", "result": "finished", "pct": 100, "link": self.DEV, "record": False}
        with mock.patch.object(sp, "_try_fetch", return_value=ITEMS):
            sp._missed(self.DEV, info)
        self.assertEqual(sp.usage_load()["prints"], [])

    def test_a_reprint_of_the_same_file_is_booked_again(self):
        self.print_seen_by(1000.0)
        state = window(self.DEV)
        self.step(self.DEV, state, {"gcode_state": "IDLE"}, 5000.0)
        job = {"subtask_name": "cube", "gcode_file": "cube.gcode"}
        self.step(self.DEV, state, {**job, "gcode_state": "RUNNING", "mc_percent": 1}, 5100.0)
        self.step(self.DEV, state, {**job, "gcode_state": "FINISH", "mc_percent": 100}, 8700.0)
        self.assertEqual(len(self.booked), 2, self.booked)


if __name__ == "__main__":
    unittest.main()
