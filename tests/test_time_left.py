"""Time left on a Klipper printer's card (Orca Cloud report): the U1's screen, U1 Control and Spooler disagreed for one
print. Spooler guessed from the time printed so far; it now takes the printer's own estimate, the sliced file's
estimated_time in Moonraker's metadata, scaled by the print's progress, as the U1 and U1 Control do. Without that
estimate it guesses as before."""
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()
mr = sp._moonraker

# Read from a printing U1 (10.25.16.80), seconds.
STATUS = {"print_stats": {"state": "printing", "filename": "Head.gcode", "print_duration": 26950.0},
          "virtual_sdcard": {"progress": 0.5009}}
ESTIMATE = 49600


class TimeLeftTest(unittest.TestCase):
    def setUp(self):
        mr._estimates.clear()

    def test_printer_estimate_wins(self):
        out = mr.moon_progress(STATUS, ESTIMATE)
        self.assertEqual(out["mc_remaining_time"], round(ESTIMATE * (1 - 0.5009) / 60))   # 413 min, 6h53

    def test_without_an_estimate_the_old_guess(self):
        for est in (None, 0, -5, "x", float("inf"), True):
            out = mr.moon_progress(STATUS, est)
            self.assertEqual(out["mc_remaining_time"], round(26950 * (1 - 0.5009) / 0.5009 / 60), est)

    def test_estimate_read_once_per_file(self):
        calls = []

        def get(base, path):
            calls.append(path)
            return {"estimated_time": ESTIMATE}
        with mock.patch.object(mr, "_moon_get", side_effect=get):
            self.assertEqual(mr.moon_estimate("http://u1", "Head.gcode"), ESTIMATE)
            self.assertEqual(mr.moon_estimate("http://u1", "Head.gcode"), ESTIMATE)
        self.assertEqual(len(calls), 1)
        self.assertIn("/server/files/metadata?filename=Head.gcode", calls[0])

    def test_unreadable_metadata_means_no_estimate_and_no_retry_storm(self):
        with mock.patch.object(mr, "_moon_get", side_effect=OSError("down")) as get:
            self.assertIsNone(mr.moon_estimate("http://u1", "Head.gcode"))
            self.assertIsNone(mr.moon_estimate("http://u1", "Head.gcode"))
        self.assertEqual(get.call_count, 1)
        self.assertIsNone(mr.moon_estimate("http://u1", ""))

    def test_poll_uses_the_estimate_while_printing(self):
        with mock.patch.object(mr, "_moon_get", return_value={"status": dict(STATUS, print_task_config={"x": 1})}), \
                mock.patch.object(mr, "moon_estimate", return_value=ESTIMATE) as est, \
                mock.patch.object(mr, "moon_report", return_value=({"print": {}}, None)), \
                mock.patch.object(mr, "moon_found", return_value=None):
            doc, _ = mr.moon_poll("http://u1")
        est.assert_called_once_with("http://u1", "Head.gcode")
        self.assertEqual(doc["print"]["mc_remaining_time"], 413)


if __name__ == "__main__":
    unittest.main()
