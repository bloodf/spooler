"""A file's per-slot grams must survive the trip to the booking rows."""
import http.client
import io
import json
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()
net = sp._netprinters
JOB = {"file": "/parts/a b.gcode"}
TOTAL = {"filament_weight_total": 110}
COLOURS = ["#FF0000", "#00FF00", "#0000FF"]


def weights(items):
    return [(item["n"], item["grams"]) for item in items or []]


def fetch(meta, body, status=200):
    response = io.BytesIO(body)
    response.status = status
    with mock.patch.object(sp._moonraker, "_moon_get", return_value=meta), \
            mock.patch.object(net, "_moon_open", return_value=response) as opened:
        items = net.moon_fetch_job({}, JOB)
    opened.assert_called_once_with({}, "/server/files/gcodes/parts/a%20b.gcode",
                                   {"Range": f"bytes=-{net.NET_TAIL}"})
    return items


class PerSlotWeightTest(unittest.TestCase):
    def test_a_total_cannot_identify_the_only_active_slot(self):
        for status in (200, 206):
            with self.subTest(status=status):
                items = fetch({"filament_weight_total": 50}, b"; filament used [g] = 0, , 50", status)
                self.assertEqual(weights(items), [(3, 50)])

    def test_check_the_footer_for_missing_short_or_contradictory_weights(self):
        for fields in ({}, {"filament_type": "PLA", "filament_colors": COLOURS},
                       {"filament_weights": [60, 50], "filament_colors": COLOURS},
                       {"filament_weights": [60, 50], "filament_name": '"A; a";B;C'},
                       {"filament_weights": [60, 50], "filament_type": "PLA;PLA;PLA"},
                       {"filament_weights": [60, None, None]}, {"filament_weights": [60, 0, 51]}):
            with self.subTest(fields=fields):
                items = fetch({**TOTAL, **fields}, b"; filament used [g] = 60, , 50\n"
                              b"; filament_type = PLA;PETG;ABS\n; filament_colour = #FF0000;;#0000FF\n")
                self.assertEqual(weights(items), [(1, 60), (3, 50)])
                self.assertEqual((items[1]["material"], items[1]["colour"]), ("ABS", "0000FF"))

    def test_json_encoded_profiles_keep_the_original_tool_indices(self):
        # Moonraker's Orca reader can serialize these two arrays as strings in the metadata.
        meta = {"filament_weights": [0, 0, 50], "filament_weight_total": 50,
                "filament_type": json.dumps(["PLA", "PLA", "PETG"]),
                "filament_name": json.dumps(["R", "G", 'Blue; "silk"'])}
        items = net.moon_items(meta)
        self.assertEqual([(r["n"], r["material"], r["preset"]) for r in items], [(3, "PETG", 'Blue; "silk"')])
        for field in ("filament_type", "filament_name"):
            short = {field: meta[field], "filament_weight_total": 50, "filament_weights": [0, 50]}
            with self.subTest(field=field):
                self.assertIsNone(net.moon_items(short))
                self.assertEqual(weights(fetch(short, b"; filament used [g] = 0, , 50")), [(3, 50)])
                self.assertIsNone(fetch(short, b"; no per-slot data"))

    def test_coherent_weights_need_no_download_and_keep_their_precision(self):
        for meta, expected in [
            ({"filament_weights": [7.123]}, [(1, 7.123)]),
            ({"filament_weights": [0.049, 0, 3.251], "filament_weight_total": 3.3},
             [(1, 0.049), (3, 3.251)]),
            ({"filament_weights": [1.049, None, 2.254], "filament_weight_total": 3.30,
              "filament_colors": COLOURS}, [(1, 1.049), (3, 2.254)]),
            ({"filament_weights": [60.005, 0], "filament_weight_total": 60.00}, [(1, 60.005)]),
            ({"filament_weights": [None, -2, True, float("nan"), float("inf"), "9", 2]}, [(7, 2)]),
            ({"filament_weights": [10**400, 7], "filament_weight_total": 10**400}, [(2, 7)]),
        ]:
            with self.subTest(meta=meta), mock.patch.object(sp._moonraker, "_moon_get", return_value=meta), \
                    mock.patch.object(net, "_moon_open", side_effect=AssertionError("unneeded read")):
                self.assertEqual(weights(net.moon_fetch_job({}, JOB)), expected)

    def test_total_is_still_useful_without_evidence_of_other_slots(self):
        for labels in ({}, {"filament_type": "PLA", "filament_name": '"A; a"', "filament_colors": COLOURS[:1]}):
            meta = dict(labels, filament_weight_total=7.123, filament_total=700)
            with self.subTest(labels=labels):
                self.assertEqual(weights(net.moon_items(meta)), [(1, 7.123)])
                items = fetch(meta, b"; no weights here\n")
                self.assertEqual(items, net.moon_items(meta))
                self.assertEqual(items[0]["total_mm"], 700)

    def test_unresolved_distribution_leaves_the_plan_or_manual_entry_available(self):
        for fields in ({"filament_type": "PLA;PETG"}, {"filament_name": '"A; a";B'},
                       {"filament_type": ["PLA", "PLA"]}, {"filament_name": ["A", "B"]},
                       {"filament_colors": COLOURS}, {"filament_colors": "#FF0000;#0000FF"},
                       {"filament_weights": [60, None, None]},
                       {"filament_weights": [60, 50], "filament_colors": COLOURS},
                       {"filament_weights": [None, 0, -4]}):
            meta = {**TOTAL, **fields}
            with self.subTest(fields=fields):
                self.assertIsNone(fetch(meta, b"; no weights here\n"))
                self.assertIsNone(net.moon_items(meta, any_total=True))

    def test_no_total_over_an_explicit_zero_unknown_or_multiple_positions_in_the_file(self):
        for body in (b"; filament used [g] = 0", b"; filament used [g] = -1",
                     b"; filament used [g] = bad, , inf", b"; filament used [g] = 0, 0, 0",
                     b"; filament_type = PLA;PLA", b"; filament_settings_id = A;B",
                     b"; filament used [mm] = 0, 0, 120"):
            with self.subTest(body=body):
                self.assertIsNone(fetch(TOTAL, body))

    def test_the_footer_also_needs_a_position_for_each_known_slot(self):
        for meta, body in (
            (dict(TOTAL, filament_colors=COLOURS), b"; filament used [g] = 110"),
            (TOTAL, b"; filament used [g] = 110\n; filament_type = PLA;PLA"),
            (TOTAL, b"; filament used [g] = 60, 50\n; filament used [mm] = 120, 0, 100"),
        ):
            with self.subTest(meta=meta, body=body):
                self.assertIsNone(fetch(meta, body))
        items = fetch(dict(TOTAL, filament_colors=COLOURS), b"; filament used [g] = 110, 0, 0")
        self.assertEqual(weights(items), [(1, 110)])

    def test_unknown_numbers_and_invalid_utf8_keep_their_positions(self):
        for total in (None, 0, -1, True, "off", "3", float("nan"), float("inf")):
            with self.subTest(total=total):
                self.assertIsNone(net.moon_items({"filament_weight_total": total}))
        raw = b"; filament used [g] = 0, 8\xff, , -1, inf, nan, 3.251"
        self.assertEqual(weights(net.parse_gcode_tail([raw])), [(7, 3.251)])
        self.assertIsNone(net.parse_gcode_tail([raw + b"\xff"]))

    def test_damaged_last_weight_cannot_turn_into_a_booking_or_a_single_reel_total(self):
        for status in (200, 206):
            for bad in (b"50\xff", b"5\xff0", b"\xff50", b"50\xff\xfe", "50\ufffd".encode()):
                with self.subTest(status=status, bad=bad):
                    line = b"; filament used [g] = 60, , " + bad
                    self.assertEqual(sp.parse_usage([line.decode("utf-8", "replace")]), [60, None, None])
                    self.assertEqual(weights(fetch(TOTAL, line, status)), [(1, 60)])
                    self.assertIsNone(fetch({"filament_weight_total": 50}, b"; filament used [g] = " + bad, status))

    def test_damaged_comment_does_not_hide_the_last_valid_slot(self):
        line = b"; filament used [g] = 60, , 50\n; comment = \xff"
        for status in (200, 206):
            self.assertEqual(weights(fetch(TOTAL, line, status)), [(1, 60), (3, 50)])

    def test_no_total_after_a_refusal_or_broken_download(self):
        with mock.patch.dict(sp._local, {"test": {"link": {"kind": "moonraker"}}}), \
                mock.patch.object(sp._moonraker, "_moon_get", return_value=TOTAL):
            for error in (PermissionError(), sp.MoonAuthError("http://test.invalid", 403),
                          http.client.IncompleteRead(b"x", 1), TimeoutError()):
                with self.subTest(error=error), mock.patch.object(net, "_moon_open", side_effect=error):
                    self.assertIsNone(sp._try_fetch("test", JOB))
            response = io.BytesIO()
            response.read = mock.Mock(side_effect=OSError("read failed"))
            with mock.patch.object(net, "_moon_open", return_value=response):
                self.assertIsNone(sp._try_fetch("test", JOB))
                self.assertTrue(response.closed)

    def test_an_error_body_or_a_download_over_the_cap_is_not_a_footer(self):
        for status in (204, 403, 500):
            with self.subTest(status=status):
                self.assertIsNone(fetch(TOTAL, b"; filament used [g] = 5", status))
        with mock.patch.object(net, "read_http_tail", return_value=None):
            self.assertIsNone(fetch(TOTAL, b""))

    def test_refused_metadata_is_not_a_missing_metadata_endpoint(self):
        with mock.patch.dict(sp._local, {"test": {"link": {"kind": "moonraker"}}}), \
                mock.patch.object(sp._moonraker, "_moon_get", side_effect=sp.MoonAuthError("http://test.invalid", 401)), \
                mock.patch.object(net, "_moon_open", return_value=io.BytesIO(b"; filament used [g] = 6")) as opened:
            self.assertIsNone(sp._try_fetch("test", JOB))
            opened.assert_not_called()

    def test_tracking_off_does_not_start_a_read_or_a_booking(self):
        state = {"link": "auto-test", "job": {"gcode_state": "RUNNING", "gcode_file": JOB["file"]}}
        with mock.patch.object(sp._sources, "source", return_value="spoolman"), \
                mock.patch.object(net, "usage_mode", return_value="off"):
            self.assertEqual(sp.usage_track("auto-test", state, True), [])


class BookingWeightTest(unittest.TestCase):
    def rows(self, items, result="finished", plan=None):
        store = {"done": [], "prints": [], "active": {}, "last": {}}
        run = sp._ended({"id": "test", "name": "a", "ask": True, "file": items, "used_mm": 2000,
                         "trays": [], "plan": plan}, "Test", result, 60)
        with mock.patch.object(net, "usage_load", return_value=store), mock.patch.object(net, "usage_save"), \
                mock.patch.object(sp._spoolman_sync, "current_origin", return_value=("", 1)), \
                mock.patch.object(sp._printers, "printers_cfg", return_value=[]), \
                mock.patch.object(sp._editor, "usage_book") as book:
            sp.usage_finish(run, fetch=False)
            book.assert_not_called()
        return [(row["slot"], row["grams"]) for row in store["prints"][0]["rows"]]

    def test_round_once_at_the_booking_step(self):
        for raw, vector, expected in [
            ("0.049, 0, 3.251", [0.049, 0, 3.251], [(3, 3.3)]),
            ("60, , 1.049, 0", [60, None, 1.049, 0], [(1, 60), (3, 1.0)]),
        ]:
            for source, items in (("footer", net.parse_gcode_tail(["; filament used [g] = " + raw])),
                                  ("metadata", net.moon_items({"filament_weights": vector}))):
                with self.subTest(source=source, raw=raw):
                    self.assertEqual(self.rows(items), expected)

    def test_cancelled_job_uses_extruded_share_even_when_grams_come_from_the_file(self):
        items = fetch({"filament_weight_total": 16.5, "filament_total": 10000},
                      b"; filament used [g] = 0.249, , 16.251")
        self.assertEqual(self.rows(items, "cancelled"), [(3, 3.3)])

    def test_unknown_usage_does_not_become_a_positive_booking(self):
        items = fetch(dict(TOTAL, filament_colors=COLOURS), b"; no weights here")
        self.assertEqual(self.rows(items), [(1, None)])
        plan = net.parse_gcode_tail(["; filament used [g] = 0, , 110"])
        self.assertEqual(self.rows(items, plan=plan), [(3, 110)])
