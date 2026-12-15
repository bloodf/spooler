"""Snapmaker U1 metadata must keep the tool numbers even when only one reel ran."""
import io
import json
import unittest
from unittest import mock

from plugin_loader import load

sp, orca = load()
net = sp._netprinters
U1 = {
    "filament_weight": [0, 31.10, 4.79, 0],
    "filament_weight_total": 35.89,
    "filament_total": 11000,
    "filament_type": "PETG;PETG;PETG;PETG",
    "filament_colour": "#FFFFFF;#008800;#FF0000;#0000FF",
    "filament_name": 'white";"green";"red";"blue',
}
GREEN = dict(n=2, grams=31.10, preset="green", colour="008800", material="PETG", total_mm=11000)
RED = dict(n=3, grams=4.79, preset="red", colour="FF0000", material="PETG", total_mm=11000)


class U1MoonMetadataTest(unittest.TestCase):
    def check_job(self, meta, expected, footer=None):
        self.assertEqual(net.moon_items(meta), expected if footer is None else None)
        response = io.BytesIO(footer or b"")
        with mock.patch.object(sp._moonraker, "_moon_get", return_value=meta), \
                mock.patch.object(net, "_moon_open", return_value=response) as opened:
            self.assertEqual(net.moon_fetch_job({}, {"file": "part.gcode"}), expected)
        if footer is None:
            opened.assert_not_called()
        else:
            opened.assert_called_once()

    def test_two_active_tools_without_a_footer(self):
        self.check_job(U1, [GREEN, RED])

    def test_only_the_third_tool_ran(self):
        meta = dict(U1, filament_weight=[0, 0, 27.5, 0], filament_weight_total=27.5)
        self.check_job(meta, [dict(RED, grams=27.5)])
        self.check_job(dict(meta, filament_weight_total=35.89), None, b"")

    def test_profile_encodings_keep_the_same_slots(self):
        fields = {"filament_type": ["PETG"] * 4, "filament_name": ["white", "green", "red", "blue"],
                  "filament_colour": U1["filament_colour"].split(";")}
        for labels in (fields, {k: json.dumps(v) for k, v in fields.items()},
                       {"filament_name": '"white";"green";"red";"blue"'},
                       {"filament_name": 'white"; "green"; "red"; "blue'},
                       {"filament_name": 'white;"green";"red";blue'},
                       {"filament_name": "white;green;red;blue"}):
            with self.subTest(labels=labels):
                self.check_job({**U1, **labels}, [GREEN, RED])

    def test_plural_fields_win_without_merging(self):
        meta = dict(U1, filament_weights=[0, 0, 35.89, 0],
                    filament_colors=["#FFFFFF", "#008800", "#880000", "#0000FF"])
        self.check_job(meta, [dict(RED, grams=35.89, colour="880000")])
        for plural in ([], [35.89], [0, 0, 35, 0], "invalid"):
            with self.subTest(plural=plural):
                self.check_job(dict(U1, filament_weights=plural), None, b"")

    def test_null_plural_fields_leave_the_older_fallbacks_available(self):
        legacy = {"filament_weight_total": 7, "filament_weights": None}
        self.assertEqual(net.moon_items(legacy), net.moon_items({"filament_weight_total": 7}))
        self.check_job(dict(U1, filament_weights=None, filament_colors=None), [GREEN, RED])

    def test_total_is_compared_with_the_sum_before_rounding(self):
        self.check_job(dict(U1, filament_weight_total=35.895), [GREEN, RED])
        for total in (0, 35.90, 31.10, 27.5):
            with self.subTest(total=total):
                self.check_job(dict(U1, filament_weight_total=total), None, b"")

    def test_only_a_complete_footer_can_resolve_a_conflict(self):
        footer = (b"; filament used [g] = 0, 31.10, 4.79, 0\n"
                  b"; filament_type = PETG;PETG;PETG;PETG\n"
                  b"; filament_colour = #FFFFFF;#008800;#FF0000;#0000FF\n"
                  b'; filament_settings_id = "white";"green";"red";"blue"\n')
        for fields in ({"filament_weight": [0, 35.89], "filament_colour": U1["filament_colour"]},
                       {"filament_weight": [0, 31.1, 0, 0]},
                       {"filament_weights": [35.89], "filament_weight": U1["filament_weight"]},
                       {"filament_colors": ["#FFFFFF"], "filament_colour": U1["filament_colour"]}):
            meta = dict(fields, filament_weight_total=35.89, filament_total=11000)
            with self.subTest(fields=fields):
                self.check_job(meta, None, b"; filament used [g] = 31.10, 4.79")
                self.check_job(meta, [GREEN, RED], footer)

    def test_no_slot_one_total_over_bad_or_empty_vectors(self):
        for weights in (None, [], [0], [0, 0, 0, 0], 27.5, True, {}, "0,0,27.5,0", "[0,0,27.5",
                        [0, True, "27.5", 0], [None, -1, {}, []], [float("nan"), float("inf")],
                        [10**400], [0, 0, "27.5\ufffd", 0]):
            with self.subTest(weights=weights):
                meta = {"filament_weight": weights, "filament_weight_total": 27.5}
                self.check_job(meta, None, b"")

    def test_bad_fields_do_not_shift_later_tools(self):
        meta = dict(U1, filament_weight=[None, 31.10, 4.79, False],
                    filament_type=[{}, None, "PETG", []], filament_name=[None, True, "red", 0],
                    filament_colour="#FFFFFF;#00880\ufffd;#FF0000;#0000FF")
        self.check_job(meta, [dict(GREEN, preset="", colour="", material=""), RED])
        self.check_job(dict(U1, filament_name='white";"green";red";"blue'),
                       [dict(GREEN, preset=""), dict(RED, preset="")])

    def test_damaged_footer_digit_does_not_restore_the_total(self):
        self.check_job(dict(U1, filament_weight=[0, 0, 0, 0]), None,
                       b"; filament used [g] = 0, 0, 35.8\xff, 0")
