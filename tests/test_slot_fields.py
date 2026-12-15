"""Orca text fields must describe the same slot as the grams in the footer."""

import unittest
from types import SimpleNamespace

from plugin_loader import load

sp, _ = load()

COLOURS = '"#FF0000";;"#0000FF";"#000000"'
NAMES = '"Mesmo nome";"Mesmo nome";"Mesmo nome";"Mesmo nome"'


def read_slots(grams, materials="PLA;PLA;PLA;PLA", colours=COLOURS, names=NAMES, vendors=None):
    config = {"filament_type": materials, "filament_colour": colours, "filament_settings_id": names}
    if vendors is not None:
        config["filament_vendor"] = vendors
    footer = [f"; filament used [g] = {grams}", "; CONFIG_BLOCK_START",
              *(f"; {key} = {value}" for key, value in config.items()), "; CONFIG_BLOCK_END"]
    ctx = SimpleNamespace(config_value=config.get)
    slots = sp.plate_slots(ctx, sp.parse_usage(footer))
    return slots, sp.parse_gcode_tail([s.encode() for s in footer])


def stock(third="PLA", fourth="PLA"):
    def spool(sid, colour, material, price, filament_price):
        return {"id": sid, "remaining_weight": 450, "initial_weight": 500, "price": price,
                "filament": {"name": "Mesmo nome", "material": material, "color_hex": colour,
                             "price": filament_price, "weight": 1000}}

    return [spool(731, "FF0000", "PLA", 20, 90), spool(206, "00FF00", "PLA", None, 60),
            spool(914, "0000FF", third, 40, 95), spool(365, "000000", fourth, None, 20)]


class SlotFieldsTest(unittest.TestCase):
    def test_empty_fields_and_padding(self):
        self.assertEqual(sp.split_list(' ; " A; um " ; ;""; C três ;"D";;'),
                         ["", " A; um ", "", "", "C três", "D", "", ""])
        for colours in (COLOURS, '"#FF0000";"";"#0000FF";"#000000"', "#FF0000;;#0000FF;#000000"):
            with self.subTest(colours=colours):
                self.assertEqual(sp.split_list(colours), ["#FF0000", "", "#0000FF", "#000000"])

    def test_orca_escapes_and_literal_backslashes(self):
        values = ['A "azul; claro"', "", "C\\", r'D\"E', r"C:\new\red", "linha\nfim\r"]
        # A text key selects the quoted config_value format in the plugin's writer.
        self.assertEqual(sp.split_list(sp._orca_text(values, "filament_notes")), values)
        self.assertEqual(sp.split_list(r'C:\new\red;"A\B\tools";fim\;D'),
                         [r"C:\new\red", r"A\B\tools", "fim\\", "D"])

    def test_escaped_quote3(self):
        slots, tail = read_slots("60, 0, 50", "PLA;PLA;PLA", "#FF0000;#00FF00;#0000FF",
                                 r'"A \"azul\"";"";"C"')
        self.assertEqual([s["preset"] for s in slots], ['A "azul"', "", "C"])
        self.assertEqual([(r["n"], r["preset"]) for r in tail], [(1, 'A "azul"'), (3, "C")])

    def test_all_fields_stay_in_their_slots(self):
        names = '"A; um";;"C três";"D"'
        materials = '"PLA";;"PETG";"ABS"'
        vendors = r'"A; SA";;"C \"BR\"";D'
        slots, tail = read_slots("60, , 50, 12", materials, names=names, vendors=vendors)
        fields = ("n", "preset", "colour", "material", "vendor")
        self.assertEqual([tuple(s[key] for key in fields) for s in slots], [
            (1, "A; um", "#FF0000", "PLA", "A; SA"), (2, "", "", "", ""),
            (3, "C três", "#0000FF", "PETG", 'C "BR"'), (4, "D", "#000000", "ABS", "D"),
        ])
        self.assertTrue(slots[1]["missing_grams"])
        meta = sp.moon_items({"filament_weights": [60, None, 50, 12], "filament_type": materials,
                              "filament_name": names,
                              "filament_colors": ["#FF0000", "", "#0000FF", "#000000"]})
        expected = [
            dict(n=1, grams=60, preset="A; um", colour="FF0000", material="PLA"),
            dict(n=3, grams=50, preset="C três", colour="0000FF", material="PETG"),
            dict(n=4, grams=12, preset="D", colour="000000", material="ABS"),
        ]
        self.assertEqual(tail, expected)
        self.assertEqual(meta, expected)

    def check_spools(self, slots, tail, spools, expected):
        inventory = list(reversed(spools))
        with self.subTest(source="config_value"):
            groups = [sp.check_group(g, inventory, 0) for g in sp.group_slots(slots)]
            self.assertEqual([(g["slots"][0], g["need"], g["ids"], g.get("cost")) for g in groups],
                             [(1, 60, [731], 2.4), (2, None, [], None), *expected])
        with self.subTest(source="footer"):
            run = {"trays": [sp._spool_tray(i, s, "") for i, s in enumerate(spools)]}
            picked = []
            for row in tail:
                spool = sp.match_spool(sp.run_tray(run, row, len(tail)), inventory)
                self.assertIsNotNone(spool)
                grams = row["grams"]
                picked.append((row["n"], grams, [spool["id"]], sp._cost(spool, grams)))
            self.assertEqual(picked, [(1, 60, [731], 2.4), *expected])

    def test_colour_gap4(self):
        slots, tail = read_slots("60, , 50, 0")
        self.check_spools(slots, tail, stock(), [(3, 50, [914], 4.0)])

    def test_two_to_four(self):
        slots, tail = read_slots("60, , 50, 12", '"PLA";;"PETG";"ABS"')
        self.check_spools(slots, tail, stock("PETG", "ABS"),
                          [(3, 50, [914], 4.0), (4, 12, [365], 0.24)])

    def test_malformed_quotes_do_not_reassign_a_colour(self):
        run = {"trays": [sp._spool_tray(i, s, "") for i, s in enumerate(stock())]}
        for bad in ('"open', '"closed"junk', 'stray"', r'"escaped\"'):
            with self.subTest(bad=bad):
                slots, tail = read_slots("60, , 50, 0", colours=f'"#FF0000";{bad};#0000FF;#000000')
                self.assertEqual([s["colour"] for s in slots], ["#FF0000", "", "", ""])
                self.assertEqual([(r["n"], r["colour"]) for r in tail], [(1, "FF0000"), (3, "")])
                self.assertIsNone(sp.run_tray(run, tail[1], len(tail)))
