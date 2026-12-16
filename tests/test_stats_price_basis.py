"""The unit price and the mass used to derive it must describe the same purchase."""

import unittest

from plugin_loader import load

sp, _ = load()


class PriceBasis(unittest.TestCase):
    def test_filament_price_keeps_its_own_mass(self):
        for nominal, initial in ((1000, 750), (1000, 1500), (750, 1000)):
            filament = {"weight": nominal, "price": 90 * nominal / 1000}
            spool = {"filament": filament, "initial_weight": initial, "remaining_weight": 123}
            with self.subTest(spool=spool):
                self.assertEqual(sp._cost(spool, 125), 11.25)
                self.assertEqual(sp._cost(dict(spool, price=None), 625), 56.25)

    def test_purchase_wins_including_zero(self):
        spool = {"initial_weight": 750, "filament": {"price": 90, "weight": 1000}}
        self.assertEqual(sp._cost(dict(spool, price=60), 125), 10)
        self.assertEqual(sp._cost(dict(spool, price=0), 125), 0)
        self.assertEqual(sp._cost(dict(spool, price=60, initial_weight=None), 125), 7.5)
        self.assertEqual(sp._cost({"filament": {"weight": 750, "price": 0}}, 125), 0)
        self.assertIsNone(sp._cost({"initial_weight": 750}, 125))
        self.assertIsNone(sp._cost({"price": 0}, 125))

    def test_reject_invalid_numbers_in_selected_fields(self):
        for bad in (True, False, -1, "20", float("nan"), float("inf"), 10 ** 400):
            with self.subTest(bad=bad):
                f = {"price": 90, "weight": 1000}
                self.assertIsNone(sp._cost({"price": bad, "filament": f}, 125))
                self.assertIsNone(sp._cost({"price": 60, "initial_weight": bad, "filament": f}, 125))
                self.assertIsNone(sp._cost({"filament": dict(f, weight=bad), "initial_weight": 750}, 125))
                self.assertIsNone(sp._cost({"filament": dict(f, price=bad)}, 125))
                self.assertIsNone(sp._cost({"filament": f}, bad))
        self.assertIsNone(sp._cost({"price": 10, "initial_weight": 1e-310}, 1))

    def test_preserves_four_decimals_per_row(self):
        self.assertEqual(sp._cost({"price": 19.99, "initial_weight": 750}, 0.1), 0.0027)
        self.assertEqual(sp._cost({"price": 1, "initial_weight": 20}, 5), 0.25)
