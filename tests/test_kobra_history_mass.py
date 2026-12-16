"""Kobra Control shares hundredths of a gram per slot, already booked at its own origin."""

import json
import os
import tempfile
import unittest
from math import fsum
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, _ = load()
HERE = "http://local.test:7912"


def record(rid, *slots, origin=HERE):
    return {"id": rid, "finished_at": 1_800_000_000, "spoolman": origin,
            "slots": [{"slot": i, "spool": sid, "grams": grams}
                      for i, (sid, grams) in enumerate(slots)]}


class KobraHistoryMassTest(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = root / "kobracontrol" / "prints.json"
        self.path.parent.mkdir()
        self.stamp = 1000
        self.enterContext(mock.patch.object(sp, "_orca_data_dir", return_value=root))
        self.enterContext(mock.patch.object(sp, "HISTORY_FILE", root / "history.json"))
        self.enterContext(mock.patch.object(sp, "USAGE_FILE", root / "usage.json"))
        self.enterContext(mock.patch.object(sp, "get_settings",
                                            return_value={"spoolman_url": HERE}))
        self.enterContext(mock.patch.dict(sp._peer, prints=None, kobra_empty=set()))
        spools = [{"id": 7, "price": 25, "initial_weight": 1000},
                  {"id": 8, "filament": {"price": 10, "weight": 500}}]
        self.enterContext(mock.patch.dict(sp._spool_cache, url=sp.current_origin()[0],
                                          spools=spools))
        for name in ("spoolman_use", "spoolman_unuse", "usage_book", "usage_undo",
                     "_spoolman_open"):
            self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))

    def import_prints(self, prints, version=1):
        doc = {"schema": "kobracontrol-prints", "version": version, "prints": prints}
        self.path.write_text(json.dumps(doc), encoding="utf-8")
        self.stamp += 1
        os.utime(self.path, (self.stamp, self.stamp))
        sp.note_kobra_prints()
        self.assertFalse(sp.USAGE_FILE.exists())
        return sp.hist_raw(strict=True)

    def test_a_four_hundredths_print_survives_with_its_cost(self):
        hist = self.import_prints([record("tiny", (7, 0.04))])
        self.assertEqual([e["id"] for e in hist], ["kobra-tiny"])
        row, = hist[0]["rows"]
        self.assertEqual((row["grams"], row["cost"]), (0.04, 0.001))

    def test_backlog_totals_and_last_200_only(self):
        prints = [record(str(i), (7, 12.34)) for i in range(200)]
        for count, grams, cost in ((100, 1234, 30.85), (200, 2468, 61.70)):
            with self.subTest(count=count):
                older = [record("too-old", (7, 99))] if count == 200 else []
                hist = self.import_prints(older + prints[:count])
                self.assertEqual([e["id"] for e in hist], [f"kobra-{i}" for i in range(count)])
                rows = [r for e in hist for r in e["rows"]]
                self.assertAlmostEqual(fsum(r["grams"] for r in rows), grams)
                self.assertAlmostEqual(fsum(r["cost"] for r in rows), cost)

    def test_every_linked_slot_keeps_its_mass_and_only_local_prices_apply(self):
        slots = ((7, 12.34), (8, 0.06), (7, 0.04), (None, 1.23))
        here, away = self.import_prints([record("a", *slots),
                                         record("b", *slots, origin="http://else.test")])
        for entry in (here, away):
            self.assertEqual([(r["spool"], r["grams"]) for r in entry["rows"]], list(slots[:3]))
        self.assertEqual([r["cost"] for r in here["rows"]], [0.3085, 0.0012, 0.001])
        self.assertEqual([r["cost"] for r in away["rows"]], [None, None, None])

    def test_version_conflicts_and_truncated_ids_cannot_replace_saved_history(self):
        rid = "a" * 64
        self.import_prints([record(rid, (7, 1.0))])
        saved = sp.HISTORY_FILE.read_bytes()
        self.import_prints([record("new", (7, 2.0))], version=2)
        self.assertEqual(sp.HISTORY_FILE.read_bytes(), saved)
        self.import_prints([record(rid, (7, 3.0)), record(rid, (8, 4.0)),
                            record(rid + "b", (7, 5.0))])
        self.assertEqual(sp.HISTORY_FILE.read_bytes(), saved)
