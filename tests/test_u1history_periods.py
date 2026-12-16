"""Confirmed U1 rows in Stats across a year boundary and a settings change."""
import hashlib
import json
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, _ = load()
SERVER = "https://stock.invalid/shop"


class ReceiptPeriods(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        path = root / "u1control" / "prints.json"
        path.parent.mkdir()
        turn = time.mktime((2026, 1, 1, 0, 0, 0, 0, 0, -1))
        self.settings = {"book_usage": "ask", "spoolman_url": SERVER, "stats": {"cur": "eur"}}
        for name, value in (("HISTORY_FILE", root / "history.json"), ("USAGE_FILE", root / "usage.json"),
                            ("_orca_data_dir", lambda: root), ("get_settings", lambda: self.settings)):
            self.enterContext(mock.patch.object(sp, name, value))
        clock = self.enterContext(mock.patch.object(sp._stats, "time", wraps=time))
        clock.time.return_value = turn + 3600
        self.enterContext(mock.patch.dict(sp._peer, u1_prints=None))
        self.enterContext(mock.patch.dict(sp._spool_cache))
        for name in ("usage_save", "spoolman_use", "spoolman_unuse", "_spoolman_open"):
            self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
        self.turn = turn
        self.key = hashlib.sha256(b"http://unit.invalid\0part.gcode").hexdigest()
        record = {"id": "1" * 32, "server": hashlib.sha256(SERVER.encode()).hexdigest(), "job_key": self.key,
                  "started_at": turn - 3600, "finished_at": turn + 1, "file": "part.gcode",
                  "slots": [{"head": i, "spool": 7, "grams": g} for i, g in enumerate((15, 20))]}
        path.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": [record]}))

    def read(self, url=SERVER, spools=()):
        self.settings["spoolman_url"] = url
        sp.current_origin()
        sp._spool_cache.update(url=url, time=time.monotonic(), spools=list(spools))
        sp.note_u1_prints()
        return sp.stats_data("year")

    def test_changed_weight_reserves_the_exact_cost_for_a_later_head(self):
        live = {"id": "live", "printer_id": "auto-unit", "origin": SERVER, "u1_key": self.key,
                "start": self.turn - 3600, "time": self.turn - 2, "result": "finished",
                "rows": [{"spool": 7, "grams": 20, "cost": .4}, {"spool": 7, "grams": 30, "cost": .6}]}
        sp.HISTORY_FILE.write_text(json.dumps([live]))
        data = self.read()
        self.assertEqual((data["prints"], data["grams"], data["cost"]), (1, 35, .4))
        self.assertEqual([r["cost"] for r in data["history"][0]["rows"]], [None, .4])
        data = self.read(spools=[{"id": 7, "price": 50, "initial_weight": 1000}])
        self.assertEqual([r["cost"] for r in data["history"][0]["rows"]], [.75, .4])

    def test_restored_receipt_stays_visible_with_the_same_default_port(self):
        self.assertEqual(self.read()["prints"], 1)
        self.assertEqual(self.read("https://stock.invalid:443/shop")["grams"], 35)
        self.assertEqual(self.read("https://stock.invalid:444/shop")["prints"], 0)
        self.assertEqual(self.read("https://stock.invalid/other")["prints"], 0)
        self.assertFalse(sp.USAGE_FILE.exists())
