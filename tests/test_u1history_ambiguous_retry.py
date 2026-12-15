"""An ambiguous U1 publication can veto a pending receipt, but cannot start one."""
import json
import tempfile
import unittest
from decimal import Decimal
from pathlib import Path
from unittest import mock

from plugin_loader import load
from test_history_retry import SERVER, SPOOLS, receipt

reader, _ = load()
writer, _ = load()
FIRST = {"head": 0, "spool": 7, "grams": 15}
LATE = {"head": 1, "spool": 9, "grams": 20}
OTHER = {"head": 3, "spool": 7, "grams": 25}


class AmbiguousRetry(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = root / "u1control" / "prints.json"
        self.path.parent.mkdir()
        settings = {"book_usage": "ask", "spoolman_url": SERVER}
        for sp in (reader, writer):
            for name, value in (("HISTORY_FILE", root / "history.json"), ("USAGE_FILE", root / "usage.json"),
                                ("_orca_data_dir", lambda: root), ("get_settings", lambda: settings)):
                self.enterContext(mock.patch.object(sp, name, value))
            self.enterContext(mock.patch.dict(sp._peer, clear=True))
            self.enterContext(mock.patch.dict(sp._spool_cache))
            sp.current_origin()
            sp._spool_cache.update(url=SERVER, spools=[dict(s, price=20) for s in SPOOLS])
            for name in ("usage_save", "usage_book", "usage_undo", "plate_spools", "load_spools",
                         "_spoolman_open", "spoolman_call", "spoolman_use", "spoolman_unuse"):
                guard = self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
                self.addCleanup(guard.assert_not_called)

    def publish(self, *records):
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": records}))
        tmp.replace(self.path)
        reader.note_u1_prints()
        self.assertFalse(reader.USAGE_FILE.exists())

    def test_clean_confirmation_survives_rotation_after_an_ambiguous_publication(self):
        def window(start):
            return [receipt(n, n * 100, slots=[dict(FIRST, grams=2)]) for n in range(start, start + 200)]

        self.publish(receipt(slots=[FIRST]))
        previous = window(2)
        self.publish(*previous)
        before = reader.HISTORY_FILE.read_bytes()
        late = receipt(slots=[LATE])
        with writer._usage_lock:
            self.publish(late, receipt(slots=[OTHER]))
            self.publish(*previous[1:], late)
            self.assertEqual(reader.HISTORY_FILE.read_bytes(), before)
        self.publish(*window(202))
        saved = reader.HISTORY_FILE.read_bytes()
        writer.note_u1_prints()
        entries = writer.hist_here(writer.hist_load())
        rows = [r for e in entries for r in e["rows"]]
        self.assertEqual((len(entries), sum(r["grams"] for r in rows),
                          sum(Decimal(str(r["cost"])) for r in rows)), (401, 835, Decimal("16.70")))
        [target] = [e for e in entries if e["receipt"] == late["id"]]
        self.assertEqual([(r["head"], r["spool"], r["grams"], r["cost"]) for r in target["rows"]],
                         [(0, 7, 15, .3), (1, 9, 20, .4)])
        self.assertEqual(writer.HISTORY_FILE.read_bytes(), saved)
        self.assertEqual(writer.HISTORY_FILE.with_suffix(".json.bak").read_bytes(), saved)

    def test_only_an_already_pending_id_stays_blocked_in_either_order(self):
        with writer._usage_lock:
            self.publish(receipt(1, slots=[LATE]))
            # Only 1 was pending. 2 and 3 get a clean publication later. 4 never does.
            self.publish(*(receipt(n, slots=[row]) for n in range(1, 5)
                           for row in ((LATE, OTHER) if n % 2 else (OTHER, LATE))))
            self.publish(*(receipt(n, slots=[LATE]) for n in (1, 2, 3)))
        self.publish()
        entries = reader.hist_raw()
        self.assertCountEqual([e["receipt"] for e in entries], [receipt(2)["id"], receipt(3)["id"]])
        for entry in entries:
            self.assertEqual([r["head"] for r in entry["rows"]], [1])
