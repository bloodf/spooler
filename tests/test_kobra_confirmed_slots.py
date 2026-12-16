"""Kobra can confirm more slots of the same finished print on a later heartbeat."""

import json
import os
import tempfile
import unittest
from copy import deepcopy
from math import fsum
from pathlib import Path
from unittest import mock

from plugin_loader import load

HERE = "http://store.invalid"
AWAY = "http://other.invalid"
RID = "fd9b47114c4a4f83a0e6534078c239d5"
A = {"slot": 0, "spool": 31, "grams": 1.23}
B = {"slot": 2, "spool": 84, "grams": 0.07}
C = {"slot": 1, "spool": 72, "grams": 0.04}
FREE = {"slot": 31, "spool": None, "grams": 5}


def record(*slots, **changes):
    return {"confirmed_slots": True, "id": RID, "finished_at": 1_800_000_000,
            "file": "parts/cube.gcode", "printer": "Workshop", "model": "Kobra X",
            "spoolman": HERE, "slots": list(slots), **changes}


class ConfirmedSlots(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.path = self.root / "kobracontrol" / "prints.json"
        self.path.parent.mkdir()
        self.history = self.root / "history.json"
        self.mirror = self.root / "history.json.bak"
        self.stamp = 1000
        self.settings = {"spoolman_url": HERE, "stats": {"cur": "gbp"}}
        self.sp = self.window()

    def window(self):
        sp, _ = load()
        for name, value in (("_orca_data_dir", lambda: self.root), ("get_settings", lambda: self.settings),
                            ("HISTORY_FILE", self.history), ("USAGE_FILE", self.root / "usage.json")):
            self.enterContext(mock.patch.object(sp, name, value))
        for name in ("plate_spools", "load_spools", "_spoolman_open", "spoolman_use", "spoolman_unuse",
                     "usage_book", "usage_undo", "usage_save"):
            guard = self.enterContext(mock.patch.object(sp, name, side_effect=AssertionError(name)))
            self.addCleanup(guard.assert_not_called)
        sp._spool_cache.update(url=sp.current_origin()[0], spools=[
            {"id": sid, "initial_weight": 1000, "price": 20, "filament": {"name": "Old", "material": "PLA"}}
            for sid in (31, 72, 84)])
        return sp

    def publish(self, *records, edit=lambda text: text):
        doc = {"schema": "kobracontrol-prints", "version": 1, "prints": records}
        self.stamp += 1
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(edit(json.dumps(doc)), encoding="utf-8")
        os.utime(tmp, (self.stamp, self.stamp))
        tmp.replace(self.path)

    def files(self):
        return [(p.read_bytes(), p.stat().st_mtime_ns) for p in (self.history, self.mirror)]

    def test_two_windows_replay_cumulative_confirmations_and_stale_snapshots(self):
        other = self.window()
        stock = deepcopy(self.sp._spool_cache["spools"])
        for slots, total in (((A,), 1.23), ((B, A), 1.30), ((C, A, B), 1.34)):
            self.publish(record(*slots, FREE))
            before = other._peer["prints"]
            with self.sp._usage_lock:
                other.note_kobra_prints()
                self.assertEqual(other._peer["prints"], before)
            self.sp.note_kobra_prints()
            saved = self.files()
            self.assertEqual(saved[0][0], saved[1][0])
            with mock.patch.object(other, "_save_history", side_effect=AssertionError("replay")):
                other.note_kobra_prints()
                self.publish(record(FREE, *reversed(slots)))
                other.note_kobra_prints()
            self.assertEqual(self.files(), saved)
            with mock.patch.object(other, "plate_spools", return_value=[]):
                data = other.stats_data("all")
            self.assertEqual(data["prints"], 1)
            self.assertAlmostEqual(fsum(r["grams"] for r in data["history"][0]["rows"]), total)
            self.assertEqual(self.sp._spool_cache["spools"], stock)
        self.publish(record(A))
        self.window().note_kobra_prints()
        self.assertEqual(self.files(), saved)
        self.assertFalse(self.sp.USAGE_FILE.exists())

    def test_equal_weights_on_one_spool_keep_their_own_details_after_restart(self):
        late = dict(A, slot=31)
        self.publish(record(late))
        self.sp.note_kobra_prints()
        old, = self.sp.hist_raw()
        old["extra"] = "keep"
        original, = old["rows"]
        original["extra"] = [1, None]
        self.history.write_text(json.dumps([old]), encoding="utf-8")
        reopened = self.window()
        reopened._spool_cache["spools"][0].update(price=50, filament={"name": "New", "material": "PETG"})
        self.publish(record(A, late))
        reopened.note_kobra_prints()
        entry, = reopened.hist_raw()
        self.assertEqual(entry["extra"], "keep")
        self.assertEqual(len(entry["rows"]), 2)
        first, last = entry["rows"]
        self.assertEqual((first["slot"], first["cost"], first["material"]), (0, 0.0615, "PETG"))
        self.assertEqual((last["slot"], last["cost"], last["material"]), (31, 0.0246, "PLA"))
        self.assertEqual(last, original)

    def test_unlinked_then_wait_for_local_cache_and_retry_a_failed_write(self):
        self.publish(record(FREE))
        self.sp.note_kobra_prints()
        self.assertFalse(self.history.exists())
        self.sp._spool_cache["url"] = AWAY
        self.publish(record(FREE, A))
        self.sp.note_kobra_prints()
        self.assertFalse(self.history.exists())
        self.sp._spool_cache["url"] = HERE
        self.sp.note_kobra_prints()
        self.assertTrue(self.history.exists())
        saved = self.files()
        self.stamp -= 1   # same file time on a coarse filesystem
        self.publish(record(A, FREE, C))
        with mock.patch.object(self.sp, "_save_history", side_effect=OSError("busy")):
            self.sp.note_kobra_prints()
        self.assertEqual(self.files(), saved)
        self.sp.note_kobra_prints()
        self.assertEqual(len(self.sp.hist_raw()[0]["rows"]), 2)

    def test_switching_sources_never_lends_a_price_or_changes_the_filter(self):
        self.publish(record(A))
        self.sp.note_kobra_prints()
        self.settings["spoolman_url"] = AWAY
        away = self.window()
        self.publish(record(B, A))
        away.note_kobra_prints()
        self.assertEqual(away.hist_here(away.hist_load()), [])
        self.settings["spoolman_url"] = HERE + ":80/"
        back = self.window()
        self.publish(record(A, B, C))
        back.note_kobra_prints()
        shown = back.hist_here(back.hist_load())
        self.assertEqual(len(shown), 1)
        self.assertEqual(shown[0]["origin"], HERE)
        self.assertEqual({r["slot"]: r["cost"] for r in shown[0]["rows"]}, {0: 0.0246, 1: 0.0008, 2: None})

    def test_conflicts_reject_the_entire_update_but_not_a_later_confirmation(self):
        self.publish(record(A, FREE))
        self.sp.note_kobra_prints()
        saved = self.files()
        for changes in ({"file": "else/cube.gcode"}, {"printer": "Other"}, {"model": "Other"},
                        {"finished_at": 1_800_000_001}, {"spoolman": AWAY},
                        {"slots": [B, dict(A, grams=1.24), FREE]}, {"slots": [B, dict(A, spool=84), FREE]},
                        {"slots": [B, A, dict(FREE, spool=72)]}, {"slots": [B, A, A, FREE]},
                        {"slots": [B, C, FREE]}):
            with self.subTest(changes=changes):
                self.publish(record(B, A, FREE, **changes))
                self.sp.note_kobra_prints()
                self.assertEqual(self.files(), saved)
        self.publish(record(B, A, FREE))
        self.sp.note_kobra_prints()
        self.assertEqual(len(self.sp.hist_raw()[0]["rows"]), 2)

    def test_no_promotion_of_a_legacy_entry_or_guessing_between_owners(self):
        legacy = record(A)
        del legacy["confirmed_slots"]
        for pair in ((legacy, record(B)), (record(B), legacy), (record(A), record(B)),
                     (record(A), record(B, id=RID.upper())), (record(A), {"id": RID})):
            self.publish(*pair)
            self.sp.note_kobra_prints()
            self.assertFalse(self.history.exists())
        self.publish(legacy)
        self.sp.note_kobra_prints()
        saved = self.files()
        self.publish(record(A, B))
        self.sp.note_kobra_prints()
        self.assertEqual(self.files(), saved)
        self.assertNotIn("slot", self.sp.hist_raw()[0]["rows"][0])

    def test_mixed_batch_preserves_legacy_and_rejects_a_later_legacy_alias(self):
        legacy = record(C, id="legacy")
        del legacy["confirmed_slots"]
        self.publish(record(A), legacy)
        with mock.patch.object(self.sp, "_save_history", wraps=self.sp._save_history) as save:
            self.sp.note_kobra_prints()
        save.assert_called_once()
        before = self.files()
        self.publish(dict(legacy, id=RID.upper()), dict(legacy, slots=[B]))
        self.sp.note_kobra_prints()
        self.assertEqual(self.files(), before)
        self.publish(record(A, B), legacy)
        self.sp.note_kobra_prints()
        hist = {e["id"]: e["rows"] for e in self.sp.hist_raw()}
        self.assertEqual(set(hist), {"kobra-legacy", "kobra-" + RID})
        self.assertEqual([r["grams"] for r in hist["kobra-legacy"]], [0.04])
        self.assertEqual([r["grams"] for r in hist["kobra-" + RID]], [1.23, 0.07])

    def test_a_failed_owner_read_cannot_let_a_legacy_record_overwrite_a_confirmation(self):
        self.publish(record(A))
        self.sp.note_kobra_prints()
        saved = self.files()
        legacy = record(C)
        del legacy["confirmed_slots"]
        self.publish(legacy)
        read = self.sp._history_from_disk
        with mock.patch.object(self.sp, "_history_from_disk", side_effect=[OSError("busy"), read(repair=False)]):
            self.sp.note_kobra_prints()
        self.sp.note_kobra_prints()
        self.assertEqual(self.files(), saved)

    def test_ambiguous_local_spool_waits_for_a_unique_price(self):
        self.publish(record(A))
        self.sp.note_kobra_prints()
        saved = self.files()
        self.publish(record(A, B))
        stock = self.sp._spool_cache["spools"]
        with mock.patch.dict(self.sp._spool_cache, spools=stock + [dict(stock[-1], price=600)]):
            self.sp.note_kobra_prints()
        self.assertEqual(self.files(), saved)
        self.sp.note_kobra_prints()
        self.assertEqual([r["cost"] for r in self.sp.hist_raw()[0]["rows"]], [0.0246, 0.0014])

    def test_numeric_and_text_aliases_cannot_supply_a_confirmed_price(self):
        self.publish(record(A, B))
        stock = self.sp._spool_cache["spools"]
        for sid in ("84", 84.0):
            with self.subTest(sid=repr(sid)), mock.patch.dict(
                    self.sp._spool_cache, spools=stock + [dict(stock[-1], id=sid, price=600)]):
                self.sp.note_kobra_prints()
                self.assertEqual(self.sp.hist_load(), [])
        self.sp.note_kobra_prints()
        self.assertEqual([r["cost"] for r in self.sp.hist_load()[0]["rows"]], [0.0246, 0.0014])

    def test_ambiguous_or_hidden_history_is_never_rebuilt_from_filtered_rows(self):
        self.publish(record(A))
        self.sp.note_kobra_prints()
        old, = self.sp.hist_raw()
        for raw in ([old, old], [old, {"id": old["id"]}], [dict(old, rows=old["rows"] * 2)],
                    [dict(old, rows=old["rows"] + [{"slot": 9}])]):
            self.history.write_text(json.dumps(raw), encoding="utf-8")
            saved = self.files()
            self.publish(record(A, B))
            self.sp.note_kobra_prints()
            self.assertEqual(self.files(), saved)

    def test_bad_marker_identity_or_position_never_falls_back_to_legacy(self):
        for changes in ({"confirmed_slots": 1}, {"confirmed_slots": False}, {"id": "a" * 33},
                        {"id": "z" * 32}, {"spoolman": ""}, {"printer": None}, {"finished_at": True}):
            self.assertIsNone(self.sp.kobra_entry(record(A, **changes)), changes)
        for bad in (dict(B, slot=-1), dict(B, slot=32), dict(B, slot=True), dict(B, slot=2.0),
                    dict(B, spool=0), dict(B, spool=True), dict(B, spool=2.5), dict(B, grams=True),
                    dict(B, grams=0), dict(B, grams=0.001), dict(B, grams=float("inf")), A, {}, None):
            self.assertIsNone(self.sp.kobra_entry(record(A, bad)), bad)

    def test_duplicate_json_fields_at_any_level_cannot_choose_a_confirmation(self):
        for field in ("version", "prints", "id", "confirmed_slots", "slots", "slot", "spool", "grams"):
            key = json.dumps(field) + ":"
            self.publish(record(A), edit=lambda text: text.replace(key, key + " null, " + key, 1))
            self.sp.note_kobra_prints()
            self.assertFalse(self.history.exists(), field)
