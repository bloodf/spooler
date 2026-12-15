"""A confirmed row is handed to the history with the catalogue as it is *now*. When two active spools share the id,
neither may name or price it: the history takes only a unique active spool (peers._history_spools), whichever
order the copies come in, and what it already holds for the row stays.

Three paths hand the history a spool list: usage_finish -> _record (a print another tool booked, U1 receipt first),
stats.usage_resolve("applied") and editor.usage_book (another row's booking rewrites the whole entry)."""
import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, _ = load()
SERVER, HOST, DEV = "https://stock.invalid", "http://u1.invalid:7125", "auto-u1"
RECEIPT_ID = f"{7:032x}"
GREEN, BLUE = "00B543", "2545DC"


def spool(sid, name, price, material="PETG", colour=BLUE, **more):
    return {"id": sid, "price": price, "initial_weight": 1000, "remaining_weight": 800, "location": "",
            "filament": {"name": name, "material": material, "color_hex": colour, "vendor": {"name": "V"}}, **more}


GREEN_73 = spool(73, "Green", 21, "PLA", GREEN)    # 10 g -> 0.21
ALPHA, BETA = spool(19, "Alpha", 20), spool(19, "Beta", 60)
OTHER = spool(7, "Other", 30, "PLA", GREEN)
ORDERS = (("alpha-first", [ALPHA, BETA]), ("beta-first", [BETA, ALPHA]))


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


class Base(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.settings = {"book_usage": "auto", "spool_source": "spoolman", "spoolman_url": SERVER}
        self.catalogue, self.clock, self.stock = [], 1, []

        def refused(name):
            def deny(*a, **k):
                self.stock.append(name)
                raise AssertionError(f"stock operation {name}")
            return deny
        for key, value in (("HISTORY_FILE", self.root / "history.json"), ("USAGE_FILE", self.root / "usage.json"),
                           ("_orca_data_dir", lambda: self.root), ("get_settings", lambda: self.settings),
                           ("plate_spools", lambda url: sp.active_spools(self.catalogue)),
                           ("_local", {DEV: {"link": {"ip": HOST, "kind": "moonraker"}}}),
                           ("_moon_found", {DEV: {"u1": True}})):
            self.enterContext(mock.patch.object(sp, key, value))
        for name in ("spoolman_call", "spoolman_use", "spoolman_unuse", "usage_undo"):
            self.enterContext(mock.patch.object(sp, name, refused(name)))
        self.enterContext(mock.patch.object(sp._sources, "_spoolman_open", refused("_spoolman_open")))
        self.enterContext(mock.patch.dict(sp._spool_cache, url="", time=0.0, spools=[]))
        self.enterContext(mock.patch.dict(sp._peer, u1_prints=None))
        _, self.generation = sp.current_origin()

    def stock_list(self, catalogue):
        self.catalogue = catalogue
        self.clock += 1
        sp._spool_cache.update(url=SERVER, time=self.clock, spools=copy.deepcopy(catalogue))

    def history(self):
        return [[(r["spool"], r["grams"], r["label"], r["cost"]) for r in e["rows"]] for e in sp.hist_load()]

    def stats_total(self):
        costs = [r["cost"] for e in sp.hist_here(sp.hist_load()) for r in e["rows"] if isinstance(r.get("cost"), (int, float))]
        return round(sum(costs), 4) if costs else None


# Head keys count from 0, a file slot n is key + 1: T1/T3 are keys 0 and 2 (n 1 and 3), T2/T4 keys 1 and 3 (n 2 and 4).
T1_T3, T2_T4 = (0, 2), (1, 3)


class ReceiptFirst(Base):
    """U1 Control's receipt is noted first; the live finish of the same print arrives while the id of the second head
    (19, known only to the head proof) is repeated. The first head is linked on its tray (73) and keeps its name and price."""

    def run_of(self, heads):
        first, second = heads
        job = {"name": "one", "file": "gcodes/Parts/ONE.gcode"}
        trays = [{"key": first, "tray_type": "PLA", "tray_color": GREEN + "FF", "spool_id": 73},
                 {"key": second, "tray_type": "PETG", "tray_color": BLUE + "FF"}]
        items = [{"n": first + 1, "grams": 10.0, "preset": "", "material": "PLA", "colour": GREEN},
                 {"n": second + 1, "grams": 20.0, "preset": "", "material": "PETG", "colour": BLUE}]
        run = {"id": "live-1", "printer": "Desk", "printer_id": DEV, "result": "finished", "pct": 100, "file": items,
               "trays": trays, "used": [first, second], "record": True, "start": 100, "name": "one", "job": job,
               "origin": SERVER, "ended": 162, "u1_tools": True, "u1_key": sp.job_key(DEV, job)}
        run["u1_heads"] = {"run": run["id"], "generation": self.generation, "printer": DEV, "ids": {str(second): 19}}
        return run

    def receipt(self, heads):
        first, second = heads
        path = self.root / "u1control" / "prints.json"
        path.parent.mkdir()
        rec = {"id": RECEIPT_ID, "server": digest(SERVER), "job_key": digest(HOST + "\0parts/one.gcode"),
               "started_at": 100, "finished_at": 160, "printer": "Desk", "file": "one.gcode",
               "slots": [{"head": first, "spool": 73, "grams": 10.0}, {"head": second, "spool": 19, "grams": 20.0}]}
        path.write_text(json.dumps({"schema": "u1control-prints", "version": 1, "prints": [rec]}))
        self.stock_list(self.catalogue)
        sp.note_u1_prints()

    def check(self, heads, repeated, named=("", None)):
        first, second = heads
        self.stock_list([GREEN_73, *repeated])
        self.receipt(heads)
        sp.usage_finish(self.run_of(heads), DEV, fetch=False)
        rows = [(r["head"], r["spool"], r["grams"], r["label"], r["cost"]) for r in sp.hist_load()[0]["rows"]]
        self.assertEqual(rows, [(first, 73, 10.0, "V Green", 0.21), (second, 19, 20.0, *named)])
        self.assertEqual(len(sp.hist_load()), 1)
        self.assertEqual(self.stats_total(), round(0.21 + (named[1] or 0), 2))
        self.assertEqual((self.stock, sp.usage_load()["prints"]), ([], []))

    def test_t1_t3_live_finish_names_no_repeated_id_alpha_first(self):
        self.check(T1_T3, ORDERS[0][1])

    def test_t1_t3_live_finish_names_no_repeated_id_beta_first(self):
        self.check(T1_T3, ORDERS[1][1])

    def test_t1_t3_a_unique_read_prices_the_second_head(self):
        self.check(T1_T3, [ALPHA], ("V Alpha", 0.4))

    def test_t2_t4_a_unique_read_prices_the_second_head(self):
        self.check(T2_T4, [ALPHA], ("V Alpha", 0.4))

    def test_t2_t4_live_finish_names_no_repeated_id_alpha_first(self):
        self.check(T2_T4, ORDERS[0][1])

    def test_t2_t4_live_finish_names_no_repeated_id_beta_first(self):
        self.check(T2_T4, ORDERS[1][1])


class Resolved(Base):
    """Rows confirmed while the catalogue was unavailable carry no booking_detail; the catalogue is back and repeats 19."""

    def seed(self, *rows):
        entry = {"id": "p1", "state": "pending", "origin": sp.origin_tag(SERVER), "time": 1.0, "name": "cube", "rows": list(rows)}
        sp.usage_save({"prints": [entry], "active": {}, "last": {}, "done": []})

    def row(self, slot, spool, state, **more):
        return {"slot": slot, "spool": spool, "grams": 5.0, "label": "", "state": state, "error": "", **more}

    def test_resolve_applied_does_not_name_a_repeated_id_and_keeps_the_other_rows(self):
        kept = {"label": "V Other", "material": "PLA", "colour": GREEN, "cost": 0.15}
        for first, repeated in ORDERS:
            with self.subTest(first=first):
                self.stock_list([OTHER, *repeated])
                self.seed(self.row(1, 19, "unknown"), self.row(2, 7, "booked", booking_detail=kept))
                self.assertEqual(sp.usage_resolve("p1", 1, "applied"), "")
                self.assertEqual(self.history(), [[(19, 5.0, "", None), (7, 5.0, "V Other", 0.15)]])
                self.assertEqual(self.stock, [])
                sp.HISTORY_FILE.unlink(missing_ok=True)

    def test_resolve_applied_keeps_what_the_history_already_holds_for_the_repeated_id(self):
        for first, repeated in ORDERS:
            with self.subTest(first=first):
                self.stock_list([ALPHA])   # a clean read earlier: the history was named and priced
                self.seed(self.row(1, 19, "booked", booking_detail=sp._history_detail({"grams": 5.0}, ALPHA)),
                          self.row(2, 19, "unknown", grams=3.0))
                sp.hist_note(sp.usage_load()["prints"][0], {19: ALPHA})
                self.assertEqual(self.history(), [[(19, 5.0, "V Alpha", 0.1)]])
                self.stock_list(repeated)
                self.assertEqual(sp.usage_resolve("p1", 2, "applied"), "")
                self.assertEqual(self.history(), [[(19, 5.0, "V Alpha", 0.1), (19, 3.0, "", None)]])
                sp.HISTORY_FILE.unlink(missing_ok=True)

    def test_booking_another_row_does_not_rename_a_confirmed_row_of_a_repeated_id(self):
        for first, repeated in ORDERS:
            with self.subTest(first=first):
                self.stock_list([OTHER, *repeated])
                self.seed(self.row(1, 19, "booked"), self.row(2, 7, "open"))
                uses = []
                with mock.patch.object(sp, "spoolman_use", lambda sid, grams: uses.append((sid, grams))):
                    self.assertEqual(sp.usage_book("p1", None), "")
                self.assertEqual(uses, [(7, 5.0)], "the confirmed row is never sent again")
                self.assertEqual(self.history(), [[(19, 5.0, "", None), (7, 5.0, "V Other", 0.15)]])
                self.assertEqual([r["state"] for r in sp.usage_load()["prints"][0]["rows"]], ["booked", "booked"])
                sp.HISTORY_FILE.unlink(missing_ok=True)

    def test_a_unique_id_is_still_named_by_every_path(self):
        self.stock_list([OTHER, ALPHA])
        self.seed(self.row(1, 19, "unknown"), self.row(2, 7, "open"))
        self.assertEqual(sp.usage_resolve("p1", 1, "applied"), "")
        self.assertEqual(self.history(), [[(19, 5.0, "V Alpha", 0.1)]])
        with mock.patch.object(sp, "spoolman_use", lambda sid, grams: None):
            self.assertEqual(sp.usage_book("p1", None), "")
        self.assertEqual(self.history(), [[(19, 5.0, "V Alpha", 0.1), (7, 5.0, "V Other", 0.15)]])


if __name__ == "__main__":
    unittest.main()
