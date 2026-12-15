"""Edge cases for plate_check.py: empty plates, missing presets and colours, garbage slicer values,
None from the spool source, notice wording for every status, and the update check. No network."""

import json
import tempfile
import unittest
import urllib.error
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()


def spool(sid, grams, material="PLA", colour="FF0000", vendor="Bambu", name="PLA Basic", fid=1, **extra):
    return {"id": sid, "remaining_weight": grams, "initial_weight": 1000,
            "filament": {"id": fid, "name": name, "material": material, "color_hex": colour, "vendor": {"name": vendor}},
            **extra}


def slot(n=1, grams=10.0, preset="Bambu PLA Basic @BBL X1C", colour="#FF0000", material="PLA", vendor="Bambu", ams=True):
    return {"n": n, "grams": grams, "preset": preset, "colour": colour, "material": material, "vendor": vendor, "ams": ams}


class Ctx:
    def __init__(self, values):
        self.values = values

    def config_value(self, key):
        return self.values.get(key)


class ParsingTest(unittest.TestCase):
    def test_is_newer(self):
        self.assertTrue(sp.is_newer("v1.10.0", "1.9.9"))
        self.assertFalse(sp.is_newer("", "1.0"))
        self.assertFalse(sp.is_newer("garbage", "garbage"))
        self.assertTrue(sp.is_newer("1.0.0.1-beta2", "0.9"))

    def test_parse_usage(self):
        self.assertEqual(sp.parse_usage([]), [])
        self.assertEqual(sp.parse_usage(["; filament used [g] = 1.00, 2.50", "x", "; filament used [g] = 3.25, 0.00"]),
                         [3.25, 0.0])
        self.assertEqual(sp.parse_usage(["; filament used [g] = "]), [])

    def test_read_tail(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "a.gcode"
            path.write_bytes(b"x" * 10 + b"\n\xff\xfe\n; filament used [g] = 1.5\n")
            with mock.patch.object(sp, "TAIL_BYTES", 30):
                lines = sp.read_tail(str(path))
            self.assertEqual(lines[-1], "; filament used [g] = 1.5")
            path.write_bytes(b"")
            self.assertEqual(sp.read_tail(str(path)), [])

    def test_split_list(self):
        self.assertEqual(sp.split_list(None), [""])
        self.assertEqual(sp.split_list(""), [""])
        self.assertEqual(sp.split_list('"a;b";"";c'), ["a;b", "", "c"])
        self.assertEqual(sp.split_list("#000; #fff"), ["#000", "#fff"])
        self.assertEqual(sp.split_list(5), ["5"])

    def test_plate_slots_with_missing_config(self):
        slots = sp.plate_slots(Ctx({"filament_settings_id": '"Bambu PLA é"', "printer_model": None}), [1.5, 0.0])
        self.assertEqual(slots[0], {"n": 1, "grams": 1.5, "preset": "Bambu PLA é", "colour": "", "material": "",
                                    "vendor": "", "ams": False})
        self.assertEqual(slots[1]["preset"], "")
        self.assertEqual(sp.plate_slots(Ctx({}), []), [])
        self.assertTrue(sp.plate_slots(Ctx({"printer_model": "Bambu Lab X1"}), [1])[0]["ams"])


class MatchTest(unittest.TestCase):
    def test_vendor_and_garbage_spools(self):
        spools = [spool(1, 500), spool(2, 500, vendor="Sunlu"), spool(3, None), spool(4, 500, archived=True),
                  {"id": 5, "remaining_weight": 500, "filament": None}, spool(6, 500, vendor=None),
                  spool(7, 500, name="Support W"), spool(8, 500, colour=None)]
        self.assertEqual([s["id"] for s in sp.match_spools(slot(), spools)], [1])
        self.assertEqual([s["id"] for s in sp.match_spools(slot(vendor="Generic"), spools)], [1, 2, 6])
        self.assertEqual(sp.match_spools(slot(colour=""), spools), [])
        self.assertEqual(sp.match_spools(slot(material=""), spools), [])

    def test_sub_type_pick(self):
        a, b = spool(1, 500, name="PLA Basic"), spool(2, 500, name="PLA Matte")
        self.assertEqual(sp.sub_type_pick([a, b], "PLA_Matte"), [b])
        self.assertEqual(sp.sub_type_pick([a, b], None), [a, b])
        self.assertEqual(sp.sub_type_pick([a, b], "Other"), [a, b])
        self.assertEqual(sp.sub_type_pick([a], "PLA_Matte"), [a])


class GroupTest(unittest.TestCase):
    def check(self, slots, spools, margin=10):
        with mock.patch.object(sp, "loaded_spool_ids", return_value=set()):
            return [sp.check_group(g, spools, margin) for g in sp.group_slots(slots)]

    def test_only_an_ams_pools_identical_slots(self):
        """SPL-062 (owner): 300 g from slot 1 with four 100 g spools is short on a printer without an AMS."""
        spools = [spool(i, 100) for i in range(1, 5)]
        plate = [slot(1, 300.0, ams=False), slot(2, 0.0, ams=False), slot(3, 0.0, ams=False), slot(4, 0.0, ams=False)]
        self.assertEqual([r["status"] for r in self.check(plate, spools)], ["short"])
        ams = [dict(s, ams=True) for s in plate]
        self.assertNotEqual([r["status"] for r in self.check(ams, spools)], ["short"])

    def test_empty_plate(self):
        self.assertEqual(sp.group_slots([]), [])
        self.assertEqual(sp.group_slots([slot(grams=0.0)]), [])
        self.assertIsNone(sp.plate_notice([]))

    def test_statuses(self):
        self.assertEqual(self.check([slot(grams=100)], [spool(1, 500)])[0]["status"], "ok")
        self.assertEqual(self.check([slot(grams=100)], [spool(1, 105)])[0]["status"], "barely")
        short = self.check([slot(grams=100)], [spool(1, 50), spool(2, 400, location="Shelf")])
        self.assertEqual(short[0]["status"], "mixed")
        short = self.check([slot(grams=100)], [spool(1, 50)])[0]
        self.assertEqual((short["status"], short["swap"]), ("short", None))
        self.assertEqual(self.check([slot()], [])[0]["status"], "unknown")

    def test_swap_ignores_loaded_and_garbage(self):
        spools = [spool(1, 50), spool(2, 900), spool(3, 400), spool(4, "x"), spool(5, 900, archived=True)]
        with mock.patch.object(sp, "loaded_spool_ids", return_value={"1"}), mock.patch.object(sp, "use_first_id", return_value={}):
            self.assertEqual(sp.swap_spool([spools[0]], spools, 300)["id"], 3)
            self.assertIsNone(sp.swap_spool([{"filament": None}], spools, 300))

    def test_loaded_spool_ids(self):
        snap = {"printers": [{"units": [{"trays": [{"spool": 7}, {"spool": None}, {}]}], "ext": None},
                             {"units": [], "ext": {"spool": 0}}]}
        with mock.patch.object(sp, "printers_cfg", return_value=[{"units": [{"slots": [3, None, ""]}]}]), \
             mock.patch.object(sp, "live_snapshot", return_value=snap):
            self.assertEqual(sp.loaded_spool_ids(), {"3", "7", "0"})

    def test_dry_check(self):
        self.assertIsNone(sp.dry_check({"filament": None}))


def result(status, n=(1,), pool=1, matches=1, need=100.0, have=500.0, worst=500.0, **extra):
    r = {"slot": slot(n[0]), "slots": list(n), "need": need, "margin": 10, "pool": pool, "matches": matches,
         "status": status, "ams": True, "ids": [1], **extra}
    if status != "unknown":
        r.update(have=have, worst=worst, padded=need * 1.1)
    return r


class NoticeTest(unittest.TestCase):
    def test_every_status_together(self):
        swap = {"id": 9, "remaining_weight": 800, "filament": {"name": "PLA Basic", "vendor": {"name": "Bambu"}}}
        results = [result("short", have=50, swap=swap), result("short", n=(2, 3), pool=2, matches=1, have=50, worst=50,
                                                               swap=dict(swap, location="Shelf A")),
                   result("mixed", worst=50), result("mixed", n=(4, 5), pool=2, matches=3, worst=60),
                   result("barely", have=105), result("ok", dry={"days": 1})]
        kind, text = sp.plate_notice(results, "About $1.00 of filament.")
        self.assertEqual(kind, "warning")
        for part in ("not enough filament loaded in the AMS.", "Swap in spool Bambu PLA Basic (800 g)",
                     "(Shelf A, 800 g)", "Also check:", "Also barely enough:", "only 1 of 2 matching spools",
                     "the 2 fullest of 3", "was last dried 1 day ago", "About $1.00"):
            self.assertIn(part, text)

    def test_mixed_and_barely_without_short(self):
        kind, text = sp.plate_notice([dict(result("mixed", worst=50), ams=False), result("barely", have=105)])
        self.assertIn("not enough filament may be loaded", text)
        kind, text = sp.plate_notice([result("barely", have=105, dry={"days": None})])
        self.assertIn("barely enough filament.", text)
        self.assertIn("has no drying date", text)

    def test_ok_and_unknown(self):
        many = [result("ok", n=(i,)) for i in range(1, 5)]
        self.assertIn("slots 1, 2, 3 and 4", sp.plate_notice(many)[1])
        text = sp.plate_notice([result("unknown", n=(1, 2), pool=2, matches=0)])[1]
        self.assertIn("no spool found for slots 1 and 2", text)
        self.assertIn("they weren't checked", text)
        text = sp.plate_notice([result("ok", pool=3, matches=2, n=(1, 2, 3)), result("unknown")])[1]
        self.assertIn("No spool found", text)
        self.assertNotIn("quantity OK.", text)
        self.assertIn("quantity OK for slots 1, 2 and 3", text)
        self.assertIn("days ago", sp.dry_part(result("ok", dry={"days": 3}, name="")))

    def test_labels_without_preset(self):
        r = result("ok", name="")
        r["slot"] = slot(preset="", vendor="", material="", colour="")
        self.assertEqual(sp.slot_label(r), "slot 1 ()")
        r["slot"] = slot(preset="@BBL", vendor="Sunlu", material="PLA", colour="")
        self.assertEqual(sp.slot_label(r), "slot 1 (Sunlu PLA)")

    def test_cost_sentence(self):
        self.assertEqual(sp.cost_sentence([{"cost": None}, {}], "EUR"), "")
        self.assertIn("About", sp.cost_sentence([{"cost": 1.0}, {"cost": 0.5}], "EUR"))


class FitTextTest(unittest.TestCase):
    def test_fit(self):
        self.assertEqual(sp.fit_text("short", 10), "short")
        self.assertEqual(sp.fit_text("x" * 20, 10), "x" * 9 + "…")
        self.assertEqual(sp.fit_text("One. Two. Three.", 15), "One. Two. Thre\u2026")   # no room even for a note
        self.assertEqual(sp.fit_text("One sentence. Two sentence. Three sentence. Four.", 40),
                         "One sentence. (+3 more, see the log)")
        with mock.patch.object(sp, "text_language", return_value="zh-CN"):
            fitted = sp.fit_text("\u4e00\u3002\u4e8c\u3002" * 20, 30)
        self.assertTrue(fitted.startswith("\u4e00\u3002\u4e8c\u3002"))
        self.assertLessEqual(len(fitted), 30)


class RepeatAndPushTest(unittest.TestCase):
    def test_is_repeat_expires(self):
        sp._recent.clear()
        with mock.patch.object(sp.time, "monotonic", return_value=1000.0):
            self.assertFalse(sp.is_repeat("a"))
            self.assertTrue(sp.is_repeat("a"))
        with mock.patch.object(sp.time, "monotonic", return_value=1000.0 + sp.REPEAT_SECS + 1):
            self.assertFalse(sp.is_repeat("a"))
        sp._recent.clear()

    def push(self, ui, kind="warning"):
        with mock.patch.object(orca.host, "ui", ui):
            return sp.push_notice(kind, "Hi.")

    def test_push_variants(self):
        calls = []
        ui = mock.Mock(spec=["push_notification", "RegularNotificationLevel"], RegularNotificationLevel="R",
                       push_notification=lambda *a: calls.append(a))
        self.assertTrue(self.push(ui, "info"))
        self.assertEqual(calls, [("R", "Hi.")])

        def text_first(text, level):
            if text == "W":
                raise TypeError
            calls.append((text, level))
        ui = mock.Mock(spec=["push_notification", "WarningNotificationLevel"], WarningNotificationLevel="W",
                       push_notification=text_first)
        self.assertTrue(self.push(ui))
        self.assertEqual(calls[-1], ("Hi.", "W"))

    def test_push_refused(self):
        ui = mock.Mock(spec=["push_notification", "WarningNotificationLevel"], WarningNotificationLevel="W",
                       push_notification=mock.Mock(side_effect=TypeError))
        self.assertFalse(self.push(ui))
        ui = mock.Mock(spec=["push_notification", "WarningNotificationLevel"], WarningNotificationLevel="W",
                       push_notification=mock.Mock(side_effect=RuntimeError))
        self.assertFalse(self.push(ui))
        self.assertFalse(self.push(mock.Mock(spec=[])))


class PlateFlowTest(unittest.TestCase):
    def setUp(self):
        patch = mock.patch.dict(sp._plate, {"payload": None, "slots": [], "margin": 10, "page": None})
        patch.start()
        self.addCleanup(patch.stop)

    def test_plate_spools(self):
        with mock.patch.dict(sp._spool_cache, {"url": "u", "time": 1e18, "spools": [1]}), \
             mock.patch.object(sp.time, "monotonic", return_value=1e18):
            self.assertEqual(sp.plate_spools("u"), [1])
        with mock.patch.dict(sp._spool_cache, {"url": "other", "time": 0.0}), \
             mock.patch.object(sp, "load_spools", return_value={"ok": False}):
            self.assertIsNone(sp.plate_spools("u"))
        with mock.patch.dict(sp._spool_cache, {"url": "other", "time": 0.0}), mock.patch.object(sp, "current_origin", return_value=("u", 1)), \
             mock.patch.object(sp, "load_spools", return_value={"ok": True, "spools": [spool(1, 5), spool(2, 5, archived=True)]}):
            self.assertEqual([s["id"] for s in sp.plate_spools("u")], [1])

    def test_check_plate_without_source(self):
        with mock.patch.object(sp, "spool_key", return_value=""):
            notice, results = sp.check_plate([slot()], 10)
        self.assertIn("no Spoolman address", notice[1])
        self.assertIsNone(results)
        with mock.patch.object(sp, "spool_key", return_value="u"), mock.patch.object(sp, "plate_spools", return_value=None):
            notice, results = sp.check_plate([slot()], 10, fresh=True)
        self.assertIn("couldn't reach", notice[1])

    def test_check_plate_with_cost(self):
        with mock.patch.object(sp, "spool_key", return_value="u"), \
             mock.patch.object(sp, "plate_spools", return_value=[spool(1, 500, price=20)]), \
             mock.patch.object(sp, "stats_currency", return_value="EUR"):
            notice, results = sp.check_plate([slot(grams=100)], 10)
        self.assertEqual(results[0]["status"], "ok")
        self.assertIn("About", notice[1])

    def test_rows_for_every_status(self):
        rows = sp.plate_rows([result("ok"), result("ok", matches=2, n=(1, 2), pool=2), result("ok", matches=3, worst=200),
                              result("mixed", worst=50), result("short", have=0.0, need=5.0), result("barely", have=105),
                              result("unknown", n=(1, 2), pool=2, matches=0)])
        self.assertEqual([r["headline"] for r in rows],
                         ["Quantity OK", "Quantity OK", "Quantity OK", "Check the spool", "Not enough", "Barely enough",
                          "Not checked"])
        self.assertIn("leaves", rows[0]["detail"])
        self.assertIn("across 2 spools", rows[1]["detail"])
        self.assertIn("at least", rows[2]["detail"])
        self.assertEqual(rows[4]["fill"], 0.0)
        self.assertEqual((rows[6]["fill"], rows[6]["need_pct"]), (0.0, 1.0))

    def test_show_send_clear_recheck(self):
        page = mock.Mock()
        sp._plate["page"] = page
        sp.show_plate([slot()], 10, [result("ok")])
        self.assertEqual(page.post_message.call_args[0][0]["type"], "plate")
        sp.clear_plate()
        self.assertEqual(page.post_message.call_args[0][0], {"type": "plate_clear"})
        page.post_message.side_effect = RuntimeError("closed")
        sp.send_plate_message({"type": "x"})   # never raises
        sp._plate["page"] = None
        sp.send_plate(None)
        sp._plate["slots"] = []
        with mock.patch.object(sp, "check_plate") as check:
            sp.recheck()
        check.assert_not_called()
        sp._plate["slots"] = [slot()]
        with mock.patch.object(sp, "check_plate", side_effect=RuntimeError("x")):
            sp.recheck()
        with mock.patch.object(sp, "check_plate", return_value=(None, [result("ok")])):
            sp.recheck()
        self.assertEqual(sp._plate["payload"]["rows"][0]["status"], "ok")

    def test_run_check(self):
        sp._recent.clear()
        with mock.patch.object(sp.time, "sleep"), mock.patch.object(sp, "check_plate", return_value=(("info", "Hi."), None)), \
             mock.patch.object(sp, "push_notice") as push:
            sp.run_check([slot()], 10)
            sp.run_check([slot()], 10)
        push.assert_called_once_with("info", "Hi.")
        with mock.patch.object(sp.time, "sleep"), mock.patch.object(sp, "check_plate", side_effect=RuntimeError):
            sp.run_check([slot()], 10)
        sp._recent.clear()


class ReleaseAndLinksTest(unittest.TestCase):
    def release(self, answer=None, error=None):
        resp = mock.MagicMock()
        resp.__enter__.return_value.read.return_value = json.dumps(answer).encode()
        with mock.patch.object(sp.urllib.request, "urlopen", return_value=resp, side_effect=error):
            return sp.get_release()

    def test_release(self):
        page = "https://github.com/bloodf/spooler/releases/tag/v1.2.3"
        self.assertEqual(self.release({"tag_name": "v1.2.3", "html_url": page}), {"ok": True, "version": "1.2.3", "url": page})
        # SPL-104: anything else (not text, another site) opens nothing
        for odd in ("u", ["x"], "https://evil.example/bloodf/spooler/releases/", None):
            self.assertEqual(self.release({"tag_name": "v1.2.3", "html_url": odd})["url"], "")
        self.assertFalse(self.release([1])["ok"])
        self.assertIn("No published release", self.release(error=urllib.error.HTTPError("u", 404, "x", {}, None))["error"])
        self.assertIn("503", self.release(error=urllib.error.HTTPError("u", 503, "x", {}, None))["error"])
        self.assertFalse(self.release(error=urllib.error.URLError("down"))["ok"])
        self.assertEqual(self.release(error=KeyError("k"))["error"], "'k'")

    def test_open_url(self):
        with mock.patch.object(sp.webbrowser, "open", return_value=True), mock.patch.object(sp.sys, "platform", "darwin"):
            self.assertTrue(sp.open_url("https://x"))
        with mock.patch.object(sp.webbrowser, "open", return_value=False), mock.patch.object(orca.host, "ui") as ui, \
             mock.patch.object(sp.sys, "platform", "linux"):   # not win32: that tries os.startfile first
            self.assertFalse(sp.open_url("https://x"))
        self.assertIn("Open this address yourself", ui.message.call_args[0][0])
        with mock.patch.object(sp.webbrowser, "open", side_effect=RuntimeError("boom")), mock.patch.object(orca.host, "ui") as ui, \
             mock.patch.object(sp.sys, "platform", "linux"):
            self.assertFalse(sp.open_url("https://x"))
        self.assertIn("boom", ui.message.call_args[0][0])

    def test_open_url_windows(self):
        with mock.patch.object(sp.sys, "platform", "win32"), \
             mock.patch.object(sp.os, "startfile", create=True, return_value=None) as start:
            self.assertTrue(sp.open_url("https://x"))
        start.assert_called_once()
        with mock.patch.object(sp.sys, "platform", "win32"), \
             mock.patch.object(sp.os, "startfile", create=True, side_effect=OSError), \
             mock.patch.object(sp.webbrowser, "open", return_value=True) as web:
            self.assertTrue(sp.open_url("https://x"))
        web.assert_called_once()

    def test_open_search(self):
        with mock.patch.object(sp, "open_url") as open_:
            for query in (None, "", "   ", 5):
                sp.open_search(query)
            open_.assert_not_called()
            sp.open_search(" PLA é & co ")
        self.assertIn("PLA+%C3%A9+%26+co", open_.call_args[0][0])


if __name__ == "__main__":
    unittest.main()
