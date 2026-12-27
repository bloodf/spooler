"""Refresh project from Spoolman (GitHub #235): matching, mixes, the plan, the refreshed copy and the opened-project
check. The project open in OrcaSlicer is never written; only the chosen settings change in the copy."""
import hashlib
import json
import os
import tempfile
import types
import unittest
import warnings
import zipfile
from pathlib import Path
from unittest import mock

from plugin_loader import load

sp, orca = load()

KEYS = {(1, ""): "Acme PLA Red", (2, ""): "Acme PETG Blue", (3, ""): "Dup", (4, ""): "Dup", (5, ""): "Gone PLA"}
SPOOLMAN = {(1, ""): {"filament_cost": "25", "filament_density": "1.24", "temperature_vitrification": "60"},
            (2, ""): {"filament_cost": "30", "filament_density": "1.27", "temperature_vitrification": "75"}}
FID = {key: sp.spooler_filament_id(key) for key in KEYS}
ALL = list(sp.FIELDS)

# One project, nine slots: two Spooler presets (by id, by name), a foreign preset, an ambiguous name, a fixed mix, a
# gradient mix, a mix with an unmatched filament, a Spooler id no longer made, and a filament no longer stocked.
PROJECT = {
    "filament_settings_id": ["Acme PLA Red", "Acme PETG Blue", "Generic PLA", "Dup", "Mix A", "Mix B", "Mix C", "Old", "Gone PLA"],
    "filament_ids": [FID[(1, "")], "", "GFL99", "", "", "", "", "SPL0000000000", FID[(5, "")]],
    "filament_colour": ["#FF0000", "#0000FF", "#FFFFFF", "#00FF00", "#AA00AA", "#AA00AA", "#777777", "#000000", "#123456"],
    "filament_is_mixed": ["0", "0", "0", "0", "1", "1", "1", "0", "0"],
    "filament_mixed_components": ["", "", "", "", "1,2", "1,2", "1,3", "", ""],
    "filament_mixed_sublayer_ratios": ["", "", "", "", "0.75,0.25", "", "", "", ""],
    "filament_mixed_gradient": ["0", "0", "0", "0", "0", "1", "0", "0", "0"],
    "filament_cost": ["20", "30", "15", "10", "22", "22", "22", "9", "9"],
    "filament_density": ["1.24", "1.25", "1.2", "1.2", "1.2", "1.2", "1.2", "1.2", "1.2"],
    "temperature_vitrification": ["55", "70", "50", "50", "50", "50", "50", "50", "50"],
    "layer_height": "0.2",
    "print_settings_id": "0.20mm Standard",
}
RED_PRESET = {"name": "Acme PLA Red", "inherits": "Generic PLA", "filament_cost": ["18"], "filament_density": ["1.24"],
              "temperature_vitrification": ["55"], "filament_settings_id": ["Acme PLA Red"]}
BLUE_PRESET = {"name": "Acme PETG Blue", "filament_cost": ["30"], "filament_density": ["1.25"], "temperature_vitrification": ["70"]}
GENERIC_PRESET = {"name": "Generic PLA", "filament_cost": ["15"]}


def entry(name, date=(2026, 1, 2, 3, 4, 6), compress=zipfile.ZIP_DEFLATED, attr=0o100644 << 16):
    info = zipfile.ZipInfo(name, date)
    info.compress_type, info.external_attr = compress, attr
    return info


def make_project(path, project=None, presets=(RED_PRESET, BLUE_PRESET, GENERIC_PRESET), extra=()):
    with zipfile.ZipFile(path, "w") as box:
        box.writestr(entry("[Content_Types].xml"), b"<Types/>")
        box.writestr(entry("3D/3dmodel.model"), b"<model>" + b"x" * 5000 + b"</model>")
        box.writestr(entry("Metadata/plate_1.png", compress=zipfile.ZIP_STORED, attr=0o100600 << 16), b"\x89PNG" + bytes(range(256)))
        box.writestr(entry("Metadata/project_settings.config"), json.dumps(project or PROJECT, indent=4).encode())
        for i, preset in enumerate(presets, 1):
            box.writestr(entry(f"Metadata/filament_settings_{i}.config"), json.dumps(preset, indent=4).encode())
        for name, data in extra:
            box.writestr(entry(name), data)
    return path


def values(key, filaments, spools):
    return dict(SPOOLMAN[key]) if key in SPOOLMAN else None


class Base(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="refresh-"))
        self.addCleanup(lambda: [p.unlink() for p in sorted(self.tmp.rglob("*"), reverse=True) if p.is_file()])
        patches = [mock.patch.dict(sp._filament_profiles._profiles, {"names": dict(KEYS)}),
                   mock.patch.object(sp, "slot_values", side_effect=values),
                   mock.patch.object(sp, "OUT_DIR", self.tmp / "refreshed"),
                   mock.patch.object(sp, "WORK_DIR", self.tmp / "work")]
        for p in patches:
            p.start()
            self.addCleanup(p.stop)

    def plan(self, project=None):
        return sp.plan(project or PROJECT, {"Acme PLA Red": RED_PRESET, "Acme PETG Blue": BLUE_PRESET}, [])


class MatchTest(Base):
    def test_by_id_or_unambiguous_name(self):
        by_id, by_name = sp.preset_index()
        self.assertEqual(sp.match_slot(FID[(1, "")], "whatever", by_id, by_name), ((1, ""), ""))
        self.assertEqual(sp.match_slot("", "Acme PETG Blue", by_id, by_name), ((2, ""), ""))
        self.assertEqual(sp.match_slot("", sp.PROFILE_PREFIX + "Acme PETG Blue", by_id, by_name), ((2, ""), ""))
        self.assertEqual(sp.match_slot(FID[(1, "")], "Acme PLA Red", by_id, by_name), ((1, ""), ""))

    def test_reasons(self):
        by_id, by_name = sp.preset_index()
        self.assertEqual(sp.match_slot("", "Dup", by_id, by_name), (None, "ambiguous"))
        # the id and the name point at different presets
        self.assertEqual(sp.match_slot(FID[(1, "")], "Acme PETG Blue", by_id, by_name), (None, "ambiguous"))
        self.assertEqual(sp.match_slot("SPL0000000000", "Old", by_id, by_name), (None, "missing"))
        self.assertEqual(sp.match_slot("GFL99", "Generic PLA", by_id, by_name), (None, "no_match"))


class PlanTest(Base):
    def test_physical_slots(self):
        rows = self.plan()["slots"]
        red, blue = rows[0], rows[1]
        self.assertEqual(red["fields"]["filament_cost"], {"old": "20", "new": "25", "why": "", "override": True, "changed": True})
        self.assertFalse(red["fields"]["filament_density"]["changed"])
        self.assertEqual((red["fields"]["temperature_vitrification"]["new"], red["colour"]), ("60", "FF0000"))
        self.assertEqual(blue["fields"]["filament_density"], {"old": "1.25", "new": "1.27", "why": "", "override": False, "changed": True})
        self.assertFalse(any(f["override"] for f in blue["fields"].values()))

    def test_skips_say_why(self):
        rows = self.plan()["slots"]
        self.assertEqual([r["skip"] for r in rows], ["", "", "no_match", "ambiguous", "", "", "mix_unmatched", "missing", "gone"])
        self.assertEqual(rows[6]["skip_slots"], [3])
        self.assertEqual([r["fields"] for r in rows if r["skip"]], [{}] * 5)

    def test_fixed_mix_is_ratio_weighted_with_the_lowest_softening_temperature(self):
        mix = self.plan()["slots"][4]
        self.assertEqual((mix["mix"], mix["gradient"]), ([1, 2], False))
        got = {f: v["new"] for f, v in mix["fields"].items()}
        self.assertEqual(got, {"filament_cost": "26.25", "filament_density": "1.2475", "temperature_vitrification": "60"})
        self.assertFalse(any(v["override"] for v in mix["fields"].values()))

    def test_gradient_mix_keeps_price_and_density(self):
        mix = self.plan()["slots"][5]
        self.assertTrue(mix["gradient"])
        self.assertEqual({f: (v["new"], v["why"], v["changed"]) for f, v in mix["fields"].items()},
                         {"filament_cost": (None, "gradient", False), "filament_density": (None, "gradient", False),
                          "temperature_vitrification": ("60", "", True)})

    def test_mix_ratios_as_orcaslicer_reads_them(self):
        self.assertEqual(sp._ratios("3,1", 2), [0.75, 0.25])
        self.assertEqual(sp._ratios("1", 2), [0.5, 0.5])          # wrong count: equal shares
        self.assertEqual(sp._ratios("0,-1,x", 3), [1 / 3] * 3)    # nothing positive: equal shares
        self.assertIsNone(sp._components("1,1", 3))
        self.assertIsNone(sp._components("0,2", 3))
        self.assertIsNone(sp._components("2,9", 3))
        self.assertIsNone(sp._components("a", 3))
        self.assertEqual(sp._components(" 3, 1 ", 3), [3, 1])

    def test_mix_of_a_mix_or_unreadable_is_skipped(self):
        project = json.loads(json.dumps(PROJECT))
        project["filament_mixed_components"][5] = "1,5"   # slot 5 is itself a mix
        project["filament_mixed_components"][6] = "nope"
        rows = self.plan(project)["slots"]
        self.assertEqual((rows[5]["skip"], rows[6]["skip"]), ("mix_bad", "mix_bad"))

    def test_serialized_config_reads_the_same(self):
        def serialize(key, value):
            if not isinstance(value, list):
                return value
            if key in sp.TEXT_LISTS:
                return ";".join(json.dumps(v) for v in value)
            return ",".join(value)
        flat = {k: serialize(k, v) for k, v in PROJECT.items()}
        self.assertEqual(sp.plan(flat, {}, [])["slots"][4], sp.plan(PROJECT, {}, [])["slots"][4])
        self.assertEqual(sp.differences(sp.plan(flat, {}, []), ALL), sp.differences(sp.plan(PROJECT, {}, []), ALL))

    def test_differences_count_the_chosen_fields(self):
        result = self.plan()
        # cost: red, mix A; density: blue, mix A; Tg: red, blue, mix A, mix B
        self.assertEqual(sp.differences(result, ["filament_cost"]), 2)
        self.assertEqual(sp.differences(result, ["filament_density"]), 2)
        self.assertEqual(sp.differences(result, ["temperature_vitrification"]), 4)
        self.assertEqual(sp.differences(result, ALL), 8)
        self.assertEqual(sp.differences(result, []), 0)

    def test_value_text(self):
        self.assertEqual(sp._value_text(26.25, "filament_cost"), "26.25")
        self.assertEqual(sp._value_text(1.0, "filament_density"), "1")
        self.assertEqual(sp._value_text(1.23456, "filament_density"), "1.2346")
        self.assertEqual(sp._value_text(59.6, "temperature_vitrification"), "60")
        self.assertTrue(sp._same_value("1.240", "1.24"))
        self.assertFalse(sp._same_value("", "1.24"))
        self.assertIsNone(sp._value_of("inf"))


class SpoolmanValuesTest(unittest.TestCase):
    def test_as_sync_presets_writes_them(self):
        filament = {"id": 1, "name": "PLA Red", "material": "PLA", "density": 1.24, "price": 25, "weight": 1000,
                    "color_hex": "FF0000", "vendor": {"name": "Acme"}, "extra": {}}
        out = sp.slot_values((1, ""), {1: filament}, [])
        self.assertEqual(out, {"filament_cost": "25", "filament_density": "1.24", "temperature_vitrification": None})
        self.assertIsNone(sp.slot_values((7, ""), {1: filament}, []))   # no spool in stock any more


class WriteTest(Base):
    def test_only_chosen_settings_change_in_a_new_copy(self):
        src = make_project(self.tmp / "Proj.3mf")
        before = hashlib.sha256(src.read_bytes()).hexdigest()
        dst = self.tmp / "refreshed" / "out.3mf"
        count = sp.write_refreshed(src, dst, self.plan(), ["filament_cost", "temperature_vitrification"])
        self.assertEqual(count, 6)
        self.assertEqual(hashlib.sha256(src.read_bytes()).hexdigest(), before)   # the original is untouched
        with zipfile.ZipFile(src) as old, zipfile.ZipFile(dst) as new:
            self.assertEqual(old.namelist(), new.namelist())   # same files, same order
            for a, b in zip(old.infolist(), new.infolist()):
                self.assertEqual((a.compress_type, a.date_time, a.external_attr), (b.compress_type, b.date_time, b.external_attr), a.filename)
            for name in ("[Content_Types].xml", "3D/3dmodel.model", "Metadata/plate_1.png", "Metadata/filament_settings_3.config"):
                self.assertEqual(old.read(name), new.read(name), name)
            cfg = json.loads(new.read("Metadata/project_settings.config"))
            red = json.loads(new.read("Metadata/filament_settings_1.config"))
            blue = json.loads(new.read("Metadata/filament_settings_2.config"))
        self.assertEqual(cfg["filament_cost"], ["25", "30", "15", "10", "26.25", "22", "22", "9", "9"])
        self.assertEqual(cfg["temperature_vitrification"], ["60", "75", "50", "50", "60", "60", "50", "50", "50"])
        self.assertEqual(cfg["filament_density"], PROJECT["filament_density"])   # not chosen
        for key in set(PROJECT) - {"filament_cost", "temperature_vitrification"}:
            self.assertEqual(cfg[key], PROJECT[key], key)
        self.assertEqual((red["filament_cost"], red["temperature_vitrification"], red["filament_density"]), (["25"], ["60"], ["1.24"]))
        self.assertEqual(red["inherits"], "Generic PLA")
        self.assertEqual((blue["filament_cost"], blue["temperature_vitrification"]), (["30"], ["75"]))
        self.assertEqual(list(self.tmp.joinpath("refreshed").iterdir()), [dst])   # no temporary file left

    def test_nothing_to_change(self):
        src = make_project(self.tmp / "Proj.3mf")
        dst = self.tmp / "refreshed" / "out.3mf"
        result = self.plan()
        with self.assertRaises(sp.NothingToChange):
            sp.write_refreshed(src, dst, result, [])
        for row in result["slots"]:
            for f in row["fields"].values():
                f["changed"] = False
        with self.assertRaises(sp.NothingToChange):
            sp.write_refreshed(src, dst, result, ALL)
        self.assertFalse(dst.exists())

    def test_hostile_archives_are_refused_whole(self):
        dst = self.tmp / "refreshed" / "out.3mf"
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")   # zipfile warns about the duplicate name
            dup = make_project(self.tmp / "dup.3mf", extra=[("3D/3dmodel.model", b"other")])
        with self.assertRaisesRegex(ValueError, "twice"):
            sp.write_refreshed(dup, dst, self.plan(), ALL)
        big = make_project(self.tmp / "big.3mf", extra=[("../../evil.txt", b"0" * 100_000)])
        with mock.patch.object(sp, "COPY_MAX", 50_000), self.assertRaisesRegex(ValueError, "larger"):
            sp.write_refreshed(big, dst, self.plan(), ALL)
        with mock.patch.object(sp, "ENTRIES_MAX", 3), self.assertRaisesRegex(ValueError, "too many"):
            sp.write_refreshed(big, dst, self.plan(), ALL)
        self.assertFalse(dst.exists())
        self.assertEqual(list(dst.parent.iterdir()) if dst.parent.exists() else [], [])
        self.assertFalse((self.tmp / "evil.txt").exists() or (self.tmp.parent / "evil.txt").exists())

    def test_settings_too_large_or_not_an_object(self):
        src = make_project(self.tmp / "Proj.3mf")
        with mock.patch.object(sp, "CONFIG_MAX", 100), self.assertRaisesRegex(ValueError, "too large"):
            sp.read_project(src)
        bad = make_project(self.tmp / "bad.3mf", project=["not", "an", "object"])
        with self.assertRaisesRegex(ValueError, "not a settings object"):
            sp.read_project(bad)
        project, embedded = sp.read_project(src)
        self.assertEqual((project["layer_height"], sorted(embedded)), ("0.2", ["Acme PETG Blue", "Acme PLA Red", "Generic PLA"]))

    def test_out_path_stays_in_spoolers_folder(self):
        out = sp.OUT_DIR
        path = sp.out_path("/x/../My <Part>:v2.3mf", 0)
        self.assertEqual(path.parent, out)
        self.assertRegex(path.name, r"^My _Part__v2-spoolman-\d{8}-\d{6}\.3mf$")
        self.assertEqual(sp.out_path("", 0).name.split("-spoolman-")[0], "project")
        self.assertEqual(sp.out_path("/a/../..", 0).parent, out)
        again = sp.out_path(str(path), 0)   # a refreshed copy refreshed again keeps one suffix
        self.assertEqual(again.name, path.name)
        out.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"x")
        self.assertTrue(sp.out_path(str(path), 0).name.endswith("-2.3mf"))

    def test_only_own_copies_are_opened(self):
        sp.OUT_DIR.mkdir(parents=True, exist_ok=True)
        mine = sp.OUT_DIR / "a-spoolman-20260101-000000.3mf"
        mine.write_bytes(b"x")
        other = make_project(self.tmp / "elsewhere.3mf")
        (sp.OUT_DIR / "notes.txt").write_text("x")
        link = sp.OUT_DIR / "link.3mf"
        os.symlink(other, link)
        self.addCleanup(link.unlink)
        self.assertEqual(sp._own_copy(str(mine)), Path(os.path.realpath(mine)))
        for bad in (str(other), str(sp.OUT_DIR / "notes.txt"), str(link), str(sp.OUT_DIR / "missing.3mf"),
                    str(sp.OUT_DIR / ".." / "elsewhere.3mf"), "", None, 7):
            self.assertIsNone(sp._own_copy(bad), bad)

    def test_open_copy_uses_the_host_only_when_it_can(self):
        sp.OUT_DIR.mkdir(parents=True, exist_ok=True)
        mine = sp.OUT_DIR / "a-spoolman-20260101-000000.3mf"
        mine.write_bytes(b"x")
        plater = types.SimpleNamespace(export_3mf_copy=lambda p: None)
        with mock.patch.object(orca.host, "plater", lambda: plater, create=True):
            self.assertEqual(sp.open_copy({"path": str(mine)}), {"type": "project_refresh_open", "ok": False, "error": "no_open"})
            self.assertEqual(sp.open_copy({"path": "/etc/passwd"})["error"], "gone")
            opened = []
            plater.load_project = opened.append
            self.assertEqual(sp.open_copy({"path": str(mine)}), {"type": "project_refresh_open", "ok": True})
        self.assertEqual(opened, [str(os.path.realpath(mine))])


class FlowTest(Base):
    """Refresh project from Spoolman as the page drives it: preview, then Save refreshed copy."""

    def setUp(self):
        super().setUp()
        self.source = make_project(self.tmp / "Proj.3mf")
        self.posts = []
        exported = []

        def export(path):
            exported.append(path)
            Path(path).write_bytes(self.source.read_bytes())
        self.exported = exported
        self.plater = types.SimpleNamespace(project_path="/projects/Proj.3mf", export_3mf_copy=export)
        for p in (mock.patch.object(orca.host, "plater", lambda: self.plater, create=True),
                  mock.patch.object(sp, "_spoolman_url", return_value="http://sm"),
                  mock.patch.object(sp, "plate_spools", return_value=[]),
                  mock.patch.object(sp, "spawn", lambda fn, *a, name="": fn(*a)),
                  mock.patch.object(sp, "update_settings")):
            p.start()
            self.addCleanup(p.stop)
        self.addCleanup(sp._drop_snapshot)

    def test_preview_then_apply(self):
        before = hashlib.sha256(self.source.read_bytes()).hexdigest()
        sp.start_preview(self.posts.append)
        preview = self.posts[-1]
        self.assertEqual((preview["type"], preview["ok"], preview["project"], len(preview["slots"])), ("project_refresh", True, "Proj.3mf", 9))
        self.assertTrue(Path(self.exported[0]).parent == sp.WORK_DIR)
        sp.start_apply({"token": "nope", "fields": ALL}, self.posts.append)
        self.assertEqual(self.posts[-1], {"type": "project_refresh_done", "ok": False, "error": "stale"})
        sp.start_apply({"token": preview["token"], "fields": []}, self.posts.append)
        self.assertEqual(self.posts[-1]["error"], "none")
        sp.start_apply({"token": preview["token"], "fields": ["filament_density", "bogus"]}, self.posts.append)
        done = self.posts[-1]
        self.assertEqual((done["type"], done["ok"], done["count"], done["can_open"]), ("project_refresh_done", True, 2, False))
        path = Path(done["path"])
        self.assertEqual(path.parent, sp.OUT_DIR)
        self.assertRegex(done["name"], r"^Proj-spoolman-\d{8}-\d{6}\.3mf$")
        with zipfile.ZipFile(path) as box:
            cfg = json.loads(box.read("Metadata/project_settings.config"))
        self.assertEqual(cfg["filament_density"][:2], ["1.24", "1.27"])
        self.assertEqual(cfg["filament_cost"], PROJECT["filament_cost"])
        self.assertEqual(hashlib.sha256(self.source.read_bytes()).hexdigest(), before)
        self.assertFalse(Path(self.exported[0]).exists())   # the snapshot goes once the copy is saved
        sp.start_apply({"token": preview["token"], "fields": ALL}, self.posts.append)
        self.assertEqual(self.posts[-1]["error"], "stale")   # one copy per preview

    def test_cancel_drops_the_snapshot(self):
        sp.start_preview(self.posts.append)
        self.assertTrue(Path(self.exported[0]).exists())
        sp.cancel()
        self.assertFalse(Path(self.exported[0]).exists())

    def test_failures(self):
        with mock.patch.object(sp, "_spoolman_url", return_value=""):
            sp.start_preview(self.posts.append)
        self.assertEqual(self.posts[-1]["error"], "no_spoolman")

        def refuse(path):
            raise RuntimeError("3D view not ready")
        self.plater.export_3mf_copy = refuse
        sp.start_preview(self.posts.append)
        self.assertEqual((self.posts[-1]["error"], self.posts[-1]["detail"]), ("export", "3D view not ready"))
        self.plater.export_3mf_copy = lambda p: Path(p).write_bytes(self.source.read_bytes())
        with mock.patch.object(sp, "plate_spools", return_value=None):
            sp.start_preview(self.posts.append)
        self.assertEqual(self.posts[-1]["error"], "spoolman")
        self.plater.export_3mf_copy = lambda p: Path(p).write_bytes(b"not a zip")
        sp.start_preview(self.posts.append)
        self.assertEqual(self.posts[-1]["error"], "read")
        self.assertEqual(list(sp.WORK_DIR.glob("snapshot-*")), [])

    def test_host_that_opens_projects(self):
        opened = []
        self.plater.open_project = opened.append
        sp.start_preview(self.posts.append)
        sp.start_apply({"token": self.posts[-1]["token"], "fields": ALL}, self.posts.append)
        done = self.posts[-1]
        self.assertTrue(done["can_open"])
        self.assertEqual(sp.open_copy({"path": done["path"]})["ok"], True)
        self.assertEqual(opened, [os.path.realpath(done["path"])])


class OpenedProjectCheckTest(Base):
    def setUp(self):
        super().setUp()
        self.page = types.SimpleNamespace(posts=[])
        self.page.post_message = self.page.posts.append
        self.notices = []
        bundle = types.SimpleNamespace(full_config_value=self.value)
        self.config = dict(PROJECT)
        for p in (mock.patch.object(orca.host, "preset_bundle", lambda: bundle, create=True),
                  mock.patch.object(sp, "_spoolman_url", return_value="http://sm"),
                  mock.patch.object(sp, "plate_spools", return_value=[]),
                  mock.patch.object(sp, "spawn", lambda fn, *a, name="": fn(*a)),
                  mock.patch.object(sp, "push_notice", side_effect=lambda kind, text: self.notices.append((kind, text))),
                  mock.patch.dict(sp._plate_check._plate, {"page": self.page})):
            p.start()
            self.addCleanup(p.stop)
        self.addCleanup(sp.dismiss)

    def value(self, key):
        v = self.config.get(key, "")
        if not isinstance(v, list):
            return v
        return ";".join(json.dumps(x) for x in v) if key in sp.TEXT_LISTS else ",".join(v)

    def settings(self, **extra):
        return mock.patch.object(sp, "get_settings", return_value={"project_check": True, **extra})

    def test_off_by_default(self):
        self.assertFalse(sp.check_on({}))
        with mock.patch.object(sp, "get_settings", return_value={}):
            sp.on_project_opened()
        self.assertEqual((self.page.posts, self.notices), ([], []))

    def test_banner_only_when_settings_differ(self):
        with self.settings():
            sp.on_project_opened()
        self.assertEqual(self.page.posts, [{"type": "project_banner", "banner": {"count": 8}}])
        self.assertEqual(len(self.notices), 1)
        self.assertEqual(self.notices[0][0], "info")
        # a page that loads later still sees it; Review changes / dismiss clears it
        late = types.SimpleNamespace(posts=[])
        late.post_message = late.posts.append
        sp.replay(late)
        self.assertEqual(late.posts, [{"type": "project_banner", "banner": {"count": 8}}])
        sp.dismiss()
        sp.replay(late)
        self.assertEqual(len(late.posts), 1)

    def test_no_banner_when_nothing_differs_or_for_unchosen_fields(self):
        with self.settings(project_fields=["filament_cost"]):
            self.config["filament_cost"] = ["25", "30", "15", "10", "26.25", "22", "22", "9", "9"]
            sp.on_project_opened()
        self.assertEqual((self.page.posts, self.notices), ([], []))

    def test_a_new_project_clears_the_old_banner(self):
        with self.settings():
            sp.on_project_opened()
            self.config = dict(PROJECT, filament_settings_id=["Generic PLA"], filament_ids=[""])
            sp.on_project_opened()
        self.assertEqual(self.page.posts[-1], {"type": "project_banner", "banner": None})

    def test_check_never_breaks_opening(self):
        def broken(key):
            raise RuntimeError("presets loading")
        with self.settings(), mock.patch.object(orca.host, "preset_bundle", lambda: types.SimpleNamespace(full_config_value=broken), create=True):
            sp.on_project_opened()
        with self.settings(), mock.patch.object(sp, "plan", side_effect=KeyError("x")), self.assertLogs(sp.log, "ERROR"):
            sp.on_project_opened()
        self.assertEqual(self.page.posts, [])


class WiringTest(unittest.TestCase):
    def test_project_opened_event_runs_the_check(self):
        cap = next(c for c in vars(sp._capabilities).values() if isinstance(c, type) and "on_lifecycle_event" in vars(c))
        events = types.SimpleNamespace(ProjectOpened="opened", NewProject="new", PresetSelected="preset")
        with mock.patch.object(orca, "LifecycleEvent", events, create=True), mock.patch.object(sp, "on_project_opened") as check, \
             mock.patch.object(sp, "refresh_snapshot"):
            obj = cap.__new__(cap)
            obj.on_lifecycle_event("new", None)
            check.assert_not_called()
            obj.on_lifecycle_event("opened", None)
        check.assert_called_once()

    def test_page_messages_reach_the_refresh(self):
        posted = []
        with mock.patch.object(sp, "start_preview") as preview, mock.patch.object(sp, "start_apply") as apply, \
             mock.patch.object(sp, "open_copy", return_value={"type": "project_refresh_open", "ok": True}), \
             mock.patch.object(sp, "show_folder") as folder, mock.patch.object(sp, "cancel") as cancel, \
             mock.patch.object(sp, "dismiss") as dismiss:
            for kind in ("refresh_preview", "refresh_apply", "refresh_open", "refresh_folder", "refresh_cancel", "refresh_dismiss"):
                sp._refresh_message(kind, {"token": "t"}, posted.append)
        for m in (preview, apply, folder, cancel, dismiss):
            m.assert_called_once()
        self.assertEqual(posted, [{"type": "project_refresh_open", "ok": True}])


if __name__ == "__main__":
    unittest.main()
