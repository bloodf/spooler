"""Spooler's calibration fields on Spoolman's filament form: adaptive pressure advance (switch and measurements), the
bridge pressure advance and retraction, next to flow ratio, pressure advance and max volumetric speed. Asked for on
Orca Cloud. Shapes and limits from OrcaSlicer 2.5.4 (PrintConfig.cpp, AdaptivePAProcessor.cpp) and Spoolman 0.27.1
(client_v2 ExtraFieldInput.svelte and the legacy client's extraFields.tsx: a text field is one line, a boolean one a box
that can't be emptied again, a legacy float box rounds to 3 decimals; an empty field is null)."""
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import test_send
from fake_bundle import U1
from plugin_loader import load
from test_send import stored

sp, orca = load()

# The measurements of a real calibration, as typed in OrcaSlicer's box (spaces after some commas).
LINES = ["0.025,16,5000", "0.025,16,2000", "0.015, 7.98, 5000", "0.015, 7.98, 2000", "0.02, 3.99, 5000", "0.02, 3.99, 2000"]
# The same in Spoolman's one-line text field, and what the preset gets: one set per line, spaces dropped.
FIELD_MODEL = "; ".join(LINES)
MODEL = "\n".join(line.replace(" ", "") for line in LINES)
# As OrcaSlicer's config_value() writes the box's own text (quoted, line ends as \n).
ORCA_MODEL = '"' + "\\n".join(LINES) + '"'


def spoolman(value):
    """An extra field value as Spoolman stores it: JSON text."""
    return json.dumps(value)


def filament(settings=None, **fields):
    extra = {key: spoolman(value) for key, value in fields.items()}
    if settings is not None:
        extra["orca_settings"] = stored(settings)
    return {"id": 9, "name": "Tinmorry PETG GF", "material": "PETG", "vendor": {"name": "Tinmorry"}, "extra": extra}


def preset(f, target=U1):
    return sp.profile_preset(f, "Tinmorry PETG GF @U1", "Generic PETG @System", target)


class FieldsTest(unittest.TestCase):
    def setUp(self):
        self.notices = []
        sp._ignored_keys.clear()
        patch = mock.patch.object(sp, "push_notice", lambda kind, text: self.notices.append(text))
        patch.start()
        self.addCleanup(patch.stop)

    def test_every_field_reaches_the_preset(self):
        p = preset(filament(orca_adaptive_pressure_advance="true", orca_adaptive_pressure_advance_model=FIELD_MODEL,
                            orca_pressure_advance_bridges="0.0075", orca_retraction_length=0.4, orca_retraction_speed=30,
                            orca_deretraction_speed=0, orca_pressure_advance=0.025))
        self.assertEqual(p["adaptive_pressure_advance"], ["1"])
        self.assertEqual(p["enable_pressure_advance"], ["1"])   # adaptive only applies with pressure advance on
        self.assertEqual(p["adaptive_pressure_advance_model"], [MODEL])
        self.assertEqual(p["adaptive_pressure_advance_bridges"], ["0.0075"])
        self.assertEqual(p["filament_retraction_length"], ["0.4"])
        self.assertEqual(p["filament_retraction_speed"], ["30"])
        self.assertEqual(p["filament_deretraction_speed"], ["0"])   # 0: the retraction speed, a value OrcaSlicer takes
        self.assertEqual(p["pressure_advance"], ["0.025"])
        self.assertEqual(sp.preset_problem(p), "")
        self.assertEqual(self.notices, [])

    def test_switch_turns_on_turns_off_and_inherits(self):
        # Spoolman's text field: "true" on, "false" off on purpose (over a parent that has it on), emptied: the parent's.
        for typed, want in (("true", ["1"]), (" TRUE ", ["1"]), ("1", ["1"]), ("false", ["0"]), ("False", ["0"]),
                            ("0", ["0"]), (True, ["1"]), (False, ["0"])):   # True/False: a boolean field made by hand
            p = preset(filament(orca_adaptive_pressure_advance=typed))
            self.assertEqual(p["adaptive_pressure_advance"], want, typed)
            self.assertEqual("enable_pressure_advance" in p, want == ["1"], typed)   # off never touches PA itself
        for emptied in (None, "", "   "):
            self.assertNotIn("adaptive_pressure_advance", preset(filament(orca_adaptive_pressure_advance=emptied)))
        self.assertEqual(self.notices, [])

    def test_bridges_keep_every_decimal_typed(self):
        # 0.0075 from the comment's screenshot: Spoolman's legacy number box would store 0.008.
        for typed, want in (("0.0075", "0.0075"), (" 0.0075 ", "0.0075"), ("0.012345", "0.012345"),
                            ("2", "2"), ("0", "0"), (0.0075, "0.0075"), (0.012345, "0.012345"), (2, "2")):
            p = preset(filament(orca_pressure_advance_bridges=typed))
            self.assertEqual(p["adaptive_pressure_advance_bridges"], [want], typed)
            self.assertEqual(sp.preset_problem(p), "")
        self.assertEqual(self.notices, [])
        self.assertNotEqual(sp._fmt(0.012345), "0.012345")   # the old number path rounds to 4 significant digits

    def test_number_fields_take_what_orca_slicer_takes(self):
        # No limits of Spooler's own: OrcaSlicer's PrintConfig.cpp sets none for retraction, and only max 2 for bridges.
        p = preset(filament(orca_retraction_length=60, orca_retraction_speed=0, orca_deretraction_speed=800,
                            orca_pressure_advance_bridges="1.9999"))
        self.assertEqual((p["filament_retraction_length"], p["filament_retraction_speed"], p["filament_deretraction_speed"],
                          p["adaptive_pressure_advance_bridges"]), (["60"], ["0"], ["800"], ["1.9999"]))
        self.assertEqual(self.notices, [])

    def test_empty_fields_set_nothing(self):
        # Never filled (missing), emptied (null) or blank: the parent's value stays, nil overrides included.
        for value in (None, "", "  "):
            f = filament()
            f["extra"] = {field: spoolman(value) for field in sp.CALIBRATION_FIELDS}
            p = preset(f)
            self.assertFalse({key for key, _l, _u in sp.CALIBRATION_FIELDS.values()} & set(p), (value, p))
            self.assertNotIn("enable_pressure_advance", p)
        self.assertEqual(self.notices, [])

    def test_values_orca_slicer_refuses_are_left_out_and_said_once(self):
        bad = {"orca_pressure_advance_bridges": [2.5, "2.0001", "0,01", "1e-2", "5%", ".0075", "0.0075 0.01", "0.0075;", "fast", True],
               "orca_retraction_length": ["0,4", "NaN", "inf", "short"], "orca_retraction_speed": ["30 mm/s"],
               "orca_deretraction_speed": [[1]], "orca_flow_ratio": ["high"],
               "orca_adaptive_pressure_advance": ["maybe", "yes", "on", 2],
               "orca_adaptive_pressure_advance_model": [
                   "0.025,16",                       # two values
                   "0.025,16,5000,1",                # four
                   "0.025,16,50000.025,16,2000",     # two lines pasted into the one-line field: the break is lost
                   "fast please", "-0.01,3,3000", "1e-2,3,3000", "2,3,3000",   # letters, a sign, PA of 2
                   "0.03,0.02,3000", "0.03,4,3", "0.03,4,3000; 0.02",          # flow under PA, acceleration under flow
                   "1.2.3,4,3000", "0,0,0", "x" * 5000, ";"]}
        for field, values in bad.items():
            for value in values:
                sp._ignored_keys.clear()
                self.notices.clear()
                p = preset(filament(**{field: value}))
                key = sp.CALIBRATION_FIELDS[field][0]
                self.assertNotIn(key, p, (field, value))
                self.assertEqual(sp.preset_problem(p), "")
                self.assertEqual(len(self.notices), 1, (field, value))
                self.assertIn(field, self.notices[0])
        sp._ignored_keys.clear()
        self.notices.clear()
        for _ in range(3):
            preset(filament(orca_retraction_speed="fast"))
        self.assertEqual(len(self.notices), 1)   # once per filament and field, not on every rebuild

    def test_a_field_spoolman_did_not_store_as_json_is_still_read(self):
        f = filament()
        f["extra"] = {"orca_retraction_length": "0.4", "orca_adaptive_pressure_advance": "true",
                      "orca_adaptive_pressure_advance_model": "0.04,3.96,3000"}   # not JSON text: read as typed
        p = preset(f)
        self.assertEqual(p["filament_retraction_length"], ["0.4"])
        self.assertEqual(p["adaptive_pressure_advance"], ["1"])
        self.assertEqual(p["adaptive_pressure_advance_model"], ["0.04,3.96,3000"])

    def test_measurements_typed_on_several_lines_through_the_api(self):
        self.assertEqual(sp.pa_model_text("\n".join(LINES) + "\n"), MODEL)
        self.assertEqual(sp.pa_model_text("0.04,3.96,3000\r\n\r\n0.033,3.96,10000"), "0.04,3.96,3000\n0.033,3.96,10000")

    def test_orca_settings_wins_over_the_fields(self):
        f = filament({U1: {"adaptive_pressure_advance": "0", "filament_retraction_length": "nil",
                           "adaptive_pressure_advance_model": "0.04,3.96,3000\n0.03,7.9,3000"}},
                     orca_adaptive_pressure_advance="true", orca_retraction_length=0.4,
                     orca_adaptive_pressure_advance_model=FIELD_MODEL)
        p = preset(f)
        self.assertEqual(p["adaptive_pressure_advance"], ["0"])
        self.assertNotIn("enable_pressure_advance", p)   # the field it lost to doesn't turn pressure advance on either
        self.assertEqual(p["filament_retraction_length"], ["nil"])   # the override turned off on that printer
        self.assertEqual(p["adaptive_pressure_advance_model"], ["0.04,3.96,3000\n0.03,7.9,3000"])
        other = preset(f, "Other Printer 0.4 nozzle")   # no section for it: the fields apply
        self.assertEqual(other["filament_retraction_length"], ["0.4"])
        self.assertEqual(other["adaptive_pressure_advance_model"], [MODEL])
        self.assertEqual((other["adaptive_pressure_advance"], other["enable_pressure_advance"]), (["1"], ["1"]))

    def test_conflicts_between_the_switch_and_higher_values(self):
        cases = [  # (orca_settings for U1, switch field, legacy PA field) -> (adaptive, enable_pressure_advance)
            ({"enable_pressure_advance": "0"}, "true", None, (["1"], ["0"])),   # PA turned off in OrcaSlicer wins
            ({"adaptive_pressure_advance": "1"}, "false", None, (["1"], None)),  # on in OrcaSlicer: its own PA setting
            ({"adaptive_pressure_advance": "0"}, "true", 0.03, (["0"], ["1"])),  # PA on from the PA field, as before
            ({}, "false", 0.03, (["0"], ["1"])),
        ]
        for orca_values, switch, pa, want in cases:
            sp._ignored_keys.clear()
            fields = {"orca_adaptive_pressure_advance": switch}
            if pa is not None:
                fields["orca_pressure_advance"] = pa
            p = preset(filament({U1: orca_values}, **fields))
            self.assertEqual((p.get("adaptive_pressure_advance"), p.get("enable_pressure_advance")), want, orca_values)

    def test_standalone_copy_keeps_every_nozzle_variant_and_inherited_nil(self):
        parent = {"filament_retraction_length": "nil,nil", "filament_retraction_speed": "nil,nil",
                  "filament_deretraction_speed": "nil,nil", "adaptive_pressure_advance_bridges": "0,0",
                  "adaptive_pressure_advance": "0,0", "adaptive_pressure_advance_model": '"0,0,0\\n0,0,0";"0,0,0\\n0,0,0"'}
        f = filament(orca_retraction_length=0.4, orca_pressure_advance_bridges=0.0075,
                     orca_adaptive_pressure_advance_model=FIELD_MODEL)
        flat = sp.flat_preset(sp.profile_preset(f, "T @U1", "Generic PETG @System", U1, parent_config=parent), parent, (9, U1))
        self.assertEqual(flat["filament_retraction_length"], ["0.4", "0.4"])
        self.assertEqual(flat["adaptive_pressure_advance_bridges"], ["0.0075", "0.0075"])
        self.assertEqual(flat["adaptive_pressure_advance_model"], [MODEL])   # text: one value, never split at its commas
        self.assertEqual(flat["filament_retraction_speed"], "nil,nil")       # no field: the parent's nil, untouched
        self.assertEqual(flat["filament_deretraction_speed"], "nil,nil")
        self.assertEqual(flat["adaptive_pressure_advance"], "0,0")
        self.assertEqual(sp.preset_problem(flat), "")


NEW = [f for f in sp.CALIBRATION_FIELDS if f not in sp.CALIBRATION_ALWAYS]


class OptionTest(unittest.TestCase):
    """Settings > Presets "More calibration fields": off by default; on, the six newer fields are added to Spoolman."""

    def setUp(self):
        self.calls, self.have = [], {"dried"}
        self.opts = {**sp.parse_presets({}), "calibration_fields_origin": "http://spoolman:7912"}   # turned on for this one
        sp._fields_ready.clear()
        sp._fields_failed.clear()
        self.addCleanup(sp._fields_ready.clear)

        def spoolman(method, path, body=None):
            self.calls.append((method, path, body))
            if method == "POST":
                self.have.add(path.rsplit("/", 1)[1])
            return [{"key": k} for k in sorted(self.have)] if method == "GET" else {}
        for patch in (mock.patch.object(sp, "spoolman_call", spoolman),
                      mock.patch.object(sp, "presets_settings", lambda: self.opts),
                      mock.patch.object(sp, "get_settings", return_value={"spoolman_url": "http://spoolman:7912"})):
            patch.start()
            self.addCleanup(patch.stop)

    def posts(self):
        out = [(path.rsplit("/", 1)[1], body) for method, path, body in self.calls if method == "POST"]
        self.calls.clear()
        return out

    def test_off_by_default_adds_only_the_first_three(self):
        self.assertFalse(self.opts["calibration_fields"])
        sp.ensure_fields()
        self.assertEqual([k for k, _b in self.posts()], list(sp.CALIBRATION_ALWAYS))

    def test_turning_it_on_adds_them_without_a_restart(self):
        sp.ensure_fields()
        self.posts()
        sp.ensure_fields()
        self.assertEqual(self.posts(), [])   # checked once per address and choice
        self.opts = {**self.opts, "calibration_fields": True}
        sp.ensure_fields()
        added = dict(self.posts())
        self.assertEqual(list(added), NEW)
        self.assertEqual({k: b["field_type"] for k, b in added.items()}, {
            "orca_adaptive_pressure_advance": "text", "orca_adaptive_pressure_advance_model": "text",
            "orca_pressure_advance_bridges": "text", "orca_retraction_length": "float",
            "orca_retraction_speed": "float", "orca_deretraction_speed": "float"})
        self.assertEqual({k: b["name"] for k, b in added.items()}, {
            "orca_adaptive_pressure_advance": "Adaptive pressure advance",
            "orca_adaptive_pressure_advance_model": "Adaptive pressure advance measurements",
            "orca_pressure_advance_bridges": "Static pressure advance for bridges",
            "orca_retraction_length": "Retraction length", "orca_retraction_speed": "Retraction speed",
            "orca_deretraction_speed": "Deretraction speed"})
        self.assertEqual(added["orca_retraction_speed"]["unit"], "mm/s")
        self.assertNotIn("choices", added["orca_adaptive_pressure_advance"])
        sp.ensure_fields()
        self.assertEqual(self.posts(), [])

    def test_turning_it_off_removes_nothing_and_filled_fields_still_apply(self):
        self.opts = {**self.opts, "calibration_fields": True}
        sp.ensure_fields()
        self.posts()
        self.opts = {**self.opts, "calibration_fields": False}
        sp.ensure_fields()
        self.assertEqual([c for c in self.calls if c[0] not in ("GET",)], [])   # no POST, PATCH or DELETE
        self.assertTrue(set(NEW) <= self.have)
        with mock.patch.object(sp, "push_notice", lambda *a: None):
            p = preset(filament(orca_pressure_advance_bridges="0.0075", orca_adaptive_pressure_advance="false"))
        self.assertEqual((p["adaptive_pressure_advance_bridges"], p["adaptive_pressure_advance"]), (["0.0075"], ["0"]))

    def test_per_spool_presets_add_use_with_without_a_restart_too(self):
        sp.ensure_fields()
        self.posts()
        self.opts = {**self.opts, "per_spool": True}
        sp.ensure_fields()
        self.assertEqual([k for k, _b in self.posts()], ["use_with"])

    def test_saved_with_the_other_preset_options(self):
        self.assertTrue(sp.parse_presets({"calibration_fields": True})["calibration_fields"])
        self.assertFalse(sp.parse_presets({"calibration_fields": "nonsense"})["calibration_fields"])
        mock.patch.stopall()
        with tempfile.TemporaryDirectory() as tmp, \
                mock.patch.object(sp, "SETTINGS_FILE", Path(tmp) / "s.json"), mock.patch.object(sp, "OLD_SETTINGS", Path(tmp) / "x"):
            sp.save_settings({"spoolman_url": "http://spoolman:7912"})
            sp.save_presets({"calibration_fields": True})
            self.assertTrue(sp.presets_settings()["calibration_fields"])
            sp.save_presets({"calibration_fields": False, "per_spool": True})
            self.assertEqual((sp.presets_settings()["calibration_fields"], sp.presets_settings()["per_spool"]), (False, True))


class ServerConsentTest(unittest.TestCase):
    """The option is a consent for one Spoolman server, as G-code from Spoolman is: a fields check never adds the six
    fields to a server it wasn't turned on for. Reading filled-in fields is never limited."""
    A, B = "http://a.example:7912", "http://b.example:7912"

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.posted = []   # (server, field) of each field added
        sp._fields_ready.clear()
        sp._fields_failed.clear()
        self.addCleanup(sp._fields_ready.clear)
        self.addCleanup(sp._fields_failed.clear)

        def spoolman(method, path, body=None):
            pinned = getattr(sp._op, "origin", None)
            server = pinned[0] if pinned else sp.clean_url(sp.get_settings().get("spoolman_url"))
            if method == "POST":
                self.posted.append((server, path.rsplit("/", 1)[1]))
            return [{"key": k} for s, k in self.posted if s == server] if method == "GET" else {}
        for patch in (mock.patch.object(sp, "SETTINGS_FILE", Path(self.tmp.name) / "s.json"),
                      mock.patch.object(sp, "OLD_SETTINGS", Path(self.tmp.name) / "x"),
                      mock.patch.object(sp, "spoolman_call", spoolman)):
            patch.start()
            self.addCleanup(patch.stop)

    def added(self, server):
        return [f for s, f in self.posted if s == server and f in sp.CALIBRATION_FIELDS]

    def save(self, host, url, presets, **fields):
        host._verified_url = url
        host._settings_window = mock.Mock()
        with mock.patch.object(sp._core, "sync_config"), mock.patch.object(host, "_after_save"):
            host._on_settings({"type": "save", "source": "spoolman", "url": url, "low_stock": 50, "presets": presets, **fields})

    def test_a_new_address_gets_no_new_fields_until_turned_on_for_it(self):
        sp.save_settings({"spoolman_url": self.A})
        sp.save_presets({"calibration_fields": True})
        sp.ensure_fields()
        self.assertEqual(self.added(self.A), list(sp.CALIBRATION_FIELDS))
        sp.update_settings({"spoolman_url": self.B})   # the address changed, the option left as it was
        self.assertFalse(sp.presets_settings()["calibration_fields"], "shown off for B")
        sp.ensure_fields()
        self.assertEqual(self.added(self.B), list(sp.CALIBRATION_ALWAYS))
        sp.update_settings({"spoolman_url": self.A})
        self.assertTrue(sp.presets_settings()["calibration_fields"], "A's own consent stays A's")

    def test_an_option_saved_without_its_server_adds_nothing_new(self):
        # Turned on before the option was tied to a server: no server, no consent; filled-in fields are still read.
        sp.save_settings({"spoolman_url": self.A, "presets": {"calibration_fields": True}})
        self.assertFalse(sp.presets_settings()["calibration_fields"])
        sp.ensure_fields()
        self.assertEqual(self.added(self.A), list(sp.CALIBRATION_ALWAYS))
        with mock.patch.object(sp, "push_notice", lambda *a: None):
            p = preset(filament(orca_retraction_length=0.8, orca_pressure_advance_bridges="0.0075"))
        self.assertEqual((p["filament_retraction_length"], p["adaptive_pressure_advance_bridges"]), (["0.8"], ["0.0075"]))

    def test_settings_saved_for_another_address_need_the_option_turned_on_again(self):
        for host in (sp.SpoolerWindow(), sp.SpoolerPage()):
            sp.save_settings({"spoolman_url": self.A, "presets": {}})
            self.save(host, self.A, {"calibration_fields": True}, confirm_calibration_fields=True)
            old = sp.presets_settings()
            self.assertEqual((old["calibration_fields"], old["calibration_fields_origin"]), (True, self.A))
            self.save(host, self.A, old)   # saved again unchanged: kept
            self.assertTrue(sp.presets_settings()["calibration_fields"])
            self.save(host, self.B, old)   # the page's form still had it on from A
            self.assertFalse(sp.presets_settings()["calibration_fields"])
            self.save(host, self.A, old)
            self.assertFalse(sp.presets_settings()["calibration_fields"], "a consent dropped once doesn't come back")
            self.save(host, self.B, {"calibration_fields": True}, confirm_calibration_fields=True)
            self.assertEqual(sp.presets_settings()["calibration_fields_origin"], self.B)
            self.assertTrue(sp.presets_settings()["calibration_fields"])
            self.save(host, self.B, sp.presets_settings(), confirm_gcode=True)   # G-code's consent isn't this one
            self.assertTrue(sp.presets_settings()["calibration_fields"])
            self.save(host, self.B, {**sp.presets_settings(), "calibration_fields": False})
            self.assertEqual((sp.presets_settings()["calibration_fields"], sp.presets_settings()["calibration_fields_origin"]),
                             (False, ""))

    def test_a_check_pinned_to_the_old_server_adds_nothing_new_there(self):
        # A spool list refresh started on A; meanwhile Settings moved to B and the option was turned on for B.
        sp.save_settings({"spoolman_url": self.A})
        with sp.pinned_origin():
            sp.update_settings({"spoolman_url": self.B})
            sp.save_presets({"calibration_fields": True})
            sp.ensure_fields()
        self.assertEqual(self.added(self.A), list(sp.CALIBRATION_ALWAYS))
        self.assertEqual(self.added(self.B), [])
        sp.ensure_fields()
        self.assertEqual(self.added(self.B), list(sp.CALIBRATION_FIELDS))

    def test_the_server_is_kept_without_its_password(self):
        sp.save_settings({"spoolman_url": "http://user:secret@a.example:7912"})
        sp.save_presets({"calibration_fields": True})
        stored_ = json.loads((Path(self.tmp.name) / "s.json").read_text())["presets"]
        self.assertEqual(stored_["calibration_fields_origin"], self.A)
        self.assertTrue(sp.presets_settings()["calibration_fields"])


class AskTest(unittest.TestCase):
    def test_adaptive_switch_waits_with_its_measurements(self):
        self.assertTrue({"adaptive_pressure_advance", "adaptive_pressure_advance_model",
                         "adaptive_pressure_advance_bridges", "pressure_advance"} <= sp.CALIBRATION_KEYS)
        # Retraction stays an edit sent by itself, as before.
        self.assertFalse({"filament_retraction_length", "filament_retraction_speed",
                          "filament_deretraction_speed"} & sp.CALIBRATION_KEYS)
        self.assertEqual(sp.CALIBRATION_UNITS["filament_retraction_speed"], "mm/s")

    def test_fields_are_spoolers_own(self):
        self.assertTrue(set(sp.CALIBRATION_FIELDS) <= sp.EDITOR_OWN)   # never offered as editable extra fields


class RoundTripTest(unittest.TestCase):
    _s = test_send.SendTest   # its set-up only: its own tests run from test_send
    setUp, tearDown, call, send, written = _s.setUp, _s.tearDown, _s.call, _s.send, _s.written

    def test_field_values_edited_in_orca_slicer_come_back_whole(self):
        self.filament["extra"].update({"orca_adaptive_pressure_advance_model": spoolman(FIELD_MODEL),
                                       "orca_adaptive_pressure_advance": spoolman(False),
                                       "orca_retraction_length": spoolman(0.8)})
        before = sp.profile_preset(self.filament, "X @Snapmaker U1", "", U1)
        self.assertEqual(before["adaptive_pressure_advance_model"], [MODEL])
        saved = sp._orca_text(before["adaptive_pressure_advance_model"], "adaptive_pressure_advance_model")
        # The calibration finished in OrcaSlicer: switch on, the box as typed there, bridges and retraction set.
        self.send(adaptive_pressure_advance=("1", "0"), adaptive_pressure_advance_model=(ORCA_MODEL, saved),
                  adaptive_pressure_advance_bridges=("0.0075", "0"), filament_retraction_length=("0.4", "0.8"),
                  filament_retraction_speed=("35", "nil"))
        written = self.written()[0][U1]
        self.assertEqual(written["adaptive_pressure_advance_model"], "\n".join(LINES))   # exactly OrcaSlicer's lines
        self.assertEqual(written["filament_retraction_speed"], "35")
        self.filament["extra"]["orca_settings"] = json.dumps(json.dumps(self.written()[0]))
        after = sp.profile_preset(self.filament, "X @Snapmaker U1", "", U1)
        self.assertEqual(after["adaptive_pressure_advance_model"], ["\n".join(LINES)])
        self.assertEqual(sp._orca_text(after["adaptive_pressure_advance_model"], "adaptive_pressure_advance_model"),
                         ORCA_MODEL)
        self.assertEqual(after["adaptive_pressure_advance"], ["1"])
        self.assertEqual(after["adaptive_pressure_advance_bridges"], ["0.0075"])
        self.assertEqual(after["filament_retraction_length"], ["0.4"])
        self.assertEqual(after["filament_retraction_speed"], ["35"])
        self.assertEqual(after["pressure_advance"], ["0.04"])   # untouched settings stay as Spoolman had them
        self.assertEqual(sp.preset_problem(after), "")

    def test_turning_an_override_off_in_orca_slicer_beats_the_field(self):
        self.filament["extra"]["orca_retraction_length"] = spoolman(0.8)
        self.send(filament_retraction_length=("nil", "0.8"))
        self.filament["extra"]["orca_settings"] = json.dumps(json.dumps(self.written()[0]))
        self.assertEqual(sp.profile_preset(self.filament, "X @Snapmaker U1", "", U1)["filament_retraction_length"], ["nil"])


if __name__ == "__main__":
    unittest.main()
