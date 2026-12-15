# SPDX-License-Identifier: GPL-3.0-only
"""Single-extruder spool changes with a local inventory and an in-memory Moonraker."""

import sys
import unittest
from contextlib import nullcontext
from importlib import import_module
from pathlib import Path
from types import ModuleType, SimpleNamespace
from unittest.mock import Mock, patch


def single(spools, state="IDLE"):
    # Load only moonraker and its real spool name formatter, without plugin startup.
    pkg = ModuleType("_moon_spool_test")
    pkg.__path__ = [str(Path(__file__).resolve().parents[1] / "plugin" / "spooler")]
    for name in ("capabilities editor filament_profiles netprinters peers plate_check "
                 "spoolman_sync stats u1history").split():
        setattr(pkg, name, SimpleNamespace())
    pkg.printers = SimpleNamespace(MOON_TOOLS=1, _moon_found={})
    pkg.core = SimpleNamespace(current_spools=Mock(return_value=spools), _spool_cache={"spools": spools})
    pkg.i18n = SimpleNamespace(tr=lambda text, **kw: "tr " + text.format(**kw))
    pkg.sources = SimpleNamespace(source=lambda: "spoolman")
    pkg.live_updates = SimpleNamespace(
        _local={"p": {"link": {"kind": "moonraker", "ip": "memory", "name": "Test"}}},
        _live={"printers": {"p": {"spool_set": True}}}, _live_lock=nullcontext(), live_apply=Mock(),
    )
    with patch.dict(sys.modules, {pkg.__name__: pkg}):
        moon = import_module(pkg.__name__ + ".moonraker")
    moon.moon_poll = Mock(return_value=({"print": {"vt_tray": {}, "gcode_state": state}}, False))
    moon._moon_post = Mock()
    return moon


class MoonSetSpoolUnique(unittest.TestCase):
    refused = {"ok": False, "text": "tr That spool isn't in Spoolman, or it is archived."}

    ambiguous = {"ok": False, "text": "tr Spooler could not finish that. Check the spool in Spoolman."}

    def assert_refused(self, moon, sid=19, confirmed=False, duplicate=False):
        self.assertEqual(moon.moon_set_spool("p", sid, confirmed), self.ambiguous if duplicate else self.refused)
        moon.moon_poll.assert_not_called()
        moon._moon_post.assert_not_called()
        moon._live_updates.live_apply.assert_not_called()

    def test_duplicate_stops_before_poll(self):
        for a, b in ((19, "19"), (19, 19), ("19", "19"), (19, 19.0)):
            first = {"id": a, "filament": {"name": "A"}}
            second = {"id": b, "filament": {"name": "B"}}
            for rows in ([first, second], [second, first]):
                with self.subTest(rows=rows):
                    moon = single(rows)
                    self.assert_refused(moon, duplicate=True)
                    moon._core.current_spools.assert_called_once_with()

    def test_confirmation_rechecks_identity(self):
        for state in ("RUNNING", "PAUSE"):
            with self.subTest(state=state):
                rows = [{"id": 19, "filament": {"name": "A"}}]
                moon = single(rows, state)
                prompt = moon.moon_set_spool("p", 19)
                self.assertTrue(prompt["confirm"])
                self.assertEqual(prompt["state"], state)
                moon._moon_post.assert_not_called()
                moon.moon_poll.assert_called_once_with("memory")
                moon.moon_poll.reset_mock()
                rows.insert(0, {"id": "19", "filament": {"name": "B"}})
                self.assert_refused(moon, confirmed=True, duplicate=True)
                self.assertEqual(moon._core.current_spools.call_count, 2)

    def test_only_active_match_supplies_the_name(self):
        for sid, old in ((19, "19"), ("19", 19)):
            active = {"id": sid, "filament": {"name": "Active"}}
            archived = {"id": old, "archived": True, "filament": {"name": "Old"}}
            for rows in ([archived, active], [active, archived]):
                with self.subTest(rows=rows):
                    moon = single(rows)
                    self.assertEqual(moon.moon_set_spool("p", 19),
                                     {"ok": True, "text": "tr Test now books its usage to spool Active."})
                    moon._moon_post.assert_called_once_with("memory", "/server/spoolman/spool_id", {"spool_id": 19})
                    moon._core.current_spools.assert_called_once_with()
                    self.assertEqual(moon.moon_poll.call_count, 2)
                    moon._live_updates.live_apply.assert_called_once()

    def test_archived_only_and_non_integer_request_are_refused(self):
        self.assert_refused(single([{"id": 19, "archived": True}]))
        moon = single([{"id": 19}])
        self.assert_refused(moon, "19")
        moon._core.current_spools.assert_not_called()

    def test_clear_does_not_need_an_inventory(self):
        moon = single([{"id": 19}, {"id": "19"}])
        self.assertTrue(moon.moon_set_spool("p", None)["ok"])
        moon._core.current_spools.assert_not_called()
        moon._moon_post.assert_called_once_with("memory", "/server/spoolman/spool_id", {"spool_id": None})


if __name__ == "__main__":
    unittest.main()
