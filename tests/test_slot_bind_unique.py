"""A fresh location cannot disambiguate two active entries in the spool picker."""

from copy import deepcopy
from itertools import product
from unittest import mock

from fake_locations import location_api
from test_slot_bind import Base, sp, spool

SLOT = "Anycubic Kobra X S3"


class UniqueSlotTest(Base):
    def link(self, on, here):
        # Give both cache orders the same independent answer to GET spool/413.
        self.calls.clear()
        api = location_api([spool(413, here)], self.calls)
        with mock.patch.object(sp, "spoolman_call", side_effect=api) as request, \
                mock.patch.object(sp, "links_changed") as changed, mock.patch.object(sp, "redraw") as redraw:
            result = sp.slot_bind(413, "auto-kx", 2, on)
        self.assertEqual(request.call_args_list[0], mock.call("GET", "spool/413"))
        self.assertEqual((changed.called, redraw.called), (bool(self.calls), bool(self.calls)))
        return result

    def test_two_active_rows_never_choose_a_spool_by_order(self):
        ids = ((413, 413), (413, "413"), (413, 413.0), ("413", 413.0))
        for on, (a, b), same_place, reverse in product((True, False), ids, (True, False), (True, False)):
            with self.subTest(on=on, ids=(a, b), same_place=same_place, reverse=reverse):
                here = "Shelf A" if on else SLOT
                first = dict(spool(413, here), id=a)
                other = dict(spool(413, here if same_place else "Shelf B"), id=b)
                if same_place:
                    other["filament"]["name"] = "Amber"
                    other["remaining_weight"] = 92
                self.spools[:] = [other, first] if reverse else [first, other]
                before = deepcopy(self.spools)
                result = self.link(on, here)
                self.assertEqual(self.calls, [])
                self.assertFalse(result["ok"])
                self.assertNotIn("patched", result)
                self.assertEqual(self.spools, before)

    def test_archived_copy_leaves_one_active_choice(self):
        for on, reverse in product((True, False), repeat=2):
            with self.subTest(on=on, reverse=reverse):
                here = "Shelf A" if on else SLOT
                active = spool(413, here)
                archived = dict(spool(413, "Shelf B"), archived=True)
                self.spools[:] = [archived, active] if reverse else [active, archived]
                result = self.link(on, here)
                self.assertTrue(result["ok"] and result["patched"], result)
                where = SLOT if on else None
                self.assertEqual(self.calls, [("PATCH", "spool/413", {"location": where})])
                self.assertEqual((active["location"], archived["location"]), (where, "Shelf B"))

    def test_a_duplicate_first_seen_after_binding_cannot_authorize_an_unlink(self):
        # The repeated ID may be the new link or the previous occupant.
        for sid, reverse in product((413, 414), (False, True)):
            with self.subTest(sid=sid, reverse=reverse):
                oid = 414 if sid == 413 else 413
                chosen, occupant = spool(sid, "Shelf A"), spool(oid, SLOT)
                self.spools[:] = [chosen, occupant]
                live = [spool(sid, SLOT), dict(occupant), spool(413, "Shelf B")]
                if reverse:
                    live.reverse()
                responses = [dict(chosen), {}, live, dict(occupant), {}]
                with mock.patch.object(sp, "spoolman_call", side_effect=responses) as request:
                    result = sp.slot_bind(sid, "auto-kx", 2, True)
                writes = [call for call in request.call_args_list if call.args[0] != "GET"]
                self.assertEqual(writes, [mock.call("PATCH", f"spool/{sid}", {"location": SLOT})])
                self.assertFalse(result["ok"])
                self.assertTrue(result["patched"])
                self.assertEqual((chosen["location"], occupant["location"]), (SLOT, SLOT))
