"""Delay the plate-check workers independently of host actions."""
import unittest
from types import SimpleNamespace
from unittest import mock

from plugin_loader import load
from test_edge_b_plate_check import result, slot

sp, orca = load()


class PlateOrder(unittest.TestCase):
    def setUp(self):
        self.page = sp.SpoolerPage()
        self.page.post_message = mock.Mock()
        self.waiting = []
        self.enterContext(mock.patch.dict(sp._plate, slots=[], payload=None, page=self.page, margin=10))
        self.enterContext(mock.patch.dict(sp._recent, clear=True))
        self.enterContext(mock.patch.object(sp, "spawn", side_effect=lambda fn, *a: self.waiting.append(lambda: fn(*a))))
        for name, value in (("plate_settings", (True, 10)), ("read_tail", []),
                            ("usage_plan", None), ("slice_fill_ctx", None), ("slice_dest", ("", ""))):
            self.enterContext(mock.patch.object(sp, name, return_value=value))
        self.enterContext(mock.patch.object(sp.time, "sleep"))
        self.notify = self.enterContext(mock.patch.object(sp, "push_notice"))
        self.check = self.enterContext(mock.patch.object(sp, "check_plate", side_effect=self.reply))

    @staticmethod
    def reply(slots, margin, fresh=False, *, snapshot=None):
        enough = slots[0]["grams"] < 50
        return ("info", "enough" if enough else "short"), [result("ok" if enough else "short")]

    def prepare(self, amount):
        ctx = SimpleNamespace(step=orca.slicing.Step.psGCodePostProcess, gcode_path="x", config_value=lambda key: "")
        with (mock.patch.object(sp, "plate_slots", return_value=[slot(grams=amount)]),
              mock.patch.object(sp.threading, "Thread") as launch):
            self.assertEqual(sp.SpoolerFilamentCheck().execute(ctx)[0], "success")
        job = launch.call_args.kwargs
        return lambda: job["target"](*job["args"], **job.get("kwargs", {}))

    def assert_short(self):
        self.assertEqual(sp._plate["payload"]["rows"][0]["status"], "short")
        self.assertEqual(self.page.post_message.call_args.args[0]["rows"][0]["status"], "short")
        self.assertEqual(sp._plate["slots"][0]["grams"], 100)

    def test_previous_worker_starts_after_new_slice_has_reported(self):
        old, new = self.prepare(2), self.prepare(100)
        new()
        old()
        self.assert_short()
        self.notify.assert_called_once_with("info", "short")

    def test_slice_replaced_during_stock_read(self):
        def overlap(slots, margin, fresh=False):
            if slots[0]["grams"] == 2:
                self.prepare(100)()
            return self.reply(slots, margin, fresh)

        self.check.side_effect = overlap
        self.prepare(2)()
        self.assert_short()
        self.notify.assert_called_once_with("info", "short")

    def test_starting_a_slice_invalidates_the_last_worker_even_without_visible_result(self):
        old = self.prepare(2)
        ctx = SimpleNamespace(step=orca.slicing.Step.posSlice)
        sp.SpoolerFilamentCheck().execute(ctx)
        old()
        self.assertIsNone(sp._plate["payload"])
        self.notify.assert_not_called()

    def test_old_clear_arriving_late_cannot_hide_a_new_plate(self):
        self.prepare(2)()
        sp.SpoolerFilamentCheck().execute(SimpleNamespace(step=orca.slicing.Step.posSlice))
        self.prepare(100)()
        for action in self.waiting:
            action()
        self.assert_short()

    def test_dismiss_during_recheck_prevents_reappearance(self):
        self.prepare(2)()
        self.page.on_message({"type": "plate_recheck"})

        def dismiss(*args, **kwargs):
            self.page.on_message({"type": "plate_dismiss"})
            return self.reply(*args, **kwargs)

        self.check.side_effect = dismiss
        self.page.post_message.reset_mock()
        self.waiting.pop()()
        self.assertIsNone(sp._plate["payload"])
        self.assertEqual(sp._plate["slots"], [])
        self.page.post_message.assert_not_called()

    def test_newest_recheck_wins_even_when_it_starts_first(self):
        self.prepare(2)()
        for _ in range(2):
            self.page.on_message({"type": "plate_recheck"})
        self.check.side_effect = [(None, [result("short")]), (None, [result("ok")])]
        self.check.reset_mock()
        for worker in reversed(self.waiting):
            worker()
        self.assertEqual(sp._plate["payload"]["rows"][0]["status"], "short")
        self.check.assert_called_once_with(sp._plate["slots"], 10, fresh=True, snapshot={})

    def test_a_post_that_starts_another_slice_suppresses_the_previous_notice(self):
        old = self.prepare(2)
        self.page.post_message.side_effect = lambda payload: self.prepare(100)
        old()
        self.notify.assert_not_called()

    def test_late_recheck_cannot_recheck_a_different_plate(self):
        self.prepare(2)()
        self.page.on_message({"type": "plate_recheck"})
        self.prepare(100)()
        self.check.reset_mock()
        self.waiting.pop(0)()
        self.check.assert_not_called()
        self.assert_short()

    def test_dismiss_while_posting_is_the_last_message(self):
        self.prepare(2)()
        self.page.on_message({"type": "plate_recheck"})
        delivered = []

        def post(payload):
            if payload["type"] == "plate":
                self.page.on_message({"type": "plate_dismiss"})
            delivered.append(payload["type"])

        self.page.post_message.side_effect = post
        self.waiting.pop()()
        self.assertEqual(delivered, ["plate"])
        for worker in self.waiting:
            worker()
        self.assertEqual(delivered, ["plate", "plate_clear"])
        self.assertIsNone(sp._plate["payload"])

    def ready(self):
        with mock.patch.object(self.page, "_push_data"), mock.patch.object(sp, "sync_config"):
            self.page.on_message({"type": "ready"})

    def test_ready_waits_off_host_thread_and_discards_superseded_payload(self):
        self.prepare(2)()
        self.page.post_message.reset_mock()
        self.ready()
        self.page.post_message.assert_not_called()
        self.prepare(100)()
        self.page.post_message.reset_mock()
        self.waiting.pop()()
        self.page.post_message.assert_not_called()
        self.assertEqual(sp._plate["payload"]["rows"][0]["status"], "short")

    def test_ready_sends_under_the_same_lock_and_only_to_the_current_page(self):
        self.prepare(2)()
        posted = []
        self.page.post_message.side_effect = lambda payload: posted.append(sp._plate_posts.locked())
        self.ready()
        self.waiting.pop()()
        self.assertEqual(posted, [True])
        self.ready()
        other = sp.SpoolerPage()
        other.post_message = mock.Mock()
        self.waiting.pop()()
        other.post_message.assert_not_called()
        self.assertEqual(posted, [True])

    def post_snapshot(self, switch):
        token, _ = sp.reset_plate()
        stock = {"type": "spools", "origin": sp.current_origin()[1], "cached": True}

        def post(message):
            if message is stock:
                switch()

        self.page.post_message.side_effect = post
        sp.show_plate([slot(grams=100)], 10, [result("short")], token, stock)
        self.assertIs(self.page.post_message.call_args_list[0].args[0], stock)

    def test_dismiss_during_stock_post_cannot_send_plate_to_reopened_tab(self):
        successor = []

        def switch():
            self.page.on_message({"type": "plate_dismiss"})
            other = sp.SpoolerPage()
            other.post_message = successor.append
            sp.replay_plate(other)

        self.post_snapshot(switch)
        self.assertEqual(successor, [])
        for worker in self.waiting:
            worker()
        self.assertEqual(successor, [{"type": "plate_clear"}])
        self.assertIsNone(sp._plate["payload"])

    def test_replacement_tab_only_receives_current_plate_through_ready(self):
        successor = []

        def switch():
            other = sp.SpoolerPage()
            other.post_message = successor.append
            sp.replay_plate(other)

        self.post_snapshot(switch)
        self.assertEqual(successor, [])
        self.assertEqual(self.page.post_message.call_count, 1)
        self.waiting.pop()()
        self.assertEqual(successor, [sp._plate["payload"]])
        self.assertEqual(successor[0]["rows"][0]["status"], "short")

    def test_live_tab_receives_stock_then_plate_without_holding_the_state_lock(self):
        lock_states = []
        self.post_snapshot(lambda: lock_states.append(sp._plate_lock.locked()))
        self.assertEqual(lock_states, [False])
        self.assertEqual([c.args[0]["type"] for c in self.page.post_message.call_args_list], ["spools", "plate"])
        self.assert_short()

    def test_reset_during_stock_post_suppresses_second_message_on_same_tab(self):
        self.post_snapshot(sp.reset_plate)
        self.assertEqual(self.page.post_message.call_count, 1)
        self.assertIsNone(sp._plate["payload"])

    def test_read_error_clears_visible_plate_without_a_preslice(self):
        self.prepare(2)()
        self.page.post_message.reset_mock()
        ctx = SimpleNamespace(step=orca.slicing.Step.psGCodePostProcess, gcode_path="missing")
        with mock.patch.object(sp, "read_tail", side_effect=FileNotFoundError), self.assertLogs(sp.log, "ERROR"):
            self.assertEqual(sp.SpoolerFilamentCheck().execute(ctx)[0], "success")
        self.page.post_message.assert_not_called()
        for worker in self.waiting:
            worker()
        self.page.post_message.assert_called_once_with({"type": "plate_clear"})
        self.assertEqual(sp._plate["slots"], [])
