"""Portable controls. No test invokes a live provider or reads user credentials."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError
from srbl_core.routing import Router


DRAFT = {"predicate": {"operation": "min"}, "domain": "all", "assumptions": []}
PACKET = {"instruction": "Draft the cited rule", "line": "Return the smaller value."}


class RoutingTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.directory = self.root / "provider"
        env = patch.dict("os.environ", {"PATH": "/bin", "HOME": str(self.root)}, clear=True)
        env.start()
        self.addCleanup(env.stop)
        process = patch("srbl_core.routing.subprocess.run")
        self.run_mock = process.start()
        self.addCleanup(process.stop)

    def fake(self, responses, **kwargs):
        return Router(self.directory, provider="recorded", responses=responses, **kwargs)

    def live(self, permit=lambda stage, packet: True, **kwargs):
        return Router(self.directory, provider="claude", permit=permit,
                      synthetic_root=self.root, **kwargs)

    def test_rendering_change_is_reported_not_silent(self):
        fixture = self.root / "recorded.json"
        fixture.write_text(json.dumps([DRAFT, DRAFT]))
        self.assertEqual(self.fake(fixture).request("propose", PACKET, rendering=1), DRAFT)
        journal = json.loads((self.directory / "router.json").read_text())
        self.assertEqual([e.get("rendering") for e in journal["events"]], [1])
        offline = Router(self.directory)
        # Same packet: the rendering version is not part of the cache key.
        self.assertEqual(offline.request("propose", PACKET, rendering=1), DRAFT)
        changed = dict(PACKET, line="Return the smaller value (rendered differently).")
        with self.assertRaisesRegex(CheckError, "recorded with rendering 1, current rendering is 2"):
            offline.request("propose", changed, rendering=2)
        # A miss at the same rendering stays a plain miss.
        with self.assertRaisesRegex(CheckError, "no cached response. Offline provider disabled"):
            offline.request("propose", changed, rendering=1)

    def test_unversioned_journal_names_the_possible_rendering_change(self):
        fixture = self.root / "recorded.json"
        fixture.write_text(json.dumps([DRAFT]))
        self.fake(fixture).request("propose", PACKET)
        with self.assertRaisesRegex(CheckError, "unversioned rendering, current rendering is 1"):
            Router(self.directory).request("propose", dict(PACKET, line="other"), rendering=1)
        with self.assertRaisesRegex(CheckError, "Offline provider disabled"):
            Router(self.directory).request("review", PACKET, rendering=1)

    def test_offline_empty(self):
        router = Router(self.directory)
        with self.assertRaisesRegex(CheckError, "Offline"):
            router.request("propose", PACKET)
        self.assertEqual(router.summary()["requests"], 0)
        self.run_mock.assert_not_called()

    def test_duplicate_request_and_offline_replay(self):
        fixture = self.root / "recorded.json"
        fixture.write_text(json.dumps([DRAFT]))
        router = self.fake(fixture)
        with ThreadPoolExecutor(4) as pool:
            replies = list(pool.map(lambda _: self.fake(fixture).request("propose", PACKET), range(6)))
        self.assertEqual(replies, [DRAFT] * 6)
        replies[0].clear()
        offline = Router(self.directory)
        self.assertEqual(offline.request("propose", dict(reversed(list(PACKET.items())))), DRAFT)
        for stage, packet in [("review", PACKET), ("propose", dict(PACKET, line="Return zero."))]:
            with self.assertRaises(CheckError):
                offline.request(stage, packet)
        summary = router.summary()
        self.assertEqual(summary["requests"], 1)
        self.assertNotIn("response", summary["events"][0])
        self.assertEqual(offline.summary()["sha256"], summary["sha256"])
        self.assertEqual(offline.summary()["origin"], "recorded")
        self.run_mock.assert_not_called()

    def test_resume_rejects_changed_provider_fixture_and_journal(self):
        router = self.fake([DRAFT])
        router.request("propose", PACKET)
        with self.assertRaises(CheckError):
            self.fake([{"changed": True}]).request("propose", PACKET)
        with self.assertRaises(CheckError):
            self.live().request("propose", PACKET)
        journal = json.loads(router.path.read_text())
        journal["events"][0]["response"]["domain"] = "empty"
        router.path.write_text(json.dumps(journal))
        with self.assertRaisesRegex(CheckError, "changed"):
            Router(self.directory).request("propose", PACKET)
        self.run_mock.assert_not_called()

    def test_budget_and_resume(self):
        responses = [{"_error": "timeout"}, DRAFT, {"approved": True}]
        router = self.fake(responses, budget=0.25, timeout=1)
        with self.assertRaisesRegex(CheckError, "budget"):
            router.request("propose", PACKET)
        self.assertEqual(router.summary()["elapsed"], 0.25)
        with self.assertRaisesRegex(CheckError, "budget"):
            self.fake(responses, budget=0.25).request("review", PACKET)
        resumed = self.fake(responses, budget=2, max_requests=2)
        self.assertEqual(resumed.request("propose", PACKET), DRAFT)
        self.assertEqual([e["attempt"] for e in resumed.summary()["events"]], [1, 2])
        with self.assertRaisesRegex(CheckError, "budget"):
            resumed.request("review", PACKET)
        self.assertEqual(resumed.request("propose", PACKET), DRAFT)
        self.run_mock.assert_not_called()

    def test_failed_attempts_and_validation(self):
        def validate(response):
            if response != DRAFT:
                raise CheckError("inconsistent predicate")
            response.clear()  # Mutations cannot change a cached draft.

        router = self.fake([{"_error": "malformed"}, {"predicate": "wrong"}, DRAFT], attempts=3)
        self.assertEqual(router.request("propose", PACKET, validate=validate), DRAFT)
        self.assertEqual([e["status"] for e in router.summary()["events"]],
                         ["failed", "failed", "received"])
        with self.assertRaisesRegex(CheckError, "inconsistent"):
            router.request("propose", PACKET, validate=lambda r: validate({}))
        self.assertEqual(router.summary()["requests"], 3)
        self.run_mock.assert_not_called()

    def test_refusal_terminal_only_for_its_request(self):
        router = self.fake([{"_error": "refused"}, DRAFT])
        for _ in range(2):
            with self.assertRaises(CheckError):
                router.request("propose", PACKET)
        self.assertEqual(router.summary()["requests"], 1)
        self.assertEqual(router.request("propose", {"line": "different"}), DRAFT)
        self.run_mock.assert_not_called()

    def test_failed_outcomes_replay_even_when_never_dispatched(self):
        router = self.fake([{"_error": "refused"}, {"_error": "malformed"}], attempts=1, max_requests=2)
        for stage, reason in [("review", "declined"), ("propose", "attempts"), ("proof", "budget")]:
            with self.assertRaisesRegex(CheckError, reason) as original:
                router.request(stage, PACKET)
            with self.assertRaises(CheckError) as replay:
                Router(self.directory).request(stage, PACKET)
            self.assertEqual(str(original.exception), str(replay.exception))
        self.assertEqual(router.summary()["requests"], 2)
        self.run_mock.assert_not_called()

    def test_interruption_preserves_debit(self):
        router = self.fake([{"proposal": "first"}, DRAFT], timeout=4)
        with patch.object(router, "_response", side_effect=KeyboardInterrupt), self.assertRaises(KeyboardInterrupt):
            router.request("propose", PACKET)
        self.assertEqual(router.summary()["elapsed"], 4)
        with self.assertRaisesRegex(CheckError, "attempts"):
            self.fake([{"proposal": "first"}, DRAFT], attempts=1).request("propose", PACKET)
        self.assertEqual(router.request("propose", PACKET), DRAFT)
        self.run_mock.assert_not_called()

    def test_invalid_inputs(self):
        for opts in [dict(attempts=True), dict(max_requests=1.5), dict(timeout=0),
                     dict(budget=float("nan")), dict(timeout=float("inf")), dict(provider="api"),
                     dict(provider="claude"), dict(provider="recorded"), dict(responses=[]), dict(max_usd=-1)]:
            with self.subTest(opts=opts), self.assertRaises(CheckError):
                Router(self.directory, **opts)
        router = self.fake([])
        for stage, packet in [("bad stage", {}), ("proof", []), ("propose", {"t": float("inf")}),
                              ("review", {"text": "a" * 140000})]:
            with self.subTest(stage=stage), self.assertRaises(CheckError):
                router.request(stage, packet)
        self.run_mock.assert_not_called()

    def test_scope_and_billing_guards(self):
        with self.assertRaisesRegex(CheckError, "scope"):
            self.live(permit=lambda stage, packet: packet == PACKET).request("propose", {"other": True})
        with patch.dict("os.environ", ANTHROPIC_API_KEY="fixture"), self.assertRaisesRegex(CheckError, "override"):
            self.live().request("propose", PACKET)
        self.run_mock.assert_not_called()
        self.run_mock.return_value = subprocess.CompletedProcess([], 0, '{"loggedIn":true,"authMethod":"apiKey"}')
        with self.assertRaisesRegex(CheckError, "subscription"):
            self.live().request("review", PACKET)
        self.run_mock.assert_called_once()
        self.assertEqual(self.run_mock.call_args.kwargs["input"], "")

    def test_reserved_requests_survive_earlier_stages(self):
        router = self.fake([DRAFT] * 4, max_requests=3)
        self.assertEqual(router.reserve("replay_setup", 1, "one draft"), 1)
        router.request("discover", dict(PACKET, line="a"))
        router.request("discover", dict(PACKET, line="b"))
        with self.assertRaisesRegex(CheckError, "1 remaining requests are reserved for replay_setup"):
            router.request("discover", dict(PACKET, line="c"))
        self.assertEqual(router.request("replay_setup", dict(PACKET, line="d")), DRAFT)
        with self.assertRaisesRegex(CheckError, "provider budget exhausted"):
            router.request("replay_setup", dict(PACKET, line="e"))
        self.assertIn("provider budget: 1 of 3 requests reserved for replay_setup (one draft)", router.notes)

    def test_hybrid_reserves_setup_requests_and_reports_shortfall(self):
        from argparse import Namespace
        from srbl_core import hybrid
        scan = dict(packages=dict(p=dict(endpoints=[dict(name=f"e{i}") for i in range(30)])))
        index = dict(resolved={}, closures={})
        args = Namespace(mode="hybrid")
        with patch("srbl_core.state_candidates.analyze", return_value=([], {})), \
                patch("srbl_core.map_drafts.drafts_for", return_value=iter([1, 2])):
            router = self.fake([DRAFT], max_requests=20)
            hybrid._reserve_replay_setup(args, scan, router, index)
        self.assertEqual(router.reserved, {"replay_setup": 4})  # One draft and one refinement each.
        self.assertTrue(any("cannot cover discovery of 30 endpoints and 2 replay setups" in n for n in router.notes))
        with patch("srbl_core.state_candidates.analyze", return_value=([], {})), \
                patch("srbl_core.map_drafts.drafts_for", return_value=iter([1])):
            roomy = Router(self.root / "roomy", provider="recorded", responses=[DRAFT], max_requests=90)
            hybrid._reserve_replay_setup(args, scan, roomy, index)
        self.assertEqual(roomy.reserved, {"replay_setup": 2})
        self.assertFalse(any("cannot cover" in n for n in roomy.notes))

    def test_isolated_mock_subscription(self):
        auth = dict(loggedIn=True, authMethod="claude.ai", apiProvider="firstParty", subscriptionType="max")
        def result(data):
            return subprocess.CompletedProcess([], 0, json.dumps(data))
        envelope = dict(is_error=False, subtype="success", total_cost_usd=0.25)
        self.run_mock.side_effect = [
            result(auth), result(dict(envelope, result='{"duplicate": 1, "duplicate": 2}')),
            result(auth), result(dict(envelope, result=json.dumps(DRAFT))),
        ]
        router = self.live(max_usd=0.50)
        with patch.dict("os.environ", PRIVATE_ENV="never pass"):
            self.assertEqual(router.request("propose", PACKET), DRAFT)
        self.assertEqual(self.run_mock.call_count, 4)
        cmd, = self.run_mock.call_args.args
        opts = self.run_mock.call_args.kwargs
        self.assertEqual(cmd[cmd.index("--tools") + 1], "")
        self.assertEqual(cmd[cmd.index("--max-budget-usd") + 1], "0.25")
        self.assertEqual(router.summary()["estimated_usd"], 0.50)
        with self.assertRaisesRegex(CheckError, "estimate budget"):
            self.live(max_usd=0.50).request("review", PACKET)
        self.assertEqual(self.run_mock.call_count, 4)
        self.assertIn("--strict-mcp-config", cmd)
        self.assertIn("--no-session-persistence", cmd)
        self.assertNotIn("PRIVATE_ENV", opts["env"])
        self.assertFalse(Path(opts["cwd"]).exists())
        self.assertLessEqual(opts["timeout"], 30)
        self.assertEqual(json.loads(opts["input"].splitlines()[-1]), {"stage": "propose", "packet": PACKET})
        self.assertEqual([e["status"] for e in router.summary()["events"]], ["failed", "received"])

    def test_isolated_mock_codex(self):
        with self.assertRaisesRegex(CheckError, "no cost estimate"):
            Router(self.directory, provider="codex", permit=lambda s, p: True, synthetic_root=self.root, max_usd=1)
        with self.assertRaisesRegex(CheckError, "isolated synthetic"):
            Router(self.directory, provider="codex", permit=lambda s, p: True)

        def answer(cmd, **opts):
            Path(cmd[cmd.index("--output-last-message") + 1]).write_text(json.dumps(DRAFT))
            usage = dict(input_tokens=10, output_tokens=2, label="x")
            return subprocess.CompletedProcess(cmd, 0, "noise\n" + json.dumps(dict(type="turn.completed", usage=usage)))
        self.run_mock.side_effect = answer
        router = Router(self.directory, provider="codex", permit=lambda s, p: True, synthetic_root=self.root)
        with patch.dict("os.environ", OPENAI_API_KEY="never pass"):
            self.assertEqual(router.request("propose", PACKET), DRAFT)
        cmd, = self.run_mock.call_args.args
        opts = self.run_mock.call_args.kwargs
        for flag in ("--ephemeral", "--ignore-user-config", "--ignore-rules"):
            self.assertIn(flag, cmd)
        self.assertEqual(cmd[cmd.index("--sandbox") + 1], "read-only")
        self.assertNotIn("OPENAI_API_KEY", opts["env"])
        self.assertFalse(Path(opts["cwd"]).exists())
        event, = router.summary()["events"]
        self.assertEqual(event["tokens"], dict(input_tokens=10, output_tokens=2))
        self.assertIsNone(router.summary()["estimated_usd"])
        self.assertEqual(router.summary()["provider"], "codex")

    def test_unreported_usage_stops_budgeted_provider(self):
        auth = dict(loggedIn=True, authMethod="claude.ai", apiProvider="firstParty", subscriptionType="max")
        self.run_mock.side_effect = [
            subprocess.CompletedProcess([], 0, json.dumps(auth)),
            subprocess.TimeoutExpired("claude", 1),
        ]
        router = self.live(max_usd=1, timeout=1)
        with self.assertRaisesRegex(CheckError, "estimate budget"):
            router.request("propose", PACKET)
        self.assertIsNone(router.summary()["estimated_usd"])
        self.assertEqual(self.run_mock.call_count, 2)

    def test_authorize_exact_retry_and_reject_review_feedback(self):
        def validate(_):
            raise CheckError("private message")
        def diagnose(_, error):
            return dict(code="wrong_type", retryable=True)
        router = self.live(permit=lambda stage, packet: packet == PACKET)
        with patch.object(router, "_response", return_value=DRAFT) as sends:
            with self.assertRaisesRegex(CheckError, "scope"):
                router.request("propose", PACKET, validate=validate, feedback=diagnose)
            self.assertEqual(1, sends.call_count)
        self.assertNotIn("private message", router.path.read_text())
        with self.assertRaisesRegex(CheckError, "feedback"):
            router.request("review", PACKET, validate=validate, feedback=diagnose)
        self.run_mock.assert_not_called()
