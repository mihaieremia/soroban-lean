"""Integration controls for hybrid requirement routing, proof credit and resume."""
from argparse import Namespace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import hybrid, hybrid_session, obligations
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest, write_json
from srbl_core.routing import Router


class Hybrid(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        src = self.root / "lib.rs"
        src.write_text("pub fn cap(env: Env, state: u32, limit: u32) -> u32 { state.min(limit) }")
        abi = dict(name="cap", inputs=[dict(name=k, type="u32") for k in ("state", "limit")], outputs=["u32"])
        self.scan = dict(status="completed", workspace=str(self.root), packages={"p": dict(
            status="discovered", endpoints=[dict(name="cap", abi=abi)], project=dict(source="lib.rs"))})
        self.spec = self.root / "spec.json"
        write_json(self.spec, dict(format="srbl-spec-v1", properties=[
            dict(id="policy", description="Upper bound", operation="min")]))
        self.design = self.root / "design.md"
        self.design.write_text("cap: Return the smaller input.\ncap: Pick the lesser quantity.")
        self.args = Namespace(spec=self.spec, design=self.design, mode="hybrid", independent_judge=False)
        self.responses = [dict(predicate=dict(operation="min"), domain="all", assumptions=[]),
                          dict(status="matched", domain="all", assumptions=[], issues=[])]

    def test_only_unresolved_routed_and_fresh_offline_replay(self):
        router = Router(self.root, provider="recorded", responses=self.responses)
        plan, reviews = hybrid._draft(self.args, self.scan, router)
        self.assertEqual(list(reviews), ["design-L2"])
        self.assertEqual(router.summary()["requests"], 2)
        self.assertEqual(len(obligations.to_spec(plan)["properties"]), 3)
        with patch("srbl_core.routing._claude", side_effect=AssertionError):
            self.assertEqual(hybrid._draft(self.args, self.scan, Router(self.root)), (plan, reviews))

    def test_offline_never_routes_unresolved(self):
        self.args.mode = "offline"
        router = Router(self.root)
        with patch.object(router, "request", side_effect=AssertionError):
            plan, reviews = hybrid._draft(self.args, self.scan, router)
        self.assertFalse(reviews)
        self.assertEqual([r["status"] for r in plan["obligations"]], ["ready", "ready", "open"])

    def test_timeout_preserves_locked_claim(self):
        router = Router(self.root, provider="recorded", responses=[{"_error": "timeout"}], attempts=1)
        plan, reviews = hybrid._draft(self.args, self.scan, router)
        self.assertEqual(reviews["design-L2"]["status"], "open")
        self.assertEqual(plan["obligations"][0]["predicate"], {"operation": "min"})
        self.assertEqual(plan["obligations"][2]["status"], "open")

    def test_evidence_and_intent_separate(self):
        router = Router(self.root, provider="recorded", responses=self.responses)
        plan, _ = hybrid._draft(self.args, self.scan, router)
        item = plan["obligations"][-1]
        source = dict(assumptions=["Env modeled by Unit"], sources={}, tools={}, lock_sha256="a"*64,
                      dependencies_sha256="b"*64)
        row = dict(status="proved_under_assumptions", statement_sha256="c"*64, proof_sha256="d"*64,
                   root="Contract.cap", translation_review=dict(status="matched"), replay="passed")
        def result():
            return hybrid._verdict(item, [("p::cap", row)], dict(status="open"), source, True)
        self.assertEqual((result()["status"], result()["intent"]), ("proved", "open"))
        row["translation_review"]["status"] = "blocked"
        self.assertEqual(result()["status"], "open")
        row["translation_review"]["status"] = "matched"
        row.pop("proof_sha256")
        self.assertEqual(result()["status"], "open")

    def test_changed_evidence(self):
        report = dict(format=hybrid.FORMAT, artifacts={"lib.rs": digest(self.root / "lib.rs")})
        write_json(self.root / "hybrid.json", dict(report, sha256=fingerprint(report)))
        hybrid._receipt(self.root)
        (self.root / "lib.rs").write_text("changed")
        with self.assertRaises(CheckError):
            hybrid._receipt(self.root)

    def test_interrupted_session_and_changed_inputs(self):
        base = self.root / "run"
        config = Namespace(**dict.fromkeys(hybrid_session.PATHS), **dict.fromkeys(hybrid_session.OPTIONS))
        config.out = base
        config.workspace = self.root
        config.attempts = 2
        resume = Namespace(directory=base, jobs=None, attempts=None, budget=None, timeout=None, stop_after=None)
        with patch.object(hybrid, "_inputs", return_value={"source": "initial"}), \
                patch.object(hybrid, "_execute", side_effect=CheckError("timeout")):
            with self.assertRaises(CheckError):
                hybrid_session.start(config)
        self.assertEqual(hybrid_session.load(base)["status"], "interrupted")
        with patch.object(hybrid, "_inputs", return_value={"source": "changed"}):
            with self.assertRaisesRegex(CheckError, "inputs changed"):
                hybrid_session.resume(resume)
        response = dict(status="satisfied", exit_code=0, sha256="d"*64)
        with patch.object(hybrid, "_inputs", return_value={"source": "initial"}), \
                patch.object(hybrid, "_execute", return_value=response):
            self.assertEqual(hybrid_session.resume(resume), response)
        self.assertEqual(hybrid_session.current(base), base / "restart-1")
        self.assertEqual(len(hybrid_session.load(base)["attempts"]), 2)

    def test_candidate_key_invalidation(self):
        lean = self.root / "lean"
        module = lean / "EndpointScan"
        module.mkdir(parents=True)
        helper = module / "Funs.lean"
        helper.write_text("def helper := 0")
        ctx = hybrid.Orchestration(dict(lockfile=dict(after_sha256="a"*64)),
                                   Namespace(attempts=1, auto_repair=False), None, None)
        def key(statement="a", model="b"):
            row = dict(root="Contract.cap", imported_models={"SorobanLean.Host": model})
            self.assertIsNone(ctx.candidate(row, lean, statement, {"operation": "min"}))
            return row["candidate_key"]
        first = key()
        self.assertNotEqual(first, key(statement="c"))
        self.assertNotEqual(first, key(model="c"))
        helper.write_text("def helper := 1")
        self.assertNotEqual(first, key())
        nested = module / "Helpers" / "Funs.lean"
        nested.parent.mkdir()
        nested.write_text("def value := 1")
        prior = key()
        nested.write_text("def value := 2")
        self.assertNotEqual(prior, key())

    def test_resume_uses_completed_attempt_not_new_output(self):
        base = self.root / "partial"
        base.mkdir()
        state = dict(attempts=[dict(path=".", status="incomplete")], status="incomplete")
        write_json(base / "hybrid.json", {})
        args = Namespace()
        report = dict(status="satisfied", exit_code=0, sha256="d"*64)
        with patch.object(hybrid, "_execute", return_value=report) as execute:
            hybrid_session._advance(base, state, args)
        self.assertEqual(args.previous_attempt, base)
        self.assertEqual(execute.call_args.args[1], base / "restart-1")
