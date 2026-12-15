"""Plans are proposals, even when all entry points have a supplied rule."""
from argparse import Namespace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError, write_json
from srbl_core.planning import draft_rule, plan


class PlanningTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        root = Path(work.name)
        self.args = Namespace(package="p", scan=root / "scan", requirements=root / "requirements",
                              rust_inventory=root / "inventory", out=root / "draft",
                              provider="prompt", model=None, module="Generated")
        rows = [{"name": "split", "evidence": [{"opaque_callees": ["sdk::storage"]}]},
                {"name": "other", "evidence": []}]
        write_json(self.args.scan, {"packages": {"p": {"status": "discovered", "endpoints": rows},
                                                "broken": {"status": "build_failed"}},
                                    "revision": None, "status": "incomplete_inventory"})
        self.rule = {"id": "fee", "theorem": "Proof.cap", "endpoint": "split", "template": "capped-fee",
                     "source": "requirements.md", "statement": "exact cap"}
        write_json(self.args.requirements, [self.rule])
        self.fn = {"id": 0, "name": "split", "local": True, "public": True,
                   "body_available": True, "lean_candidates": ["Actual.split"]}
        write_json(self.args.rust_inventory, [self.fn])

    def test_partial_plan_and_offline_template(self):
        with patch("srbl_core.planning.provider_complete") as remote:
            result = plan(self.args)
            remote.assert_not_called()
        self.assertEqual(result["unassigned"], ["other"])
        doc = json.loads(Path(result["report"]).read_text())
        self.assertEqual(doc["failed_packages"], ["broken"])
        self.assertEqual(doc["status"], "review_required")
        self.assertIn("Actual.split", (self.args.out / "Signatures.lean.in").read_text())
        self.assertIn("srbl_hole", (self.args.out / "Rule1.lean.in").read_text())
        self.assertFalse((self.args.out / "theorems.lock.json").exists())
        with self.assertRaises(FileExistsError):
            plan(self.args)

    def test_ambiguous_root_stays_open(self):
        write_json(self.args.rust_inventory, [self.fn, dict(self.fn, id=1)])
        report = json.loads(Path(plan(self.args)["report"]).read_text())
        self.assertEqual(report["requirements"][0]["status"], "needs_signature")
        self.assertFalse((self.args.out / "Rule1.lean.in").exists())

    def test_incomplete_or_duplicate_requirement(self):
        for reqs in ([dict(self.rule, endpoint="missing")], [self.rule] * 2, [dict(self.rule, source="")]):
            write_json(self.args.requirements, reqs)
            with self.assertRaises(CheckError):
                plan(self.args)
            self.assertFalse(self.args.out.exists())

    def test_read_back_needs_writer_and_core(self):
        rule = dict(self.rule, endpoint="get", template="read-back")
        with self.assertRaises(CheckError):
            draft_rule(rule, {"get": {"evidence": [{}]}, "set": {"evidence": [{}]}}, {})
        draft = draft_rule(dict(rule, writer="set", write_core="App.write"),
                           {"get": {"evidence": [{}]}, "set": {"evidence": [{}]}}, {"get": [{"lean": ["App.read"]}]})
        self.assertEqual(draft["property"]["endpoints"], ["get", "set"])
        self.assertIn("App.read next", draft["signature"])

    def test_workspace_matrix(self):
        from srbl_core.goals import load_goals
        from srbl_core.planning import matrix
        doc = load_goals(Path(__file__).resolve().parents[2] / "examples/verification/storage.goals.json")
        entry = {"name": "get_limit", "status": "adapter_required", "evidence": []}
        package = {"status": "discovered", "endpoints": [entry, dict(entry, name="unseen")]}
        scan = {"packages": {"storage-contract": package, "other": package,
                             "failed": {"status": "build_failed", "endpoints": []}}}
        rows = matrix(scan, {"storage-contract": doc}, {"storage-contract"})
        self.assertEqual(rows["other"]["endpoints"]["get_limit"]["state"], "excluded")
        self.assertEqual(rows["failed"]["inventory"], "build_failed")
        chosen = rows["storage-contract"]
        self.assertEqual(chosen["missing_exports"], ["announce_limit", "set_limit"])
        self.assertEqual(chosen["endpoints"]["get_limit"]["state"], "unresolved")
        self.assertIn(["limit-slot-type", "preservation/unseen", None], chosen["obligations"])
        self.assertEqual(chosen["goals"], doc["goals"])
