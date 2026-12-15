"""Portable controls for inferred, unapproved obligations."""
from argparse import Namespace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.drafts import typed_drafts
from srbl_core.execution import CheckError
from srbl_core.goals import load_goals
from srbl_core.planning import matrix, plan, start


def endpoint(name, inputs, outputs, effects=(), doc=""):
    abi = dict(name=name, inputs=[dict(name=k, type=v) for k, v in inputs], outputs=outputs, doc=doc)
    source = dict(lean=["Example." + name], rust="example::" + name, line=7, file="src/lib.rs",
                  mode="native", origin="crate", unresolved_calls=0, missing_function_ids=[],
                  opaque_callees=sorted("soroban_sdk::" + call for call in effects))
    return dict(name=name, status="translated", abi=abi, evidence=[source])


def fee():
    return endpoint("charge", [("amount", "u32"), ("requested_fee", "u32")],
                    [{"tuple": {"value_types": ["u32", "u32"]}}],
                    doc="Return the net amount and the charged fee. A requested fee above the\\n"
                        "available amount is capped, so the two parts always add up to `amount`.")


def store():
    common = ["env::storage", "storage::persistent"]
    return [
        endpoint("get_rate", [], [{"option": {"value_type": "u32"}}], common + ["storage::get"]),
        endpoint("set_rate", [("value", "u32")], [], common + ["storage::set"]),
        endpoint("announce_rate", [("author", "address"), ("value", "u32")], [],
                 ["address::require_auth", "env::events", "events::publish"]),
    ]


def scan(rows):
    package = dict(status="discovered", endpoints=rows, project={"contract": "rate/Cargo.toml",
                   "wasm": "target/rate.wasm"})
    return dict(revision="test", status="completed", packages={"rate": package})


class DraftTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_plan_preserves_attribution_and_does_not_assign(self):
        path = self.root / "scan"
        path.write_text(json.dumps(scan([fee()])))
        args = Namespace(scan=path, out=self.root / "draft", rust_inventory=None, requirements=None,
                         package=None, module=None, provider="prompt")
        result = plan(args)
        self.assertEqual(result["unassigned"], ["charge"])
        report = json.loads(Path(result["report"]).read_text())
        draft, = report["typed_drafts"]
        self.assertEqual(draft["status"], "review_required")
        self.assertEqual(draft["source"]["split"]["rust"], "example::charge")
        self.assertEqual(set(draft["obligations"]), {"success", "failure", "witness"})
        self.assertEqual(set(p.name for p in args.out.iterdir()), {"plan.json", "prompt.txt", "skills.json", "TypedDrafts.lean.in"})

    def test_ambiguous_arithmetic_stays_open(self):
        for change in (lambda r: r["abi"].update(doc="unknown"),
                       lambda r: r["abi"]["inputs"][0].update(type="i32"),
                       lambda r: r["abi"]["inputs"].reverse(),
                       lambda r: r["evidence"][0].update(lean=["First", "Second"]),
                       lambda r: r["evidence"][0].update(opaque_callees=["other"]),
                       lambda r: r["evidence"][0].update(unresolved_calls=1),
                       lambda r: r["evidence"].extend(r["evidence"])):
            row = fee()
            change(row)
            result = matrix(scan([row]), {}, set())["rate"]
            self.assertFalse(result["typed_drafts"])
            self.assertTrue(result["endpoints"]["charge"]["questions"])

    def test_start_keeps_inferences_out_of_properties(self):
        args = Namespace(workspace=self.root, out=self.root / "start", goals=[], package=[], previous=None,
                         soroban_lean=None, features="rate/sample")
        with patch("srbl_core.demo.offline"), patch("srbl_core.scan.scan_workspace", return_value=scan(store())) as run:
            report = start(args)
        self.assertEqual(run.call_args.args[0].features, "rate/sample")
        row = report["packages"]["rate"]
        self.assertEqual(report["status"], "incomplete")
        path = args.out / row["draft"]
        manifest = json.loads(path.read_text())
        self.assertEqual(manifest["properties"], [])
        self.assertEqual(manifest["contract"], "rate/Cargo.toml")
        self.assertEqual(manifest["wasm"], "target/rate.wasm")
        self.assertTrue(path.with_name("TypedDrafts.lean.in").is_file())
        pair, invariant = row["typed_drafts"]
        self.assertIn("(read after).2", pair["obligations"]["success"])
        self.assertIn("initialization", invariant["obligations"])
        self.assertEqual(set(invariant["endpoints"]), set(row["endpoints"]))
        for alias in invariant["source"]:
            for prefix in ("preserve_", "failure_"):
                self.assertIn(prefix + alias, invariant["obligations"])

    def test_partial_and_ambiguous_storage(self):
        rows = store() + [endpoint("other", [], [])]
        self.assertEqual([d["template"] for d in typed_drafts(scan(rows)["packages"]["rate"])], ["read-after-write"])
        rows[1]["evidence"][0]["opaque_callees"].pop()
        self.assertFalse(typed_drafts(scan(rows)["packages"]["rate"]))
        self.assertFalse(matrix(scan(store()), {}, {"rate"})["rate"]["properties"])

    def test_omitted_transition_in_goal_and_map(self):
        path = Path(__file__).resolve().parents[2] / "examples/verification/storage.goals.json"
        with self.assertRaisesRegex(CheckError, "every ABI transition"):
            load_goals(path, endpoints=["set_limit", "get_limit", "announce_limit", "new_transition"])
