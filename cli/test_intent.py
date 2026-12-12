"""Offline owner policies. Run directly with the wheel Python and -I for Lean checks."""
from argparse import Namespace
import json
import subprocess
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.agents import assist, STEPS
from srbl_core.execution import CheckError, digest, write_json
from srbl_core.planning import plan


def row(endpoint, args, outputs, effects=()):
    inputs = [dict(name=name, type="address" if name == "author" else "u32") for name in args]
    source = dict(lean=["Example." + endpoint], rust="example::" + endpoint, line=7, file="src/lib.rs",
                  mode="native", origin="crate", unresolved_calls=0, missing_function_ids=[],
                  opaque_callees=sorted("soroban_sdk::" + call for call in effects))
    return dict(name=endpoint, status="translated", abi=dict(name=endpoint, inputs=inputs, outputs=outputs),
                evidence=[source])


def request(name, endpoint, statement, **options):
    return dict(id=name, endpoint=endpoint, source=f"intent.md#{name}", statement=statement,
                template=name, theorem="Demo." + name.replace("-", "_"), **options)


class Intent(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.args = Namespace(package="demo", scan=self.root / "scan", requirements=self.root / "input",
                              rust_inventory=None, module=None, out=self.root / "plan", provider="prompt")
        pair = [{"tuple": {"value_types": ["u32", "u32"]}}]
        self.rows = [
            row("save", ["value"], [], ["env::storage", "storage::persistent", "storage::set"]),
            row("publish", ["author", "value"], [], ["address::require_auth"]),
            row("split", ["amount", "requested_fee"], pair),
            row("quote", ["amount", "rate"], pair),
        ]
        self.items = [
            request("storage-persistence", "save", "Preserve the committed limit and unrelated keys.", key="LIMIT"),
            request("authorization-success", "publish", "Success requires the author's grant."),
            request("scoped-context", "publish", "Record the value only in this contract's history."),
            request("financial-conservation", "split", "Return the entire input as net plus charge."),
            request("rounded-fee", "quote", "Round the charge down.", rounding="floor", denominator=10000),
        ]

    def generate(self):
        write_json(self.args.scan, dict(revision="fixture", status="completed",
                   packages={"demo": dict(status="discovered", endpoints=self.rows)}))
        write_json(self.args.requirements, self.items)
        return json.loads(Path(plan(self.args)["report"]).read_text())

    def session(self, report, index):
        path = self.root / "manifest"
        base = Path(__file__).resolve().parents[1] / "examples/fee-split/exact-fee.json"
        props = [entry["property"] for entry in report["requirements"]]
        write_json(path, dict(json.loads(base.read_text()), package="demo", properties=props))
        fixture = self.root / "advice"
        write_json(fixture, dict.fromkeys(STEPS, "Keep obligations open pending independent review."))
        return Namespace(manifest=path, plan=self.args.out / "plan.json", property=props[index]["id"],
                         provider="prompt", model=None, max_calls=0, timeout=5, fixture=fixture, resume=False,
                         out=self.root / f"session{index}")

    @patch("srbl_core.agents.provider_complete")
    def test_scoped_prompts(self, provider):
        report = self.generate()
        self.assertEqual(len(report["typed_drafts"]), len(self.items))
        for index, draft in enumerate(report["typed_drafts"]):
            self.assertEqual(draft["requirement"], self.items[index])
            self.assertTrue({"success", "failure", "witness", "preservation"} <= draft["obligations"].keys())
            args = self.session(report, index)
            result = assist(args)
            self.assertEqual((result["status"], result["review"], result["calls"]), ("draft", "required", 0))
            self.assertEqual(result["identity"]["plan_sha256"], digest(args.plan))
            for stage in STEPS:
                text = (args.out / (stage + ".prompt.txt")).read_text()
                self.assertIn(self.items[index]["source"], text)
                self.assertEqual(text.count("intent.md#"), 1)
        self.assertFalse(list(self.root.rglob("*.lock.json")))
        provider.assert_not_called()

    @patch("srbl_core.agents.provider_complete")
    def test_local_implementation(self, provider):
        args = self.session(self.generate(), 0)
        args.implementation = self.root / "excerpt.rs"
        args.implementation.write_text("fn sample() {}")
        assist(args)
        self.assertIn("fn sample()", (args.out / "draft.prompt.txt").read_text())
        args.resume = True
        args.implementation.write_text("fn other() {}")
        with self.assertRaisesRegex(CheckError, "session inputs changed"):
            assist(args)
        args.provider, args.fixture, args.max_calls = "remote", None, 1
        with self.assertRaisesRegex(CheckError, "local prompt"):
            assist(args)
        provider.assert_not_called()

    def test_policy_is_explicit(self):
        for updates in (dict(denominator=True), dict(denominator=0), dict(denominator=1), dict(denominator=2**32),
                        dict(rounding="default"), dict(unrecognized="policy")):
            prior = self.items[-1]
            self.items[-1] = dict(prior, **updates)
            with self.assertRaises(CheckError):
                self.generate()
            self.items[-1] = prior
        self.items[0]["key"] = ""
        with self.assertRaises(CheckError):
            self.generate()

    def test_rounding(self):
        ceil = dict(self.items[-1], id="up", rounding="ceiling", statement="Round up.", theorem="Demo.up")
        self.items.append(ceil)
        down, up = [d["obligations"] for d in self.generate()["typed_drafts"][-2:]]
        self.assertIn("+ 0) / 10000", down["rounding"])
        self.assertIn("+ 9999) / 10000", up["rounding"])
        self.assertNotEqual(down["witness"], up["witness"])
        if __name__ == "__main__":
            # The portable unit suite does not require Lean. The direct replay checks all
            # six structures and independently consumes the two exact witness fields.
            source = (self.args.out / "TypedDrafts.lean.in").read_text()
            checks = """
variable (E : Type) (run : UInt32 → UInt32 → Except E (UInt32 × UInt32))
example (h : Draft5 E run) : run 1 1 = .ok (1, 0) := h.witness
example (h : Draft6 E run) : run 1 1 = .ok (0, 1) := h.witness
"""
            subprocess.run(["lean", "--stdin"], input=source + checks, text=True, timeout=60, check=True)

    def test_incomplete_effects(self):
        self.rows[1]["evidence"][0]["opaque_callees"] = []
        report = self.generate()
        self.assertIn("question", report["requirements"][1])
        self.assertEqual(len(report["typed_drafts"]), 3)
        with self.assertRaises(CheckError):
            assist(self.session(report, 1))

    def test_mismatch_and_resume(self):
        report = self.generate()
        args = self.session(report, 0)
        assist(args)
        args.resume = True
        write_json(args.plan, dict(report, revision="changed"))
        with self.assertRaisesRegex(CheckError, "session inputs changed"):
            assist(args)
        write_json(args.plan, dict(report, package="other"))
        with self.assertRaisesRegex(CheckError, "this package"):
            assist(args)
        report["typed_drafts"][0]["obligations"]["success"] = "True"
        write_json(args.plan, report)
        with self.assertRaisesRegex(CheckError, "differs from its policy"):
            assist(args)


if __name__ == "__main__":
    unittest.main()
