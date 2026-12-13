"""Portable controls for the local Lean runner and its portable receipts."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import reviewed_replay as runner
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError


class ReviewedReplay(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.out = self.root / "candidate"
        self.inputs = dict(prelude="def f (x : Nat) := x + 1",
                           statements={"Foo.growth": "∀ x : Nat, f x > x"},
                           proofs={"Foo.growth": "by\n  intro x\n  unfold f\n  omega"})
        self.steps = []
        self.changed = None
        self.missing = None
        self.duplicate = None
        self.audit = self.root / ".lake/build/lib/lean/SorobanLean/ProofAudit.olean"
        for path in [self.root / "lean-toolchain", self.root / "SorobanLean/ProofAudit.lean", self.audit]:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("test")

    def lean(self, cmd, cwd, log, *, env, timeout):
        folder, source = cmd[-2:]
        stage = folder.name
        self.steps.append(stage)
        self.assertEqual(source, folder / runner.PROOF_FILE)
        self.assertEqual(cwd, self.root)
        self.assertEqual(env["GIT_ALLOW_PROTOCOL"], "file")
        self.assertNotIn("LEAN_PATH", env)
        if stage == "freeze":
            self.assertNotIn("omega", source.read_text())
        else:
            self.assertIn("#audit_local_soroban_theorem Foo.growth", source.read_text())
        result = dict(name="Foo.growth", type="changed" if stage == self.changed else "oneType")
        text = "SRBL_THEOREM_TYPE " + json.dumps(result) + "\n"
        if stage == self.duplicate:
            text += text
        if stage != self.missing:
            text += "SrblProof: 2 declarations audited; axioms used: []\n" + runner._MARK + "\n"
        log.write_text(text)

    def verify(self):
        with patch.object(runner, "run", self.lean):
            return runner.check(self.root, self.out, **self.inputs)

    def test_receipt_and_drifts(self):
        result = self.verify()
        self.assertEqual(self.steps, ["freeze", "proof", "replay"])
        self.assertEqual(result["statement_text_sha256"]["Foo.growth"],
                         sha256(self.inputs["statements"]["Foo.growth"].encode()).hexdigest())
        runner.validate(result, expected_inputs_sha256=fingerprint(self.inputs))
        with self.assertRaises(CheckError):
            runner.validate(result, expected_inputs_sha256=fingerprint({}))
        with self.assertRaisesRegex(CheckError, "fresh"):
            self.verify()
        for rel in (*result["artifacts"], "receipt.json"):
            with self.subTest(path=rel):
                path = self.out / rel
                before = path.read_bytes()
                path.write_bytes(before + b"x")
                with self.assertRaises(CheckError):
                    runner.validate(result)
                path.write_bytes(before)

    def test_reject_changed_frozen_statement(self):
        self.changed = "proof"
        with self.assertRaisesRegex(CheckError, "frozen proposition"):
            self.verify()
        self.assertEqual(self.steps, ["freeze", "proof"])
        self.assertFalse((self.out / "receipt.json").exists())

    def test_reject_missing_replay_audit(self):
        self.missing = "replay"
        with self.assertRaisesRegex(CheckError, "module audit"):
            self.verify()
        self.assertFalse((self.out / "receipt.json").exists())

    def test_duplicate_type_emission(self):
        self.duplicate = "freeze"
        with self.assertRaisesRegex(CheckError, "duplicate"):
            self.verify()

    def test_changed_dependency(self):
        def changed(*args, **kwargs):
            self.lean(*args, **kwargs)
            self.audit.write_text("changed")
        with patch.object(runner, "run", changed), self.assertRaisesRegex(CheckError, "dependencies"):
            runner.check(self.root, self.out, **self.inputs)

    def test_dependency_pins_select_project(self):
        simple = self.verify()
        self.assertEqual(runner.dependencies(self.root, self.inputs["prelude"]), simple["dependencies"])
        with self.assertRaisesRegex(CheckError, "missing primed"):
            runner.dependencies(self.root, "import Aeneas")
        seed = self.root / "examples/fee-split/lean"
        for name in ("lean-toolchain", "lake-manifest.json",
                     ".lake/packages/aeneas/backends/lean/.lake/build/lib/lean/Aeneas.olean"):
            (seed / name).parent.mkdir(parents=True, exist_ok=True)
            (seed / name).write_text("test")
        pins = runner.dependencies(self.root, "import Aeneas")
        self.assertEqual(len(pins), len(simple["dependencies"]) + 3)

    def test_reject_unsupported_generated_text(self):
        for proof in ("by sorry", "by admit", "by native_decide", "by exact sorryAx _ true",
                      "by trivial\naxiom bypass : False", "by trivial\n#eval IO.println 1",
                      "by trivial\ntheorem other : True := by trivial", "by run_tac skip"):
            with self.subTest(proof=proof), self.assertRaises(CheckError):
                self.inputs["proofs"]["Foo.growth"] = proof
                self.verify()
        self.assertEqual(self.steps, [])

    def test_reject_incomplete_or_extra_theorem(self):
        for wrong in ({}, {"Other": "by rfl"}, {"Foo.growth": "by trivial", "Other": "by rfl"}):
            with self.subTest(proofs=wrong), self.assertRaises(CheckError):
                self.inputs["proofs"] = wrong
                self.verify()

    def test_reject_forged_receipt_identifiers(self):
        result = self.verify()
        changed = deepcopy(result)
        changed["statement_sha256"]["Foo.growth"] = "0" * 64
        changed["sha256"] = fingerprint({k: v for k, v in changed.items() if k != "sha256"})
        (self.out / "receipt.json").write_text(json.dumps(changed))
        with self.assertRaisesRegex(CheckError, "changed replay evidence"):
            runner.validate(changed)
