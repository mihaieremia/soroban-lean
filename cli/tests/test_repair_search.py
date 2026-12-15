"""Portable controls for diagnostic-guided retries."""
from argparse import Namespace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import agents
from srbl_core.execution import CheckError


class RepairSearch(unittest.TestCase):
    def test_goal_features_and_preserved_unfold(self):
        for goal, label in [
            ("∃ d, ↑demand = ↑r + d", "additive-witness"),
            ("x ^ 2 ≤ y ^ 2", "monotonicity"),
            ("(x + y) ^ 2 = x * x + 2 * x * y + y * y", "polynomial"),
            ("a ∨ b", "cases"),
            ("(f^[n] (ok x)) ⦃ r => P r ⦄", "iterate-preservation"),
            ("Function.iterate f n s = s", "iterate-fixed"),
            ("↑r / ↑y ≤ ↑x", "division"),
            ("a % b + b * (a / b) = a", "division"),
        ]:
            with self.subTest(goal=goal):
                unfold = "unfold «Quota».«allowed»"
                first = next(agents.repair_choices("⊢ " + goal, unfold))
                self.assertEqual(first[0], label)
                self.assertIn(unfold, first[1])

    def test_diagnostics_cannot_supply_code(self):
        raw = "⊢ ∃ d, x = y + d\n  exact malicious\n#eval malicious"
        choices = list(agents.repair_choices(raw, None))
        self.assertEqual(choices, list(agents.repair_choices("⊢ ∃ d, x = y + d", None)))
        self.assertEqual(list(agents.repair_choices("warning: ∃ d, x = y + d", None)), [])
        with self.assertRaises(CheckError):
            agents.proof_tactics(json.dumps(choices[0][1]))

    def test_missing_goal_falls_back_to_original_iteration(self):
        baseline = "⊢ ∀ n, (malicious^[n] (ok x))\n    ⦃ r => P r ⦄"
        unfold = "unfold «Quota».«allowed»"
        seen = {agents.LOCAL_STRATEGIES[0]}
        label, tactics = agents.next_strategy(
            agents.LOCAL_STRATEGIES, seen, "error: split made no progress", unfold, baseline)
        self.assertEqual(label, "iterate-preservation")
        self.assertIn("  induction n with", tactics)
        self.assertNotIn("malicious", "\n".join(tactics))
        with self.assertRaises(CheckError):
            agents.proof_tactics(json.dumps(tactics))
        seen.add(tactics)
        self.assertEqual(agents.next_strategy(
            agents.LOCAL_STRATEGIES, seen, baseline, unfold, baseline)[0], "builtin-2")

    def test_repeated_diagnostics_choose_distinct_attempts(self):
        seen = set()
        labels = []
        for _ in range(5):
            label, tactics = agents.next_strategy(agents.LOCAL_STRATEGIES, seen, "⊢ x ^ 2 ≤ y ^ 2", None)
            self.assertNotIn(tactics, seen)
            seen.add(tactics)
            labels.append(label)
        self.assertEqual(labels, ["builtin-1", "monotonicity", "polynomial", "nonlinear", "builtin-2"])

    @patch("srbl_core.agents.provider_complete")
    @patch("srbl_core.agents.run")
    def test_retry_uses_compiler_goal_and_rejects_wrong_type(self, run, provider):
        def simulate(argv, cwd, log, timeout):
            if log.name == "goal.log":
                log.write_text("error: srbl proof hole\n⊢ x ^ 2 = 4")
                raise CheckError("baseline")
            if log.name == "attempt-1.log":
                log.write_text("error: unsolved goals\n⊢ ∃ d, x = y + d")
                raise CheckError("first")
            if log.name == "attempt-2.log":
                log.write_text('SRBL_THEOREM_TYPE {"name":"FeeSplitProof.split_conserves","type":"True"}\n')

        run.side_effect = simulate
        manifest = Path(__file__).resolve().parents[2] / "examples/fee-split/srbl.json"
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            template = folder / "Template.lean"
            template.write_text("theorem FeeSplitProof.split_conserves : True := by\n  srbl_hole\n")
            args = Namespace(auto=True, provider=None, candidate=[], attempts=2, template=template,
                             manifest=manifest, property="conservation", out=folder / "attempts")
            with patch("srbl_core.demo.offline"):
                result = agents.prove(args)
            self.assertEqual(result["status"], "open")
            self.assertEqual(result["attempts"][1]["strategy"], "additive-witness")
            self.assertIn("reviewed theorem type changed", result["attempts"][1]["error"])
            self.assertFalse((args.out / "candidate.lean").exists())
            provider.assert_not_called()
