"""Per-key conditional accounting proofs and their evidence boundary."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from srbl_core import slot_drafts, state_candidates, storage_effects
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, write_json

ROOT = Path(__file__).resolve().parents[1]


class Drafts(unittest.TestCase):
    def setUp(self):
        self.effects = storage_effects.extract((ROOT / "tests/workflow/slot_returns.rs").read_text())
        method = self.effects["endpoints"]["decrease"]
        self.abi = {"outputs": ["u32", "u32"]}
        self.items = []
        for p, _ in state_candidates._goals(method, self.effects["fields"]):
            p["result"] = dict(abi=self.abi["outputs"], expressions=method["result_expressions"])
            row = dict(id=p["operation"], entrypoints=["p::decrease"], kind="accounting",
                       status="open", intent="inferred", source="inferred", locked=False,
                       dependencies=dict(abi_sha256=fingerprint(self.abi)), predicate=p)
            self.items.append((row, "decrease"))

    def test_exact(self):
        row, name = self.items[-1]
        def match(candidate):
            return slot_drafts.match(candidate, self.effects, "p", self.abi)
        self.assertEqual(match(row), name)
        for key, value in (("amount", "other"), ("sign", 1)):
            changed = deepcopy(row)
            changed["predicate"]["observations"][0][key] = value
            self.assertRaises(ValueError, match, changed)
        changed = deepcopy(row)
        changed["predicate"]["result"]["expressions"].reverse()
        self.assertRaises(ValueError, match, changed)
        self.assertRaises(CheckError, match, dict(row, locked=True))
        self.assertRaises(CheckError, match, dict(row, dependencies=dict(abi_sha256="changed")))

    def test_unbound(self):
        parent = dict(stateful=dict(package="p", specification=dict(format="srbl-slots-v1")),
                      status="checked_under_model", replay="passed", model_report="binding.json",
                      checks=[dict(receipt="old")], entrypoints=["p::decrease"])
        row = self.items[-1][0]
        with tempfile.TemporaryDirectory() as work:
            write_json(Path(work) / "binding.json", {"sha256": "new"})
            slot_drafts.discharge([parent, row], Path(work), ROOT)
        self.assertEqual(row["status"], "open")
        self.assertEqual(row["diagnostics"], ["different slot binding"])


if __name__ == "__main__":
    class Replay(Drafts):
        def test_tuple(self):
            with tempfile.TemporaryDirectory() as work:
                report = slot_drafts._prove(Path(work) / "proof", ROOT, self.items, self.effects)
                self.assertEqual(report["correspondence"], "open")
                self.assertEqual(len(report["claims"]), 2)
                self.items[-1][0]["predicate"]["observations"][0]["sign"] = 1
                self.assertRaises(CheckError, slot_drafts._prove, Path(work) / "wrong", ROOT,
                                  self.items, self.effects)

    unittest.main()
