"""Typed observation proposals over synthetic slot bodies."""
from pathlib import Path
import tempfile
import unittest

from srbl_core import protocol_accounting, slot_invariants, storage_effects
from srbl_core.execution import write_json
from srbl_core.pipeline import read

ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "tests/workflow/slot_returns.rs").read_text()


def infer(text):
    methods = []
    for name, row in storage_effects.extract(text)["endpoints"].items():
        inputs = [dict(name=k, type=v) for k, v in row["inputs"].items()]
        types = storage_effects.result_types(row["output"])
        outputs = [{"tuple": {"value_types": types}}] if len(types) > 1 else types
        methods.append(dict(name=name, abi=dict(name=name, inputs=inputs, outputs=outputs)))
    scan = dict(packages={"p": dict(endpoints=methods)})
    proposal, = protocol_accounting.infer(scan, {"p": text})
    return proposal


class InferredReturns(unittest.TestCase):
    def test_synthetic_observations(self):
        proposal = infer(SOURCE)
        self.assertEqual(proposal["intent"], "inferred")
        self.assertFalse(proposal["locked"])
        self.assertEqual(proposal["stateful"]["specification"]["returns"],
                         read(ROOT / "tests/storage-invariants/returns.json")["returns"])

    def test_final_read(self):
        text = SOURCE.replace("        next\n", "        store.get(&Slot::Upper).unwrap()\n")
        spec = infer(text)["stateful"]["specification"]
        self.assertEqual(spec["returns"]["increase"], [{"post": "upper"}])

    def test_inline_reads(self):
        text = SOURCE.replace("(lower, next)", "(lower, store.get(&Slot::Lower).unwrap())")
        text = text.replace("        next\n", "        return store.get(&Slot::Upper).unwrap();\n")
        spec = infer(text)["stateful"]["specification"]
        self.assertEqual(spec["returns"], read(ROOT / "tests/storage-invariants/returns.json")["returns"])

    def test_order_and_arguments(self):
        for result, expected in [
            ("(next, amount)", [{"post": "lower"}, {"argument": "amount"}]),
            ("(lower - amount, lower)", [{"post": "lower"}, {"pre": "lower"}]),
            ("(lower, lower + amount)", None), ("(lower, 1u32)", None)]:
            spec = infer(SOURCE.replace("(lower, next)", result))["stateful"]["specification"]
            self.assertEqual(spec["returns"].get("decrease"), expected)
            self.assertEqual(spec["returns"]["increase"], [{"post": "upper"}])


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def test_lean(self):
            spec = infer(SOURCE)["stateful"]["specification"]
            with tempfile.TemporaryDirectory() as work:
                path = Path(work) / "spec.json"
                write_json(path, spec)
                result = slot_invariants.verify(path, Path(work) / "proof", storage_effects.extract(SOURCE), ROOT)
                self.assertEqual(result["status"], "checked_under_model")
                for name in spec["returns"]:
                    self.assertIn("SlotModel.return_" + name, result["theorem_types"])

    unittest.main()
