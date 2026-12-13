"""Portable controls and direct signed/unsigned Lean refutation checks."""
from pathlib import Path
import tempfile
import unittest

from srbl_core.automatic import propose
from srbl_core.execution import CheckError, run
from srbl_core.lean import PROOF_FILE, signature_hashes
from srbl_core.source_replay import prepare, replay
from srbl_core.typed_rule import compile_rule
from srbl_core.typed_witness import counterexample, samples


ROOT = Path(__file__).resolve().parents[1]
SIGNED = dict(name="clip", inputs=[dict(name="net", type="i64")], outputs=["i64"])
LOWER = dict(requires=[{"lt": [{"arg": "net"}, 0]}],
             ensures=[{"eq": [{"result": True}, {"arg": "net"}]}])
ADD = dict(name="total", inputs=[dict(name=x, type="u32") for x in ("a", "b")], outputs=["u32"])
SUM = dict(ensures=[{"eq": [{"result": True}, {"add": [{"arg": "a"}, {"arg": "b"}]}]}])


class Samples(unittest.TestCase):
    def test_signed_and_unsigned(self):
        points = samples(LOWER, SIGNED)
        self.assertIn((-1,), points)
        self.assertIn((-(2**63),), points)
        self.assertIn((2**63 - 1,), points)
        pairs = samples(SUM, ADD)
        self.assertIn((2**32 - 1, 2**32 - 1), pairs)
        self.assertTrue(all(0 <= n < 2**32 for row in pairs for n in row))
        self.assertEqual(len(set(pairs)), len(pairs))
        self.assertLessEqual(len(pairs), 24)

    def test_boundaries(self):
        guard = {"and": [{"ge": [{"arg": "a"}, 150]}, {"gt": [22000, {"old": "b"}]}]}
        points = samples(dict(SUM, requires=[guard]), ADD)
        self.assertIn((150, 21999), points)
        self.assertIn((151, 22000), points)
        self.assertEqual(samples({}, dict(inputs=[])), [()])
        self.assertEqual(samples({}, dict(inputs=[dict(type="bool")])), [(False,), (True,)])
        self.assertEqual(samples({}, dict(inputs=[dict(type="bytes")])), [])
        self.assertEqual(samples({}, dict(inputs=[dict(type="u32")] * 9)), [])

    def test_frozen_claim(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            path = folder / "Signatures.lean"
            path.write_text("def SourceRule.selected : Prop := True\n")
            with self.assertRaisesRegex(CheckError, "frozen"):
                counterexample(LOWER, SIGNED, "Test.clip", path, {"SourceRule.selected": "0" * 64},
                               folder, folder)
            self.assertFalse((folder / "typed-probe").exists())


if __name__ == "__main__":
    class OfflineLeanTests(unittest.TestCase):
        def test_direct_and_replay(self):
            with tempfile.TemporaryDirectory() as work:
                folder = Path(work)
                lean = folder / "lean"
                modules = lean / "EndpointScan"
                modules.mkdir(parents=True)
                (modules / "Funs.lean").write_text("""import Aeneas
open Aeneas Aeneas.Std Result
abbrev soroban_sdk.env.Env := Unit
def Test.clip (_env : soroban_sdk.env.Env) (x : Std.I64) : Result Std.I64 :=
  if x < 0#i64 then ok 0#i64 else ok x
def Test.total (_env : soroban_sdk.env.Env) (a b : Std.U32) : Result Std.U32 := a + b
""")
                prepare(lean, ROOT)
                run(["lake", "build", "EndpointScan"], lean, folder / "build.log", timeout=600)
                valid = dict(LOWER, requires=[{"ge": [{"arg": "net"}, 0]}])
                overflow = dict(requires=[{"eq": [{"arg": "a"}, 2**32 - 1]},
                                          {"eq": [{"arg": "b"}, 2]}], fails="panic")
                for i, (rule, abi, outcome) in enumerate([
                    (LOWER, SIGNED, "postcondition"),
                    (SUM, ADD, "unexpected_failure"),
                    (dict(fails="panic"), SIGNED, "unexpected_success"),
                    (valid, SIGNED, None),
                    (overflow, ADD, "wrong_failure"),
                ]):
                    with self.subTest(rule=rule):
                        out = folder / str(i)
                        out.mkdir()
                        root = "Test." + abi["name"]
                        supplied = dict(source="synthetic", **compile_rule(rule, abi))
                        prop, _, signature, _ = propose("", abi, root, supplied)
                        path = out / "Signatures.lean"
                        path.write_text(signature)
                        expected = signature_hashes(path, [prop["theorem"]], lean, out)
                        witness = counterexample(rule, abi, root, path, expected, lean, out)
                        if not outcome:
                            self.assertIsNone(witness)
                            self.assertFalse((out / "Counterexample.lean").exists())
                            continue
                        self.assertEqual(witness["outcome"], outcome)
                        if i == 0:
                            self.assertLess(witness["inputs"][0], 0)
                            self.assertNotEqual(witness["negation_sha256"], expected[prop["theorem"]])
                            (lean / PROOF_FILE).write_bytes((out / witness["proof"]).read_bytes())
                            replay(lean, ROOT, out / "replay", witness["theorem"],
                                   {witness["theorem"]: witness["negation_sha256"]})

    unittest.main()
