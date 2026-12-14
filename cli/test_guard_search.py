"""Encodable guards constrain the alias search; other guards stay labels and keep rows open."""
from pathlib import Path
import shutil
import tempfile
import unittest

from srbl_core import map_drafts, source_resolution, state_candidates
from test_map_drafts import BUGGY, HEADER
from test_record_drafts import ROOT, closure


def guarded(guard, base=BUGGY):
    return base.replace(HEADER, HEADER + f"        {guard}\n")


def settle(text, lean=False):
    ep = dict(name="swap", abi=dict(name="swap", outputs=[], inputs=[
        dict(name="token_in", type="address"), dict(name="amount_in", type="i128"),
        dict(name="token_out", type="address"), dict(name="amount_out", type="i128")]))
    package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
    root = tempfile.mkdtemp()
    Path(root, "lib.rs").write_text(text)
    scan = dict(workspace=root, status="completed", packages=dict(p=package))
    resolved = source_resolution.resolve(scan)
    closures = {"p::swap": closure(text, root="p::swap")}
    rows, coverage = state_candidates.analyze(scan, resolved, closures)
    shutil.rmtree(root)
    rows = {r["predicate"]["operation"]: r for r in rows}
    if lean:
        with tempfile.TemporaryDirectory() as out:
            map_drafts.discharge(list(rows.values()), resolved, Path(out), ROOT, closures)
    return rows, resolved, closures, coverage


def program(text, operation="storage_reconciliation"):
    rows, resolved, closures, _ = settle(text)
    (row, method, fields, field), = map_drafts.drafts_for([rows[operation]], resolved, closures)
    return map_drafts.program(method, fields, field), row


class GuardEncoding(unittest.TestCase):
    def test_atoms_and_labels(self):
        prog = dict(keys=["a", "b"], ints=["x"], opaque=["y"])
        self.assertEqual(map_drafts.guard_atoms("assert_ne!(a,b)", prog), [(("addr", "a"), "!=", ("addr", "b"))])
        self.assertEqual(map_drafts.guard_atoms("assert!(x>0&&y<=x)", prog),
                         [(("var", "x"), ">", ("lit", 0)), (("var", "y"), "<=", ("var", "x"))])
        for label in ("assert!(check(x))", "assert!(a<b)", "assert!(x>0||y==0)", "assert!(x.balance>0)"):
            self.assertIsNone(map_drafts.guard_atoms(label, prog), label)

    def test_search_respects_guards(self):
        prog, row = program(guarded("assert!(amount_in > 0);"))
        # The guard plus amount_in's i128 range (condition c).
        self.assertEqual(prog["guards"][0], (("var", "amount_in"), ">", ("lit", 0)))
        self.assertIn((("var", "amount_in"), "<=", ("lit", 2 ** 127 - 1)), prog["guards"])
        witness = map_drafts.counterexample(prog, row["predicate"])
        self.assertEqual(witness["aliases"], [["token_in", "token_out"]])
        # Distinct keys are required: the aliasing refutation disappears.
        prog, row = program(guarded("assert_ne!(token_in, token_out);"))
        self.assertIsNone(map_drafts.counterexample(prog, row["predicate"]))
        # A literal bound beyond the generic values moves them instead of losing the witness.
        prog, row = program(guarded("assert!(amount_in > 1000);"))
        witness = map_drafts.counterexample(prog, row["predicate"])
        self.assertGreater(witness["arguments"]["amount_in"], 1000)
        # Relational guards between arguments pick an ordering that passes them.
        prog, row = program(guarded("assert!(amount_out <= amount_in);"))
        witness = map_drafts.counterexample(prog, row["predicate"])
        self.assertLessEqual(witness["arguments"]["amount_out"], witness["arguments"]["amount_in"])
        # A guard no witness can pass yields no refutation.
        prog, row = program(guarded("assert!(amount_in < 0);"))
        prog["guards"].append((("var", "amount_in"), ">", ("lit", 0)))
        self.assertIsNone(map_drafts.counterexample(prog, row["predicate"]))

    def test_condition_a_only_straight_line_guards(self):
        # A guard inside a branch arm is part of a `branch` effect: a label, and the row stays open.
        text = guarded("if amount_in > 5 { assert!(amount_in > 10); }")
        prog, row = program(text)
        self.assertEqual(prog["guards"], [])
        self.assertIn("branch", prog["skipped"])
        rows, *_ = settle(text, lean=shutil.which("lake") is not None)
        if shutil.which("lake"):
            self.assertEqual(rows["storage_reconciliation"]["status"], "open")

    def test_condition_b_rebound_operands_stay_labels(self):
        # Rebinding before the guard: the guard reads a local, not the argument the claim uses.
        prog, _ = program(guarded("let amount_in = amount_in + 1; assert!(amount_in > 0);"), "storage_frame")
        self.assertEqual(prog["guards"], [])
        self.assertEqual(prog["guard_records"][0]["encoded"], False)
        # Defence in depth: an argument rebound anywhere, or a local bound after the guard, is unstable.
        prog = dict(inputs=["x"], bindings={"x": [4], "y": [7]})
        self.assertFalse(map_drafts._stable("x", prog, 2))
        self.assertFalse(map_drafts._stable("y", prog, 2))
        self.assertTrue(map_drafts._stable("y", prog, 9))

    def test_condition_c_typed_ranges(self):
        prog = dict(keys=[], ints=["x"], opaque=[], inputs=["x"], types={"x": "u32"}, bindings={},
                    skipped_effects=[dict(kind="guard", text="assert!(x>7)", at=0)])
        map_drafts.encode_guards(prog)
        self.assertIn((("var", "x"), ">=", ("lit", 0)), prog["guards"])
        self.assertIn((("var", "x"), "<=", ("lit", 2 ** 32 - 1)), prog["guards"])
        # A bound past the type's maximum leaves no witness value in range: vacuous, never checked.
        prog, row = program(guarded(f"assert!(amount_in > {2 ** 127 - 2});"))
        self.assertIsNone(map_drafts.counterexample(prog, row["predicate"]))
        self.assertFalse(prog["satisfiable"])

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_condition_d_vacuous_guards(self):
        rows, *_ = settle(guarded("assert!(amount_in > 5); assert!(amount_in < 3);"), lean=True)
        for operation in ("storage_reconciliation", "storage_frame"):
            row = rows[operation]
            self.assertEqual(row["status"], "open", operation)
            self.assertEqual(row["guard_status"], "vacuous_guards")
            self.assertTrue(any("vacuous_guards" in d for d in row["diagnostics"]))

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_lean_settles_with_encoded_guards(self):
        rows, *_ = settle(guarded("assert!(amount_in > 0);"), lean=True)
        row = rows["storage_reconciliation"]
        self.assertEqual(row["status"], "refuted_under_model", row.get("diagnostics"))
        self.assertEqual(row["reachability"], "guards_encoded")
        self.assertEqual([(g["text"], g["encoded"], g["ignored"]) for g in row["guards"]],
                         [("assert!(amount_in>0)", True, True)])
        rows, *_ = settle(guarded("assert_ne!(token_in, token_out);"), lean=True)
        self.assertEqual(rows["storage_reconciliation"]["status"], "checked_under_model",
                         rows["storage_reconciliation"].get("diagnostics"))
        self.assertIn(map_drafts.GUARDS_ENCODED, rows["storage_reconciliation"]["assumptions"])
        rows, *_ = settle(guarded("assert!(check(amount_in));").replace(
            "#[contract]", "pub fn check(x: i128) -> bool { x > 0 }\n#[contract]"), lean=True)
        row = rows["storage_reconciliation"]
        self.assertEqual(row["status"], "open")
        self.assertTrue(any("reachability unchecked" in d for d in row["diagnostics"]), row["diagnostics"])
        self.assertEqual([(g["text"], g["encoded"], g["ignored"]) for g in row["guards"]],
                         [("assert!(check(amount_in))", False, False)])


if __name__ == "__main__":
    unittest.main()
