"""Portable controls for the syntax screen and Lean challenge protocol."""
from hashlib import sha256
from pathlib import Path
import tempfile
from unittest.mock import patch
import unittest

from srbl_core import formula, scalar
from srbl_core.judge import challenge, judge


ROOT = "Synthetic.Quota.limit"
CALL = ROOT + " env x y"
CLAIM = CALL + " ⦃ r => r.val ≤ y.val ⦄"


class JudgeTests(unittest.TestCase):
    def finding(self, sig, code, **kwargs):
        issues = judge(sig, ROOT, **kwargs)
        self.assertIn(code, [issue.split(":")[0] for issue in issues], issues)

    def test_generated_scalar_statements(self):
        for op in ["min", "max", "add", "sub", "mul", "fee-floor-10000", "fee-ceiling-10000",
                   formula.operation("expr", "ifle(x,y,sub(y,x),sub(x,y))", None),
                   formula.operation("expr", "iflt(x,7,add(x,1),mul(y,3))", None),
                   formula.operation("expr", "ifeq(x,0,0,sub(x,1))", None)]:
            with self.subTest(op=op):
                _, _, signature, _ = scalar.template("Demo", ROOT, "limit", op, "policy")
                self.assertEqual(judge(signature, ROOT), [])

    def test_direct_and_composed(self):
        self.assertEqual(judge(f"∀ x y, {CALL} = ok y", ROOT), [])
        sig = f"""import Demo
def Law.stable : Prop :=
  ∀ (env : Env) (x y : Std.U32), {CALL} ⦃ r =>
    r.val ≤ y.val ∧ {ROOT} env r y = ok r ⦄
"""
        self.assertEqual(judge(sig, ROOT), [])

    def test_root_must_be_in_selected_claim(self):
        for text in [f"-- {CALL}", f"/- /- nested -/ {CALL} -/", f'"{CALL}"', "Other." + CALL,
                     ROOT + "More env x y", ROOT + ".helper env x y"]:
            self.finding(f"def Policy.claim : Prop := x = y {text}", "missing_target")
        self.finding(f"theorem test : x = y := by unfold {ROOT}", "missing_target")
        multi = f"def First : Prop := {CLAIM}\ndef Second : Prop := x = y\nexample : {CLAIM} := by sorry"
        self.assertEqual(judge(multi, ROOT, name="First"), [])
        self.finding(multi, "missing_target", name="Second")
        self.finding(multi, "unsupported_signature")

    def test_premises(self):
        for domain in ("False →", "1 = 2 →", "¬True →", "x < x →", "x ≠ x →",
                       "x > y → x ≤ y →", "x = y ∧ y ≠ x →", "p → ¬ p →",
                       "x < 7 → 7 ≤ x →", "5 = x → x = 6 →", "∀ x : Nat, x < 0 →",
                       "∀ (x : Std.U32), x.val > 4294967295 →", "∀ (h : False),",
                       "∀ x : Std.U32, x.val ≥ 2^32 →", "∀ x : Std.U32, x.val > Std.U32.max →",
                       "∀ x : Std.I128, x.val < Std.I128.min →", "∀ x : Std.U64, x.val ≥ 2^64 →",
                       "∀ (h : x > 1) (h' : x ≤ 1),", "∀ (_ : Fin 0),"):
            with self.subTest(domain=domain):
                self.finding(f"{domain} {CLAIM}", "contradictory_premises")
        for domain in ("x ≤ 7 → 7 ≤ x →", "0 ≤ x → x < 1 →", "(p → False) →",
                       "∀ x : Std.I32, x.val < 0 →", "∀ x : Std.U64, x.val > Std.U32.max →",
                       "(x < 7 ∨ x > 8) →", "x < 0 →", "x = x →"):
            self.assertEqual(judge(f"{domain} {CLAIM}", ROOT), [], domain)

    def test_tautologies_and_assumed_claims(self):
        for text in (f"{CALL} = {CALL}", f"({CLAIM}) → ({CLAIM})",
                     f"∀ (h : {CLAIM}), {CLAIM}", f"({CLAIM}) ∨ True",
                     f"({CLAIM}) ↔ ({CLAIM})", f"{CALL} ⦃ r => r.val ≤ r.val ⦄",
                     f"{CALL} ⦃ r => r = x → r = x ⦄"):
            with self.subTest(text=text):
                self.finding(text, "trivial_conclusion")

    def test_result_must_matter(self):
        for post in ("_ => True", "r => x ≤ y", "r => rr.val ≤ y", "r => x.r = y",
                     "r => x ≤ y /- r = x -/", "a b => a = x", "r => r = r ∧ x = y"):
            self.finding(f"{CALL} ⦃ {post} ⦄", "ignored_result")
        self.assertEqual(judge(f"{CALL} ⦃ a b => a.val + b.val = x.val ⦄", ROOT), [])
        self.assertEqual(judge(f"{CALL} ⦃ (r : Std.U32) => r = x ⦄", ROOT), [])

    def test_invalid_claims(self):
        for text in ("", "(", ")", "⦃ x ⦄", "/- bad", '"bad', "def wrong : Nat := 42"):
            self.finding(text, "unsupported_signature")


class ProbeTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)

    def probe(self, *tags, expected=None):
        def fake_run(args, cwd, log, timeout):
            self.assertEqual(args[:3], ["lake", "env", "lean"])
            source = args[-1].read_text()
            self.assertTrue(source.startswith(f"def Policy.claim : Prop := {CLAIM}"))
            self.assertIn(f"getConstInfo `{ROOT}", source)
            self.assertIn("== `Demo.Funs", source)
            self.assertIn("decl.value.replace", source)
            self.assertIn("addDecl", source)
            self.assertIn("collectAxioms", source)
            log.write_text('SRBL_THEOREM_TYPE {"name":"Policy.claim","type":"repr"}\n'
                           + "".join(f"SRBL_CHALLENGE {tag}\n" for tag in tags))

        with patch("srbl_core.judge.run", side_effect=fake_run):
            issues = challenge(f"def Policy.claim : Prop := {CLAIM}", "Policy.claim", self.out, self.out, ROOT,
                               module="Demo.Funs", expected=expected)
        return [s.split(":")[0] for s in issues]

    def test_findings(self):
        self.assertEqual(self.probe("done"), [])
        self.assertEqual(self.probe("done", expected=sha256(b"repr").hexdigest()), [])
        self.assertEqual(self.probe("done", expected="bad"), ["probe_failed"])
        self.assertEqual(self.probe("independent", "done"), ["independent_claim"])
        self.assertEqual(self.probe("postcondition", "done"), ["trivial_postcondition"])
        self.assertEqual(self.probe("independent", "postcondition", "done"),
                         ["independent_claim", "trivial_postcondition"])

    def test_empty_domains_and_components(self):
        self.assertEqual(self.probe("domain", "done"), ["empty_domain"])
        self.assertEqual(self.probe("domain", "independent", "postcondition", "done"), ["empty_domain"])
        self.assertEqual(self.probe("first", "done"), ["ignored_result"])
        self.assertEqual(self.probe("second", "done"), ["ignored_result"])
        self.assertEqual(self.probe("first", "second", "done"), ["ignored_result", "ignored_result"])
        self.assertEqual(self.probe("postcondition", "first", "second", "done"), ["trivial_postcondition"])

    def test_missing_or_unexpected_output(self):
        for tags in ([], ["independent"], ["done", "done"], ["unknown", "done"],
                     ["second", "first", "done"], ["first", "first", "done"], ["domain"]):
            self.assertEqual(self.probe(*tags), ["probe_failed"])
        with patch("srbl_core.judge.run", side_effect=OSError):
            self.assertTrue(challenge("", "Claim", self.out, self.out, ROOT))
        with patch("srbl_core.judge.run") as run:
            self.assertTrue(challenge("", "Claim\n#check True", self.out, self.out, ROOT))
            self.assertTrue(challenge("", "Claim", self.out, self.out, "f x"))
            run.assert_not_called()


# Invoke directly with python3 cli/test_judge.py in a primed checkout.
# Imported test discovery stays portable on platforms without Lean.
if __name__ == "__main__":
    from srbl_core.execution import run
    from srbl_core.lean import PROOF_FILE, compare_statements, signature_hashes, theorem_commands

    class LeanChallengeTests(unittest.TestCase):
        def test_scalar_literal_matches_proved_statement(self):
            lean = Path(__file__).resolve().parents[1] / "examples/fee-split/lean"
            names = ["Law.selected"]
            imports = """import FeeSplitAeneas
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result
"""
            claim = """∀ (env : soroban_sdk_aeneas_shim.Env) (x : Std.U32),
  fee_split_aeneas.FeeSplitContract.split env x 0#u32 ⦃ net charged =>
    net.val + charged.val = x.val ∧ charged.val ≤ x.val ∧ charged.val ≤ (0#u32).val ⦄"""
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp)
                signature = out / "Signature.lean"
                signature.write_text(imports + "def Law.selected : Prop := " + claim)
                digest = signature_hashes(signature, names, lean, out)
                proof = out / PROOF_FILE
                checked = (lean / "FeeSplitProof.lean").read_text()
                proof.write_text(checked + "\ntheorem Law.selected : " + claim + """ := by
  intro env x
  exact FeeSplitProof.split_conserves env x 0#u32
""" + theorem_commands(names, True))
                log = out / "proof.log"
                run(["lake", "env", "lean", "--root", out, proof], lean, log, timeout=90)
                self.assertEqual(compare_statements(log, names, digest), digest)
                signature.write_text(signature.read_text().replace("0#u32", "1#u32"))
                self.assertNotEqual(signature_hashes(signature, names, lean, out), digest)

        def test_local_definition_still_rejected(self):
            lean = Path(__file__).resolve().parents[1] / "examples/fee-split/lean"
            root = "fee_split_aeneas.FeeSplitContract.split"
            source = f"""import FeeSplitAeneas
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result
def localZero : Std.U32 := 0#u32
def Law.selected : Prop := ∀ (env : soroban_sdk_aeneas_shim.Env) (x : Std.U32),
  {root} env x localZero = ok (x, 0#u32)
"""
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp)
                issues = challenge(source, "Law.selected", lean, out, root, module="FeeSplitAeneas.Funs")
                self.assertTrue(issues[0].startswith("probe_failed"))
                self.assertIn("depends on a local declaration", (out / "challenge.log").read_text())

        def test_abstract_fee_method(self):
            lean = Path(__file__).resolve().parents[1] / "examples/fee-split/lean"
            root = "fee_split_aeneas.FeeSplitContract.split"
            prefix = f"""import FeeSplitAeneas
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result
def Law.selected : Prop :=
  ∀ (env : soroban_sdk_aeneas_shim.Env) (x y : Std.U32), """
            for claim, expected in (
                (f"{root} env x y ⦃ a b => a.val + b.val = x.val ⦄", []),
                (f"{root} env x y ⦃ a b => 0 ≤ a.val + b.val ⦄", ["trivial_postcondition"]),
                (f"y.val = 0 → {root} env x y = ok (x, y)", []),
                (f"y.val = 0 → {root} env x y = ok (x, 0#u32)", []),
                (f"x.val + 2 ≤ y.val → y.val ≤ x.val → {root} env x y = ok (x, y)", ["empty_domain"]),
                (f"{root} env x y ⦃ a b => 0 ≤ a.val ∧ b.val ≤ x.val ⦄", ["ignored_result"]),
                (f"{root} env x y ⦃ a b => a.val ≤ x.val ∧ b.val + a.val = a.val + b.val ⦄", ["ignored_result"]),
            ):
                with self.subTest(claim=claim), tempfile.TemporaryDirectory() as tmp:
                    out = Path(tmp)
                    path = out / "Signature.lean"
                    path.write_text(prefix + claim)
                    digest = signature_hashes(path, ["Law.selected"], lean, out)["Law.selected"]
                    issues = challenge(path.read_text(), "Law.selected", lean, out, root,
                                       module="FeeSplitAeneas.Funs", expected=digest)
                    self.assertEqual([s.split(":")[0] for s in issues], expected,
                                     (out / "challenge.log").read_text()[-1500:])

    unittest.main()
