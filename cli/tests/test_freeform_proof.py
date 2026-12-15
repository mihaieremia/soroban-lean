"""Free-form provider proofs: every soundness gate and failure path.

Portable tests stub Lean. With SRBL_LEAN_LIBRARY set to a primed checkout,
LeanGates also runs real Lean to show the axiom audit catches a body whose
textual screen is bypassed.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import freeform_proof as ff
from srbl_core import open_proofs, reviewed_replay
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError
from srbl_core.lean import PROOF_FILE, theorem_commands
from srbl_core.proof_repair import repair
from srbl_core.routing import Router

from test_proof_repair import METHOD, NAME, PROP, SIGNATURE, Recorded, setup

STATEMENT = "∀ x : Nat, f x > x"
SMUGGLES = {
    "sorry": "intro x\nsorry",
    "admit": "exact (by admit)",
    "axiom": "axiom cheat : False\nexact cheat.elim",
    "sorryAx in have": "have h : False := sorryAx False\nexact h.elim",
    "opaque": "opaque magic : False\nexact magic.elim",
    "constant": "constant magic : False",
    "implemented_by": "exact (f 0 : Nat) -- @[implemented_by g]",
    "attribute implemented_by": "attribute [implemented_by g] f",
    "unsafeCast": "exact (unsafeCast 0 : False)",
    "unsafe word": "unsafe def x := 0",
    "set_option": "set_option debug.skipKernelTC true in\nomega",
    "eval": "#eval IO.println 0\nomega",
    "IO": "exact (IO.Process.exit 0)",
    "print": "  #print axioms f",
    "theorem": "omega\ntheorem extra : False := sorryAx _",
    "lemma": "omega\nlemma extra : True := trivial",
    "def": "omega\ndef g := 1",
    "instance": "omega\ninstance : Inhabited Nat := ⟨0⟩",
    "native_decide": "native_decide",
    "ofReduceBool": "exact Lean.ofReduceBool _ _ rfl",
    "meta": "run_tac Lean.Elab.Tactic.evalTactic default",
    "macro": "macro x:term : term => x",
    "block comment": "omega /- trailing",
    "string": 'exact "x"',
    "decl attribute": "@[simp] theorem t : True := trivial",
    "marker": "omega -- SRBL_REVIEWED_MODULE_AUDITED",
    "namespace end": "omega\nend",
    "open": "open Classical in omega",
    "control": "omega\x07",
    "empty": "   \n",
    "oversized": "omega\n" * (ff.MAX_LINES + 1),
}


class Screen(unittest.TestCase):
    def test_every_smuggle_is_rejected(self):
        for label, text in SMUGGLES.items():
            with self.subTest(label), self.assertRaises(CheckError):
                ff.render({"proof": text})

    def test_shapes_and_echoed_statement(self):
        for response in ({}, {"steps": ["rfl"]}, {"proof": 3}, {"proof": "rfl", "extra": 1}, None):
            with self.subTest(response=response), self.assertRaises(CheckError):
                ff.render(response)
        with self.assertRaisesRegex(CheckError, "frozen statement"):
            ff.check_statement({"proof": "omega", "statement": "∀ x : Nat, True"}, STATEMENT)
        ff.check_statement({"proof": "omega", "statement": STATEMENT}, STATEMENT)
        ff.check_statement({"proof": "omega"}, STATEMENT)

    def test_accepted_body_is_indented_tactics(self):
        body = ff.render({"proof": "by\n  intro x\n  have h : x < x + 1 := by omega\n  "
                                   "simp only [bind_ok, WP.uncurry']\n  exact (5#u32)"})
        self.assertEqual(body, "  intro x\n  have h : x < x + 1 := by omega\n"
                               "  simp only [bind_ok, WP.uncurry']\n  exact (5#u32)\n")
        self.assertTrue(all(line.startswith("  ") for line in body.splitlines()))

    def test_diagnostics_strip_paths_and_markers(self):
        log = ('/home/u/x/SrblProof.lean:3:2: error: unsolved goals\nx : Nat\n⊢ f x > x\n'
               '{"name":"T","type":"..."}\nSRBL_THEOREM_TYPE {}\n')
        text = ff.diagnostics(log)
        self.assertIn("unsolved goals", text)
        self.assertNotIn("/home/", text)
        self.assertNotIn("SRBL_", text)

    def test_excerpt_follows_callees_within_limit(self):
        source = "def a.b (x : Nat) := c x\n\ndef c (x : Nat) := x\n\ndef unrelated := 0\n"
        self.assertEqual(ff.excerpt(source, "∀ x, a.b x = x"),
                         "def a.b (x : Nat) := c x\n\n\ndef c (x : Nat) := x\n\n")
        self.assertEqual(ff.excerpt(source, "∀ x, a.b x = x", limit=5), "")


class Search(unittest.TestCase):
    def test_lean_failure_is_a_result(self):
        router = Recorded({"proof": "intro x\nrfl"}, {"proof": "intro x\nrfl"}, {"proof": "omega"})
        calls = []

        def check(body):
            calls.append(body)
            raise CheckError("error: unsolved goals")

        record = ff.search(router, "Foo.growth", STATEMENT, "", check, attempts=3)
        self.assertEqual(record["status"], "open")
        self.assertEqual(len(calls), 2)  # the duplicate never reaches Lean
        self.assertIn("duplicate", record["attempts"][1]["diagnostic"])
        self.assertEqual(router.packets[1]["diagnostics"], "error: unsolved goals")
        self.assertEqual(router.packets[1]["previous"], "  intro x\n  rfl\n")
        self.assertNotIn("body", record)

    def test_smuggle_never_reaches_lean_and_feeds_back(self):
        router = Recorded({"proof": SMUGGLES["axiom"]}, {"proof": "intro x\nunfold f\nomega"})
        checked = []
        record = ff.search(router, "Foo.growth", STATEMENT, "", lambda b: checked.append(b) or {"ok": 1})
        self.assertEqual(checked, ["  intro x\n  unfold f\n  omega\n"])
        self.assertIn("rejected before Lean", router.packets[1]["diagnostics"])
        self.assertEqual(record["status"], "candidate_checked")
        self.assertEqual(record["evidence"], {"ok": 1})

    def test_changed_statement_is_rejected(self):
        router = Recorded({"proof": "omega", "statement": "∀ x : Nat, True"})
        record = ff.search(router, "Foo.growth", STATEMENT, "", lambda b: {}, attempts=1)
        self.assertEqual(record["status"], "open")
        self.assertIn("frozen statement", record["reason"])

    def test_budget_exhaustion_leaves_claim_open(self):
        with tempfile.TemporaryDirectory() as work:
            router = Router(work, provider="recorded", responses=[{"proof": "rfl"}] * 4, max_requests=1)
            record = ff.search(router, "Foo.growth", STATEMENT, "", self.fail_check, attempts=3)
        self.assertEqual(record["status"], "open")
        self.assertEqual([r["status"] for r in record["attempts"]], ["rejected", "provider_unavailable"])
        self.assertIn("budget", record["reason"])

    @staticmethod
    def fail_check(body):
        raise CheckError("error: type mismatch")

    def test_journal_replays_offline(self):
        responses = [{"proof": "rfl"}, {"proof": "intro x\nunfold f\nomega"}]
        with tempfile.TemporaryDirectory() as work:
            accept = lambda b: (_ for _ in ()).throw(CheckError("no")) if "rfl" in b else {"ok": True}
            live = ff.search(Router(work, provider="recorded", responses=responses), "T", STATEMENT, "", accept)
            again = ff.search(Router(work), "T", STATEMENT, "", accept)
        self.assertEqual(live, again)
        self.assertEqual(live["status"], "candidate_checked")


class ProofRepairPhase(unittest.TestCase):
    """The free-form phase in proof_repair: off by default, Lean-gated when on."""

    def test_off_by_default(self):
        with tempfile.TemporaryDirectory() as work:
            lean, folder, path = setup(work)
            router = Recorded(*[{"steps": ["rfl"]}] * 2)
            with self.assertRaisesRegex(CheckError, "exhausted"):
                repair(lean, folder, PROP, path, {NAME: "0" * 64}, METHOD, router, self.reject, attempts=2)
            self.assertTrue(all("tactics" in p for p in router.packets))

    def reject(self, text):
        raise CheckError("unsolved")

    def test_freeform_body_uses_the_frozen_prefix_and_type_check(self):
        with tempfile.TemporaryDirectory() as work:
            lean, folder, path = setup(work)
            body = "intro x y\nunfold Sample.square\nring"
            router = Recorded({"steps": ["rfl"]}, {"steps": ["simp"]}, {"proof": SMUGGLES["axiom"]}, {"proof": body})
            seen = []

            def check(text):
                seen.append(text)
                if "ring" not in text:
                    raise CheckError("unsolved")
                (lean / PROOF_FILE).write_text(text + "\n" + theorem_commands([NAME], True)
                                               + "\n#assert_module_standard_axioms\n")
                (folder / "proof.log").write_text("SRBL_THEOREM_TYPE " + json.dumps(dict(name=NAME, type="T")))

            expected = {NAME: sha256(b"T").hexdigest()}
            record = repair(lean, folder, PROP, path, expected, METHOD, router, check,
                            attempts=2, freeform=True)
            self.assertEqual(record["status"], "candidate_checked")
            self.assertEqual(record["winning_origin"], "freeform")
            self.assertEqual(len(seen), 3)  # the axiom smuggle never reached Lean
            claim = SIGNATURE.split(":=", 1)[1].rstrip()
            self.assertTrue(seen[-1].startswith(f"import EndpointScan\nimport SorobanLean.ProofAudit\n\ntheorem {NAME} :"
                                                + claim + " := by\n  intro x y\n"))
            self.assertEqual(router.packets[3]["statement"], claim.strip())
            self.assertEqual(router.packets[3]["format"], ff.FORMAT)
            self.assertIn("forbidden token", router.packets[3]["diagnostics"])
            attempts = json.loads((folder / "proof-repair/attempts.json").read_text())["attempts"]
            self.assertIn("forbidden token", attempts[2]["diagnostic"])

    def test_freeform_changed_type_is_never_accepted(self):
        with tempfile.TemporaryDirectory() as work:
            lean, folder, path = setup(work)

            def check(text):
                (lean / PROOF_FILE).write_text(text + "\n" + theorem_commands([NAME], True)
                                               + "\n#assert_module_standard_axioms\n")
                (folder / "proof.log").write_text("SRBL_THEOREM_TYPE " + json.dumps(dict(name=NAME, type="True")))

            with self.assertRaisesRegex(CheckError, "type changed"):
                repair(lean, folder, PROP, path, {NAME: "0" * 64}, METHOD,
                       Recorded({"steps": ["rfl"]}, {"proof": "trivial"}), check, attempts=1, freeform=True)


class OpenClaims(unittest.TestCase):
    """prove-open subject pins and credit rules, with Lean stubbed."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.folder = self.root / "claim-001"
        (self.folder / "lean").mkdir(parents=True)
        self.prelude = "def f (x : Nat) := x + 1"
        self.frozen = dict(format="srbl-frozen-functional-claim-v1", target="pkg::f", scope="source",
                           statement=STATEMENT, statement_sha256=sha256(STATEMENT.encode()).hexdigest(),
                           bindings=dict(prelude_sha256=sha256(self.prelude.encode()).hexdigest()), sha256="f" * 64)
        self.write(self.frozen, dict(prelude=self.prelude, statements={"Foo.growth": STATEMENT},
                                     proofs={"Foo.growth": "by\n  omega"}))

    def write(self, frozen, inputs):
        (self.folder / "frozen.json").write_text(json.dumps(frozen))
        (self.folder / "lean/inputs.json").write_text(json.dumps(inputs))

    def test_subject_pins(self):
        self.assertEqual(open_proofs._subject(self.folder)[1:], ("Foo.growth", STATEMENT, self.prelude))
        for change in (dict(statement="∀ x : Nat, True"), dict(prelude="def f (x : Nat) := x")):
            inputs = dict(prelude=change.get("prelude", self.prelude),
                          statements={"Foo.growth": change.get("statement", STATEMENT)}, proofs={})
            self.write(self.frozen, inputs)
            with self.subTest(change=change), self.assertRaises(CheckError):
                open_proofs._subject(self.folder)

    def receipt(self, expected):
        return dict(statement_sha256=expected, statement_text_sha256={"Foo.growth": self.frozen["statement_sha256"]},
                    sha256="r" * 64, proof_sha256="p" * 64)

    def run_attempt(self, responses, *, freeze=None, check=None, replay_ok=True):
        expected = {"Foo.growth": "t" * 64}
        calls = []

        def fake_check(library, out, *, prelude, statements, proofs):
            calls.append(out.name)
            if out.name == "final" and not replay_ok:
                raise CheckError("replay failed")
            return (check or (lambda p: self.receipt(expected)))(proofs["Foo.growth"])

        with patch.object(reviewed_replay, "freeze", freeze or (lambda *a, **k: expected)), \
                patch.object(reviewed_replay, "check", fake_check), \
                patch.object(reviewed_replay, "validate", lambda r: None):
            row = open_proofs._attempt(self.root, self.folder, self.frozen, "Foo.growth", STATEMENT,
                                       self.prelude, Recorded(*responses), 2)
        return row, calls

    def test_credit_needs_check_and_clean_replay(self):
        row, calls = self.run_attempt([{"proof": "intro x\nunfold f\nomega"}])
        self.assertEqual(row["status"], "proved_by_provider")
        self.assertEqual(calls, ["attempt-1", "final"])
        row, _ = self.run_attempt([{"proof": "omega"}], replay_ok=False)
        self.assertEqual(row["status"], "open")
        self.assertIn("clean replay failed", row["reason"])

    def test_changed_elaborated_type_is_open(self):
        row, _ = self.run_attempt([{"proof": "omega"}, {"proof": "simp"}],
                                  check=lambda p: self.receipt({"Foo.growth": "x" * 64}))
        self.assertEqual(row["status"], "open")
        self.assertIn("differs from the frozen statement", row["reason"])

    def test_statement_blocked_spends_no_request(self):
        def broken(*a, **k):
            raise CheckError("lean exited 1")
        router = Recorded()
        with patch.object(reviewed_replay, "freeze", broken):
            row = open_proofs._attempt(self.root, self.folder, self.frozen, "Foo.growth", STATEMENT,
                                       self.prelude, router, 2)
        self.assertEqual(row["status"], "statement_blocked")
        self.assertEqual(router.packets, [])

    def test_lean_failure_leaves_claim_open(self):
        def failing(proof):
            raise CheckError("lean exited 1")
        row, calls = self.run_attempt([{"proof": "omega"}, {"proof": "simp"}], check=failing)
        self.assertEqual(row["status"], "open")
        self.assertEqual(calls, ["attempt-1", "attempt-2"])


@unittest.skipUnless(os.environ.get("SRBL_LEAN_LIBRARY"), "set SRBL_LEAN_LIBRARY to a primed checkout")
class LeanGates(unittest.TestCase):
    """Real Lean: the audit, not only the screen, rejects non-standard axioms."""

    def check(self, body, work):
        return reviewed_replay.check(Path(os.environ["SRBL_LEAN_LIBRARY"]), Path(work) / "out",
                                     prelude="def f (x : Nat) := x + 1",
                                     statements={"Foo.growth": STATEMENT}, proofs={"Foo.growth": "by\n" + body})

    def test_valid_body_passes_freeze_proof_and_replay(self):
        with tempfile.TemporaryDirectory() as work:
            receipt = self.check(ff.render({"proof": "intro x\nunfold f\nomega"}), work)
        self.assertEqual(receipt["replay"], "passed")

    def test_screen_bypass_still_fails_the_axiom_audit(self):
        # native_decide elaborates through an auxiliary axiom. With both textual
        # screens bypassed, Lean's local and module audits must still refuse it.
        with patch.object(ff, "_WORDS", ff.re.compile(r"(?!)")):
            body = ff.render({"proof": "intro x\nhave _h : 2 + 2 = 4 := by native_decide\nunfold f\nomega"})
        with tempfile.TemporaryDirectory() as work:
            with self.assertRaises(CheckError), \
                    patch.object(reviewed_replay, "_FORBIDDEN", ff.re.compile(r"(?!)")):
                self.check(body, work)
            log = (Path(work) / "out/proof/lean.log").read_text()
        self.assertIn("depends on unsupported axioms [Foo.growth._native.native_decide", log)
        self.assertIn("declarations depend on non-standard axioms", log)
        self.assertNotIn("unknown", log.lower())

    def test_false_statement_never_closes(self):
        with tempfile.TemporaryDirectory() as work, self.assertRaises(CheckError):
            reviewed_replay.check(Path(os.environ["SRBL_LEAN_LIBRARY"]), Path(work) / "out",
                                  prelude="def f (x : Nat) := x", statements={"Foo.growth": STATEMENT},
                                  proofs={"Foo.growth": "by\n" + ff.render({"proof": "intro x\nunfold f\nomega"})})


if __name__ == "__main__":
    unittest.main()
