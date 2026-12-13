"""Portable controls plus direct Lean replay of generated history induction."""
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, run
from srbl_core.invariant_induction import endpoint_id, induction
from srbl_core.lean import statement_hashes, theorem_commands

ROOT = Path(__file__).resolve().parents[1]
ENDPOINTS = ["vault::deposit", "vault::retry"]


class Generation(unittest.TestCase):
    def test_inventory(self):
        for endpoints in ([], "", ["", "b"], [False], ["a", "a"], ["\ud800"]):
            with self.subTest(endpoints=endpoints), self.assertRaises(CheckError):
                induction(endpoints, state_only=True)
        with self.assertRaises(CheckError):
            induction(["x"], state_only="false")

    def test_boundaries(self):
        endpoints = ["a::move", "b::move", "end SrblInvariant\naxiom boom : False"]
        source, names = induction(endpoints, state_only=True)
        self.assertEqual(induction(endpoints[::-1], state_only=True), (source, names))
        self.assertEqual(len(names), len(set(names)))
        self.assertNotIn("axiom", source)
        for endpoint in endpoints:
            identity = endpoint_id(endpoint)
            self.assertIn(f"call_{identity} : EndpointLaws m .call_{identity}", source)
            for theorem in ("success", "failure", "frame"):
                self.assertIn(f"SrblInvariant.{theorem}_{identity}", names)
        self.assertIn("validProjection s", source)
        self.assertIn("invariant s", source)
        self.assertNotIn("relation s t", source)
        self.assertNotIn("onFailure", source)
        relational, _ = induction(endpoints, state_only=False)
        self.assertIn("onFailure", relational)
        self.assertIn("relation s s ctx", relational)
        self.assertIn("relation s t ctx", relational)
        self.assertNotIn("invariant s", relational)


PRELUDE = """import SorobanLean.ProofAudit
namespace SrblInvariant
structure State where
  supply : Nat
  balance : Nat

def validProjection (s : State) : Prop := s.balance ≤ s.supply

structure Context where
  success : Bool
"""

# The state is a projection. Counters live outside that projection, so even
# failures advance the meter. An initial witness forces a nonempty model.
MODEL = """
structure Ledger where
  state : State
  owner : Nat
  cost : Nat

def zero : Ledger := ⟨⟨0, 0⟩, 42, 0⟩

def increment (s : State) : State := ⟨s.supply + 1, s.balance + 1⟩

def advance (a : Ledger) (ctx : Context) : Ledger :=
  ⟨if ctx.success then increment a.state else a.state, a.owner, a.cost + 1⟩

def model : Semantics Ledger where
  initial a := a = zero
  decode a := some a.state
  valid s := s.supply ≤ s.balance
  run _ a ctx b := b = advance a ctx
  update _ s _ t := t = increment s
  frame _ a _ b := a.owner = b.owner
  cpu a := a.cost
  memory a := a.cost * 2
  charge _ _ _ _ := (1, 2)

theorem laws (e : Endpoint) : EndpointLaws model e where
  simulation := by
    intro a ctx b s run success read _
    change b = advance a ctx at run
    change some a.state = some s at read
    have := Option.some.inj read
    subst s b
    exact ⟨increment a.state, by simp [model, advance, success], rfl⟩
  onSuccess := by
    intro s ctx t success hs upd
    change t = increment s at upd
    subst t
    simp [Policy, model, validProjection, Claim, increment, $property] at hs ⊢
    exact hs
  rollback := by
    intro a ctx b run failed
    change b = advance a ctx at run
    subst b
    simp [model, advance, failed]
  $failure
  effects := by
    intro a ctx b run _
    change b = advance a ctx at run
    subst b
    exact ⟨rfl, rfl, by simp [model, advance, Nat.add_mul]⟩

theorem proof : Obligations model where
  inhabited := ⟨zero, rfl⟩
  represented a _ := ⟨a.state, rfl⟩
  established := by
    intro a s init read
    change a = zero at init
    subst a
    change some zero.state = some s at read
    have := Option.some.inj read
    subst s
    simp [Policy, model, zero, validProjection$init]
  call_$first := laws _
  call_$second := laws _

def paid : Event Ledger := ⟨.call_$first, zero, ⟨true⟩, advance zero ⟨true⟩⟩
def rejected : Event Ledger := ⟨.call_$second, paid.post, ⟨false⟩, advance paid.post ⟨false⟩⟩

theorem executed : Runs model zero [paid, rejected] rejected.post :=
  .cons (r := paid) rfl (.cons (r := rejected) rfl (.nil _))

theorem mixed : History model zero [paid, rejected] rejected.post :=
  reachable proof rfl executed

theorem witnessed : Witnessed model := by
  intro e
  cases e with
  | call_$first => exact ⟨zero, _, _, paid, rfl, executed, by simp, rfl⟩
  | call_$second => exact ⟨zero, _, _, rejected, rfl, executed, by simp, rfl⟩

theorem charges : rejected.post.cost = 2 ∧ rejected.post.state = paid.post.state :=
  ⟨rfl, rfl⟩
"""


def specimen(state_only):
    source, names = induction(ENDPOINTS, state_only=state_only)
    if state_only:
        predicate = "def invariant (s : State) : Prop := s.supply = s.balance\n"
        substitutions = ("invariant", "", ", invariant")
    else:
        predicate = """def relation (s t : State) (ctx : Context) : Prop :=
  if ctx.success then t = ⟨s.supply + 1, s.balance + 1⟩ else t = s
"""
        substitutions = ("relation, success",
                         "onFailure := by intro a ctx b s _ failed _ _; simp [relation, failed]", "")
    model = MODEL
    for key, value in zip(("property", "failure", "init", "first", "second"),
                          (*substitutions, *map(endpoint_id, ENDPOINTS))):
        model = model.replace("$" + key, value)
    names.extend("SrblInvariant." + name for name in ("laws", "proof", "executed", "mixed", "witnessed", "charges"))
    return (PRELUDE + predicate + source + model + "\nend SrblInvariant\n" +
            theorem_commands(names, True) + "\n#assert_module_standard_axioms\n", names)


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def check(self, source, names=None):
            with tempfile.TemporaryDirectory() as work:
                path = Path(work) / "History.lean"
                log = Path(work) / "replay.log"
                path.write_text(source)
                try:
                    run(["lake", "env", "lean", path], ROOT, log,
                        env=dict(os.environ, LEAN_NUM_THREADS="1"), timeout=180)
                except CheckError:
                    errors = [line for line in log.read_text().splitlines() if "error" in line]
                    if names is not None or not errors:
                        self.fail("\n".join(errors[:10]) or log.read_text()[-500:])
                    return
                self.assertIsNotNone(names, "Lean accepted an invalid control")
                self.assertEqual(set(statement_hashes(log, names)), set(names))

        def test_mixed(self):
            for mode in (True, False):
                with self.subTest(state_only=mode):
                    self.check(*specimen(mode))

        def test_controls(self):
            source, _ = specimen(True)
            for before, after in (
                (f"  call_{endpoint_id(ENDPOINTS[1])} := laws _", ""),
                ("then increment a.state else a.state", "then increment a.state else increment a.state"),
                ("charge _ _ _ _ := (1, 2)", "charge _ _ _ _ := (1, 0)"),
                ("s.balance + 1", "s.balance + 2"),
                ("rejected, rfl, executed", "paid, rfl, executed"),
            ):
                with self.subTest(before=before):
                    self.assertIn(before, source)
                    self.check(source.replace(before, after))

    unittest.main()
