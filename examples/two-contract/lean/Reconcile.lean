import SorobanLean.Host.Transaction
import SorobanLean.ProofAudit

namespace Reconcile

open SorobanLean.Host.Transaction

/-- Only the two instance counters are observable in this model. -/
structure Totals where
  meter : Nat
  mirror : Nat

structure Request where
  delta : Nat
  cap : Nat

inductive Failure where
  | overflow
  | aboveCap

/-- The nested call writes Meter's total before Mirror checks its cap. -/
def add (s : Totals) (delta : Nat) : Except Failure Totals :=
  if s.meter + delta < 2 ^ 32 then
    .ok { s with meter := s.meter + delta }
  else .error .overflow

def sync (s : Totals) (r : Request) : Except Failure (Nat × Totals) :=
  match add s r.delta with
  | .error e => .error e
  | .ok pending =>
    if pending.meter > r.cap then .error .aboveCap
    else .ok (pending.meter, { pending with mirror := pending.meter })

theorem commits (s : Totals) (r : Request)
    (fits : s.meter + r.delta < 2 ^ 32) (allowed : s.meter + r.delta ≤ r.cap) :
    let n := s.meter + r.delta
    step sync s r = (.ok n, ⟨n, n⟩) := by
  simp [step, sync, add, fits, Nat.not_lt.mpr allowed]

theorem cap_rolls_back_nested_write (s : Totals) (r : Request)
    (fits : s.meter + r.delta < 2 ^ 32) (excess : r.cap < s.meter + r.delta) :
    add s r.delta = .ok ⟨s.meter + r.delta, s.mirror⟩ ∧
    step sync s r = (.error .aboveCap, s) := by
  simp [step, sync, add, fits, excess]

theorem overflow_rolls_back (s : Totals) (r : Request) (overflow : 2 ^ 32 ≤ s.meter + r.delta) :
    step sync s r = (.error .overflow, s) := by
  simp [step, sync, add, Nat.not_lt.mpr overflow]

theorem reconciled_after_calls (s : Totals) (initial : s.meter = s.mirror) (calls : List Request) :
    let final := (run sync s calls).2
    final.meter = final.mirror := by
  apply run_preserves sync (fun totals => totals.meter = totals.mirror) _ s initial calls
  intro state request value next _ success
  unfold sync at success
  split at success
  · contradiction
  · split at success
    · contradiction
    · cases success
      rfl

/-- The concrete success, late rejection, success and overflow in the Wasm test. -/
theorem witness :
    run sync ⟨0, 0⟩ [⟨7, 12⟩, ⟨6, 12⟩, ⟨5, 12⟩, ⟨4294967295, 4294967295⟩] =
      ([.ok 7, .error .aboveCap, .ok 12, .error .overflow], ⟨12, 12⟩) := by
  rfl

end Reconcile

#assert_module_standard_axioms
