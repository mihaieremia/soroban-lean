import TransportFixture.ProofsA
import SorobanLeanAeneas.Transport
import SorobanLean.ProofAudit

/-! Regression for `transport_theorems`: proofs about `crate_a` transport to the identical
extraction `crate_b`, keep their attributes, and are rejected for the differing `crate_c`. -/

open Aeneas Aeneas.Std Result

/-- info: transport_theorems: 27 declarations transported from TransportFixture.ProofsA -/
#guard_msgs in
transport_theorems TransportFixture.ProofsA with crate_a => crate_b, ProofsA => ProofsB

-- The transported statements are about `crate_b`.
example (x : Std.U32) (h : x.val + 2 ≤ Std.U32.max) :
    crate_b.bumpTwice x ⦃ y => y.val = x.val + 2 ⦄ :=
  ProofsB.bumpTwice_spec x h

example (p : crate_b.Pair) (h : p.lo.val + 1 ≤ Std.U32.max) :
    crate_b.bumpPair p ⦃ q => q.hi = p.hi ∧ q.lo.val = p.lo.val + 1 ⦄ :=
  ProofsB.bumpPair_spec p h

-- `@[step]` was re-applied: `step` finds `ProofsB.bump_spec` for `crate_b.bump`.
example (x : Std.U32) (h : x.val + 1 ≤ Std.U32.max) :
    (do let y ← crate_b.bump x; ok y) ⦃ y => ProofsB.Bumped x y ⦄ := by
  step as ⟨y, hy⟩
  exact hy

-- `@[simp]` was re-applied.
example (x y : Std.U32) (h : y.val = x.val + 1) : ProofsB.Bumped x y := by simp [h]

-- A differing extraction is rejected by the kernel.
/--
error: transport_theorems: ProofsC.bump_spec does not check against the target definitions
-/
#guard_msgs (error, substring := true) in
transport_theorems TransportFixture.ProofsA with crate_a => crate_c, ProofsA => ProofsC

-- The failed transport left nothing behind.
open Lean in
#eval show CoreM Unit from do
  if (← getEnv).contains `ProofsC.Bumped then throwError "partial transport leaked"

#assert_module_standard_axioms
