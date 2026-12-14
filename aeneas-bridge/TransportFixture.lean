import TransportFixture.ProofsA
import SorobanLeanAeneas.Transport
import SorobanLean.ProofAudit

/-! Regression for `transport_theorems`: a proof module (including its structure) about `crate_a`
transports to the identical extraction `crate_b`, keeps attributes, and is rejected atomically for
the differing payload structure in `crate_c`. -/

open Aeneas Aeneas.Std Result

/-- info: transport_theorems: 47 declarations transported from TransportFixture.ProofsA -/
#guard_msgs in
transport_theorems TransportFixture.ProofsA with crate_a => crate_b, ProofsA => ProofsB

-- The structure declaration was transported as a complete usable record API.
def wrappedB : ProofsB.WrappedPayload :=
  ProofsB.WrappedPayload.mk { amount := 7#u32 } true

example : wrappedB.payload.amount = 7#u32 := rfl
example : wrappedB.amount = 7#u32 := by simp [wrappedB]
example (w : ProofsB.WrappedPayload) : True :=
  ProofsB.WrappedPayload.casesOn (motive := fun _ => True) w (fun _ _ => True.intro)

#check ProofsB.WrappedPayload.mk
#check ProofsB.WrappedPayload.payload
#check ProofsB.WrappedPayload.rec
#check ProofsB.WrappedPayload.recOn
#check ProofsB.WrappedPayload.casesOn
#check ProofsB.WrappedPayload.noConfusion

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

-- A target extraction whose payload structure has a changed field type is rejected by the kernel.
/--
error: transport_theorems: ProofsC.WrappedPayload.amount does not check against the target definitions
-/
#guard_msgs (error, substring := true) in
transport_theorems TransportFixture.ProofsA with crate_a => crate_c, ProofsA => ProofsC

-- The failed transport left nothing behind.
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  if env.contains `ProofsC.WrappedPayload then throwError "partial structure transport leaked"
  if env.contains `ProofsC.Bumped then throwError "partial theorem transport leaked"

#assert_module_standard_axioms
