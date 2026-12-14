import TransportFixture.Crates

/-! Proofs about `crate_a` only, in the style of a per-crate proof module. -/

open Aeneas Aeneas.Std Result

namespace ProofsA

/-- A proof-module structure, rather than a structure supplied by the extraction module. -/
structure WrappedPayload where
  payload : crate_a.Payload
  enabled : Bool

/-- A definition whose transported body only type-checks when the target payload field is `U32`. -/
def WrappedPayload.amount (wrapped : WrappedPayload) : Std.U32 := wrapped.payload.amount

@[simp]
theorem WrappedPayload.payload_mk (payload : crate_a.Payload) (enabled : Bool) :
    (WrappedPayload.mk payload enabled).payload = payload := rfl

@[simp]
theorem WrappedPayload.amount_mk (payload : crate_a.Payload) (enabled : Bool) :
    (WrappedPayload.mk payload enabled).amount = payload.amount := rfl

/-- A proof-side helper definition (transported along with the theorems). -/
def Bumped (x y : Std.U32) : Prop := y.val = x.val + 1

@[step]
theorem bump_spec (x : Std.U32) (h : x.val + 1 ≤ Std.U32.max) :
    crate_a.bump x ⦃ y => Bumped x y ⦄ := by
  unfold crate_a.bump Bumped
  step*

theorem bumpTwice_spec (x : Std.U32) (h : x.val + 2 ≤ Std.U32.max) :
    crate_a.bumpTwice x ⦃ y => y.val = x.val + 2 ⦄ := by
  unfold crate_a.bumpTwice
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  · unfold Bumped at hy; omega
  · unfold Bumped at hy hz; omega

@[simp]
theorem Bumped_iff (x y : Std.U32) : Bumped x y ↔ y.val = x.val + 1 := Iff.rfl

/-- Mentions the crate's structure type, its projections and its constructor. -/
theorem bumpPair_spec (p : crate_a.Pair) (h : p.lo.val + 1 ≤ Std.U32.max) :
    crate_a.bumpPair p ⦃ q => q.hi = p.hi ∧ q.lo.val = p.lo.val + 1 ⦄ := by
  unfold crate_a.bumpPair
  step as ⟨lo, hlo⟩
  simp_all

end ProofsA
