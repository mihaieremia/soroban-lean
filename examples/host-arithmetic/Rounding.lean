import SorobanLean.SDK.Math

open SorobanLean.SDK.Math

/-- Half-up division, as a contract would write it on top of a host sum. -/
def halfUp (numerator divisor : Nat) : Nat :=
  (numerator + divisor / 2) / divisor

theorem checked_sum_is_integer_sum
    (lhs rhs : SorobanLean.Host.Math.Word) (fits : lhs.toNat + rhs.toNat < 2 ^ 256) :
    (U256.checked_add lhs rhs).map (Option.map BitVec.toNat) =
      .ok (some (lhs.toNat + rhs.toNat)) := by
  rw [U256.checked_add_spec]
  simp [SorobanLean.Host.Math.unsignedRange, fits]

theorem half_up_of_checked_sum (lhs rhs : SorobanLean.Host.Math.Word)
    (fits : lhs.toNat + rhs.toNat < 2 ^ 256) (divisor : Nat) (_nz : divisor ≠ 0) :
    halfUp (lhs.toNat + rhs.toNat) divisor =
      match (U256.checked_add lhs rhs).map (Option.map BitVec.toNat) with
      | .ok (some n) => halfUp n divisor
      | _ => 0 := by
  rw [checked_sum_is_integer_sum lhs rhs fits]
