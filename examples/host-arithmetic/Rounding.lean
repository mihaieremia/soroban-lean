import SorobanLean.Host.GuestInt256
import SorobanLean.SDK.Math

open SorobanLean.Host.GuestInt256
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

theorem signed_add_import (table : SorobanLean.Host.GuestObjects.Table)
    (memory : Option SorobanLean.Wasm.MemoryState)
    (lhs rhs : Word) (x y : SorobanLean.Host.Math.Word)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .ok y) :
    invoke ⟨"i", "v", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed
          ((SorobanLean.Host.Math.i256_add x y).map some)) ∧
      (SorobanLean.Host.Math.i256_add x y).map BitVec.toInt =
        SorobanLean.Host.Math.arithmeticResult
          (SorobanLean.Host.Math.signedRange (x.toInt + y.toInt)) :=
  i256_add_vm table memory lhs rhs x y left right
