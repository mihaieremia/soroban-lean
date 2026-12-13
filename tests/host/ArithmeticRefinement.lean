import SorobanLean.Wasm.ArithmeticRefinement

namespace ArithmeticRefinementTests
open SorobanLean.Wasm.CheckedArithmetic SorobanLean.Wasm.ArithmeticRefinement
open SorobanLean.Wasm.CheckedArithmetic.Value

theorem maximum (xs : List Value) :
    checkedAdd (encode 4294967294) (encode 1) xs = some (i64 (encode 4294967295) :: xs) := by
  rw [checked_add]
  rfl

theorem overflow (xs : List Value) :
    checkedAdd (encode 4294967295) (encode 1) xs = none := by
  rw [checked_add]
  rfl

-- The correct low byte alone does not establish canonicality.
theorem noncanonical (xs : List Value) : checkedAdd 260 (encode 0) xs = none := by
  have bad : decode 260 = none := by rfl
  unfold checkedAdd
  rw [bad]
  rfl

theorem any_overflow (xs : List Value) (x y : U32) (bad : 2^32 ≤ x.toNat + y.toNat) :
    checkedAdd (encode x) (encode y) xs = none := by
  rw [checked_add, ite_eq_right (Nat.not_lt.mpr bad)]

end ArithmeticRefinementTests
#assert_module_standard_axioms
