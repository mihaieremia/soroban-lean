import SorobanLean.SDK.RecordBounds

namespace SorobanLean.SDK.RecordBounds

/-- None represents the overflow branch before the storage operation. -/
def checkedI128 (z : Int) : Option (BitVec 128) :=
  if -(2^127) ≤ z ∧ z < 2^127 then some (BitVec.ofInt 128 z) else none

theorem checked_exact (z : Int) (fits : -(2^127) ≤ z ∧ z < 2^127) :
    checkedI128 z = some (BitVec.ofInt 128 z) ∧ (BitVec.ofInt 128 z).toInt = z := by
  refine ⟨ite_eq_left fits, ?_⟩
  exact BitVec.toInt_ofInt_eq_self (by decide) fits.1 fits.2

end SorobanLean.SDK.RecordBounds
#assert_module_standard_axioms
