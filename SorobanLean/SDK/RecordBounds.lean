import SorobanLean.ProofAudit

namespace SorobanLean.SDK.RecordBounds

/-- A linear function on an integer interval lies between its endpoint values. -/
private theorem scale (x a b y lo hi : Int) (hx : a ≤ x ∧ x ≤ b)
    (left : lo ≤ a * y ∧ a * y ≤ hi) (right : lo ≤ b * y ∧ b * y ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  by_cases h : 0 ≤ y
  · exact ⟨Int.le_trans left.1 (Int.mul_le_mul_of_nonneg_right hx.1 h),
           Int.le_trans (Int.mul_le_mul_of_nonneg_right hx.2 h) right.2⟩
  · have neg : 0 ≤ -y := by omega
    have l := Int.mul_le_mul_of_nonneg_right hx.1 neg
    have r := Int.mul_le_mul_of_nonneg_right hx.2 neg
    simp only [Int.mul_neg] at l r
    omega

/-- Four corner checks suffice for any signed product of decoded fields. -/
theorem product (x y a b c d lo hi : Int)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (corners : (lo ≤ a*c ∧ a*c ≤ hi) ∧ (lo ≤ a*d ∧ a*d ≤ hi) ∧
               (lo ≤ b*c ∧ b*c ≤ hi) ∧ (lo ≤ b*d ∧ b*d ≤ hi)) :
    lo ≤ x*y ∧ x*y ≤ hi := by
  obtain ⟨ac, ad, bc, bd⟩ := corners
  rw [Int.mul_comm x y]
  apply scale y c d x lo hi hy
  · rw [Int.mul_comm c x]
    exact scale x a b c lo hi hx ac bc
  · rw [Int.mul_comm d x]
    exact scale x a b d lo hi hx ad bd

end SorobanLean.SDK.RecordBounds
#assert_module_standard_axioms
