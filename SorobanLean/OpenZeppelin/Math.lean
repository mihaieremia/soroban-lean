import Std
import SorobanLean.Host.Math
import SorobanLean.SDK.Math
import SorobanLean.ProofAudit

namespace SorobanLean.OpenZeppelin.Math

/-!
Scale-agnostic integer rounding relations and OpenZeppelin Stellar `0.8.0`
`stellar_contract_utils::math` (`i128_fixed_point` and `i256_fixed_point`)
models and phantom-overflow decomposition proofs.
-/

/-- Rounding direction matching `stellar_contract_utils::math::Rounding`. -/
inductive Rounding where
  | floor
  | ceil
  | truncate
  deriving DecidableEq, Repr

/-- Fixed-point error codes matching `stellar_contract_utils::math::SorobanFixedPointError`. -/
inductive FixedPointError where
  | overflow
  | divisionByZero
  | invalidBase
  deriving DecidableEq, Repr

namespace FixedPointError

def code : FixedPointError → UInt32
  | .overflow => 1500
  | .divisionByZero => 1501
  | .invalidBase => 1502

def ofCode : UInt32 → Option FixedPointError
  | 1500 => some .overflow
  | 1501 => some .divisionByZero
  | 1502 => some .invalidBase
  | _ => none

theorem ofCode_code (err : FixedPointError) : ofCode err.code = some err := by
  cases err <;> rfl

end FixedPointError

/-! ## Scale-Agnostic Integer Rounding Relations -/

/-- Floor quotient specification (`q = ⌊num / d⌋` for `0 < d`). -/
def IsFloor (num d q : Int) : Prop :=
  q * d ≤ num ∧ num < (q + 1) * d

/-- Ceiling quotient specification (`q = ⌈num / d⌉` for `0 < d`). -/
def IsCeil (num d q : Int) : Prop :=
  (q - 1) * d < num ∧ num ≤ q * d

/-- Half-up quotient specification (`q = ⌊(num + d / 2) / d⌋` for `0 < d`). -/
def IsHalfUp (num d q : Int) : Prop :=
  2 * q * d - d ≤ 2 * num ∧ 2 * num < 2 * q * d + d

/-- Truncating quotient specification (`q = trunc(num / d)` toward zero). -/
def IsTruncate (num d q : Int) : Prop :=
  q = Int.tdiv num d

/-! ## Executable Signed Rounding Functions -/

/-- Signed floor division toward `-∞`, matching OpenZeppelin `div_floor` for all `d ≠ 0`
and defaulting to `0` when `d = 0`. -/
def divFloor (num d : Int) : Int :=
  if 0 ≤ d then num / d else (-num) / (-d)

/-- Signed ceiling division toward `+∞`, matching OpenZeppelin `div_ceil` for all `d ≠ 0`
and defaulting to `0` when `d = 0`. -/
def divCeil (num d : Int) : Int :=
  -divFloor (-num) d

/-- Signed truncating division toward `0`, matching Rust `/` (`Int.tdiv`). -/
def divTruncate (num d : Int) : Int :=
  Int.tdiv num d

/-- Scale-agnostic half-up division `(num + d / 2) / d`. -/
def divHalfUp (num d : Int) : Int :=
  (num + d / 2) / d

/-- Dispatch signed division by `Rounding`. -/
def divWithRounding (num d : Int) : Rounding → Int
  | .floor => divFloor num d
  | .ceil => divCeil num d
  | .truncate => divTruncate num d

/-! ## Fundamental Algebraic Helpers (Zero External Dependencies) -/

private theorem mul_le_mul_right_of_pos {a b d : Int} (hd : 0 < d) (hab : a ≤ b) :
    a * d ≤ b * d := by
  have hdiff : 0 ≤ (b - a) * d := Int.mul_nonneg (by omega) (Int.le_of_lt hd)
  rw [Int.sub_mul] at hdiff
  omega

private theorem le_of_mul_lt_add_one_mul {a b d : Int} (hd : 0 < d)
    (hlt : a * d < (b + 1) * d) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hge : b + 1 ≤ a := by omega
    have hmul : (b + 1) * d ≤ a * d := mul_le_mul_right_of_pos hd hge
    omega

private theorem lt_of_mul_lt_mul_right_of_pos {a b d : Int} (hd : 0 < d)
    (hlt : a * d < b * d) : a < b := by
  by_cases h : a < b
  · exact h
  · have hge : b ≤ a := by omega
    have hmul : b * d ≤ a * d := mul_le_mul_right_of_pos hd hge
    omega

private theorem le_of_mul_le_mul_right_of_pos {a b d : Int} (hd : 0 < d)
    (hle : a * d ≤ b * d) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hgt : b + 1 ≤ a := by omega
    have hmul : (b + 1) * d ≤ a * d := mul_le_mul_right_of_pos hd hgt
    rw [Int.add_mul, Int.one_mul] at hmul
    omega

/-! ## Rounding Soundness, Uniqueness, Ordering, Monotonicity & Round-Trip Bounds -/

theorem divFloor_of_pos (num : Int) {d : Int} (hd : 0 < d) :
    divFloor num d = num / d := by
  unfold divFloor
  rw [ite_eq_left (Int.le_of_lt hd)]

theorem divFloor_isFloor (num d : Int) (hd : 0 < d) :
    IsFloor num d (divFloor num d) := by
  rw [divFloor_of_pos num hd]
  unfold IsFloor
  have hdiv : (num / d) * d + num % d = num := Int.ediv_mul_add_emod num d
  have hrem0 : 0 ≤ num % d := Int.emod_nonneg num (by omega)
  have hremlt : num % d < d := Int.emod_lt_of_pos num hd
  have hstep : (num / d + 1) * d = (num / d) * d + d := by
    rw [Int.add_mul, Int.one_mul]
  omega

theorem divCeil_isCeil (num d : Int) (hd : 0 < d) :
    IsCeil num d (divCeil num d) := by
  unfold divCeil IsCeil
  obtain ⟨hlo, hhi⟩ := divFloor_isFloor (-num) d hd
  have hneg1 : (-divFloor (-num) d) * d = -(divFloor (-num) d * d) :=
    Int.neg_mul (divFloor (-num) d) d
  have hneg2 : (-divFloor (-num) d - 1) * d = -((divFloor (-num) d + 1) * d) := by
    rw [show -divFloor (-num) d - 1 = -(divFloor (-num) d + 1) by omega, Int.neg_mul]
  omega

theorem divHalfUp_isHalfUp (num d : Int) (_hnum : 0 ≤ num) (hd : 0 < d) (heven : d % 2 = 0) :
    IsHalfUp num d ((num + d / 2) / d) := by
  unfold IsHalfUp
  have hf := divFloor_isFloor (num + d / 2) d hd
  rw [divFloor_of_pos (num + d / 2) hd] at hf
  rcases hf with ⟨hlo, hhi⟩
  rw [Int.add_mul, Int.one_mul] at hhi
  have h2q : 2 * ((num + d / 2) / d) * d = 2 * (((num + d / 2) / d) * d) :=
    Int.mul_assoc 2 ((num + d / 2) / d) d
  omega

theorem divHalfUp_spec (num d : Int) (hnum : 0 ≤ num) (hd : 0 < d) (heven : d % 2 = 0) :
    IsHalfUp num d (divHalfUp num d) :=
  divHalfUp_isHalfUp num d hnum hd heven

theorem divTruncate_isTruncate (num d : Int) :
    IsTruncate num d (divTruncate num d) := rfl

theorem isFloor_unique {num d q₁ q₂ : Int} (hd : 0 < d)
    (h₁ : IsFloor num d q₁) (h₂ : IsFloor num d q₂) : q₁ = q₂ := by
  have h12 : q₁ ≤ q₂ := le_of_mul_lt_add_one_mul hd (Int.lt_of_le_of_lt h₁.1 h₂.2)
  have h21 : q₂ ≤ q₁ := le_of_mul_lt_add_one_mul hd (Int.lt_of_le_of_lt h₂.1 h₁.2)
  omega

theorem isCeil_unique {num d q₁ q₂ : Int} (hd : 0 < d)
    (h₁ : IsCeil num d q₁) (h₂ : IsCeil num d q₂) : q₁ = q₂ := by
  have h1 : (q₁ - 1) * d < q₂ * d := Int.lt_of_lt_of_le h₁.1 h₂.2
  have h2 : (q₂ - 1) * d < q₁ * d := Int.lt_of_lt_of_le h₂.1 h₁.2
  have l1 : q₁ - 1 < q₂ := lt_of_mul_lt_mul_right_of_pos hd h1
  have l2 : q₂ - 1 < q₁ := lt_of_mul_lt_mul_right_of_pos hd h2
  omega

theorem isHalfUp_unique {num d q₁ q₂ : Int} (hd : 0 < d)
    (h₁ : IsHalfUp num d q₁) (h₂ : IsHalfUp num d q₂) : q₁ = q₂ := by
  unfold IsHalfUp at h₁ h₂
  have h12 : 2 * q₁ * d - d < 2 * q₂ * d + d := Int.lt_of_le_of_lt h₁.1 h₂.2
  have h21 : 2 * q₂ * d - d < 2 * q₁ * d + d := Int.lt_of_le_of_lt h₂.1 h₁.2
  have e1 : (2 * q₁ - 1) * d = 2 * q₁ * d - d := by rw [Int.sub_mul, Int.one_mul]
  have e2 : (2 * q₂ + 1) * d = 2 * q₂ * d + d := by rw [Int.add_mul, Int.one_mul]
  have e3 : (2 * q₂ - 1) * d = 2 * q₂ * d - d := by rw [Int.sub_mul, Int.one_mul]
  have e4 : (2 * q₁ + 1) * d = 2 * q₁ * d + d := by rw [Int.add_mul, Int.one_mul]
  have l1 : 2 * q₁ - 1 < 2 * q₂ + 1 := lt_of_mul_lt_mul_right_of_pos hd (by omega)
  have l2 : 2 * q₂ - 1 < 2 * q₁ + 1 := lt_of_mul_lt_mul_right_of_pos hd (by omega)
  omega

private theorem divFloor_neg_both (num d : Int) (hd : d ≠ 0) :
    divFloor (-num) (-d) = divFloor num d := by
  unfold divFloor
  by_cases h : 0 ≤ d
  · have hnot : ¬ (0 ≤ -d) := by omega
    rw [ite_eq_right hnot, ite_eq_left h, Int.neg_neg, Int.neg_neg]
  · have hneg : 0 ≤ -d := by omega
    rw [ite_eq_left hneg, ite_eq_right h]

private theorem divCeil_neg_both (num d : Int) (hd : d ≠ 0) :
    divCeil (-num) (-d) = divCeil num d := by
  unfold divCeil
  rw [Int.neg_neg, ← divFloor_neg_both (-num) d hd, Int.neg_neg]

theorem divFloor_le_divCeil (num d : Int) (hd : 0 < d) :
    divFloor num d ≤ divCeil num d := by
  have hf := (divFloor_isFloor num d hd).1
  have hc := (divCeil_isCeil num d hd).2
  exact le_of_mul_le_mul_right_of_pos hd (Int.le_trans hf hc)

theorem divFloor_le_divCeil_of_ne_zero (num d : Int) (hd : d ≠ 0) :
    divFloor num d ≤ divCeil num d := by
  by_cases hpos : 0 < d
  · exact divFloor_le_divCeil num d hpos
  · have hneg : 0 < -d := by omega
    rw [← divFloor_neg_both num d hd, ← divCeil_neg_both num d hd]
    exact divFloor_le_divCeil (-num) (-d) hneg

theorem divCeil_sub_divFloor_le_one (num d : Int) (hd : 0 < d) :
    divCeil num d - divFloor num d ≤ 1 := by
  have hf := (divFloor_isFloor num d hd).2
  have hc := (divCeil_isCeil num d hd).1
  have hlt : divCeil num d - 1 < divFloor num d + 1 :=
    lt_of_mul_lt_mul_right_of_pos hd (Int.lt_trans hc hf)
  omega

theorem divCeil_sub_divFloor_le_one_of_ne_zero (num d : Int) (hd : d ≠ 0) :
    divCeil num d - divFloor num d ≤ 1 := by
  by_cases hpos : 0 < d
  · exact divCeil_sub_divFloor_le_one num d hpos
  · have hneg : 0 < -d := by omega
    rw [← divFloor_neg_both num d hd, ← divCeil_neg_both num d hd]
    exact divCeil_sub_divFloor_le_one (-num) (-d) hneg

theorem divFloor_mono {a b d : Int} (hd : 0 < d) (hab : a ≤ b) :
    divFloor a d ≤ divFloor b d := by
  have ha := (divFloor_isFloor a d hd).1
  have hb := (divFloor_isFloor b d hd).2
  exact le_of_mul_lt_add_one_mul hd (Int.lt_of_le_of_lt (Int.le_trans ha hab) hb)

theorem divCeil_mono {a b d : Int} (hd : 0 < d) (hab : a ≤ b) :
    divCeil a d ≤ divCeil b d := by
  have ha := (divCeil_isCeil a d hd).1
  have hb := (divCeil_isCeil b d hd).2
  have hlt : divCeil a d - 1 < divCeil b d :=
    lt_of_mul_lt_mul_right_of_pos hd (Int.lt_of_lt_of_le ha (Int.le_trans hab hb))
  omega

theorem divFloor_mul_self (x : Int) {y : Int} (hy : 0 < y) :
    divFloor (x * y) y = x := by
  apply isFloor_unique hy (divFloor_isFloor (x * y) y hy)
  refine ⟨Int.le_refl _, ?_⟩
  rw [Int.add_mul, Int.one_mul]
  omega

/-- Scale-agnostic round-trip no-gain bound: scaling `x` by `y`, flooring by `d`,
multiplying back by `d`, and flooring by `y` never exceeds `x`. -/
theorem mulDivFloor_roundtrip_le {x y d : Int} (_hx : 0 ≤ x) (hy : 0 < y) (hd : 0 < d) :
    divFloor (divFloor (x * y) d * d) y ≤ x := by
  have hstep1 : divFloor (x * y) d * d ≤ x * y := (divFloor_isFloor (x * y) d hd).1
  have hstep2 : divFloor (divFloor (x * y) d * d) y ≤ divFloor (x * y) y :=
    divFloor_mono hy hstep1
  rw [divFloor_mul_self x hy] at hstep2
  exact hstep2

/-! ## Exact Match with OpenZeppelin `i128_fixed_point` `tdiv` + `rem_euclid` Formulas -/

/-- OpenZeppelin `i128_fixed_point::div_floor` helper formula over `Int`. -/
def ozDivFloor (r z : Int) : Int :=
  if (r < 0 ∧ 0 < z) ∨ (0 < r ∧ z < 0) then
    Int.tdiv r z - (if 0 < r % z then 1 else 0)
  else
    Int.tdiv r z

/-- OpenZeppelin `i128_fixed_point::div_ceil` helper formula over `Int`. -/
def ozDivCeil (r z : Int) : Int :=
  if (r ≤ 0 ∧ 0 < z) ∨ (0 ≤ r ∧ z < 0) then
    Int.tdiv r z
  else
    Int.tdiv r z + (if 0 < r % z then 1 else 0)

private theorem tdiv_eq_ediv_of_nonneg {r z : Int} (hr : 0 ≤ r) (hz : 0 < z) :
    Int.tdiv r z = r / z := by
  cases r with
  | ofNat m =>
    cases z with
    | ofNat n => rfl
    | negSucc _ => omega
  | negSucc _ => omega

private theorem tdiv_neg_left (r z : Int) : Int.tdiv (-r) z = -Int.tdiv r z :=
  Int.neg_tdiv r z

private theorem tdiv_neg_right (r z : Int) : Int.tdiv r (-z) = -Int.tdiv r z :=
  Int.tdiv_neg r z

private theorem emod_pos_neg_iff (r : Int) {m : Int} (hm : 0 < m) :
    (0 < r % m) ↔ (0 < (-r) % m) := by
  have hr0 := Int.emod_nonneg r (by omega : m ≠ 0)
  have hnr0 := Int.emod_nonneg (-r) (by omega : m ≠ 0)
  by_cases h0 : r % m = 0
  · have hd := Int.mul_ediv_add_emod r m
    have hnr : -r = m * (-(r / m)) := by rw [Int.mul_neg]; omega
    have h0' : (-r) % m = 0 := by rw [hnr, Int.mul_emod_right]
    omega
  · by_cases hn0 : (-r) % m = 0
    · have hd := Int.mul_ediv_add_emod (-r) m
      have hr' : r = m * (-((-r) / m)) := by rw [Int.mul_neg]; omega
      have : r % m = 0 := by rw [hr', Int.mul_emod_right]
      omega
    · omega

private theorem ozDivFloor_eq_divFloor_pos (r : Int) {z : Int} (hzpos : 0 < z) :
    ozDivFloor r z = divFloor r z := by
  have hz : z ≠ 0 := by omega
  by_cases hrneg : r < 0
  · have hcond : (r < 0 ∧ 0 < z) ∨ (0 < r ∧ z < 0) := .inl ⟨hrneg, hzpos⟩
    unfold ozDivFloor
    rw [ite_eq_left hcond]
    have hpos_nr : 0 ≤ -r := by omega
    have ht : Int.tdiv r z = -((-r) / z) := by
      have h1 := tdiv_neg_left r z
      rw [tdiv_eq_ediv_of_nonneg hpos_nr hzpos] at h1
      omega
    rw [ht]
    apply isFloor_unique hzpos _ (divFloor_isFloor r z hzpos)
    have hdiv_r : z * (r / z) + r % z = r := Int.mul_ediv_add_emod r z
    have hdiv_nr : z * ((-r) / z) + (-r) % z = -r := Int.mul_ediv_add_emod (-r) z
    have hrem0 : 0 ≤ r % z := Int.emod_nonneg r hz
    have hremlt : r % z < z := Int.emod_lt_of_pos r hzpos
    have hnrem0 : 0 ≤ (-r) % z := Int.emod_nonneg (-r) hz
    have hnremlt : (-r) % z < z := Int.emod_lt_of_pos (-r) hzpos
    by_cases hrempos : 0 < r % z
    · rw [ite_eq_left hrempos]
      have hsum : r % z + (-r) % z = z := by
        have hadd : z * (r / z + (-r) / z) + (r % z + (-r) % z) = 0 := by
          have hmulz : z * (r / z) + z * ((-r) / z) = z * (r / z + (-r) / z) :=
            (Int.mul_add z (r / z) ((-r) / z)).symm
          omega
        by_cases hq : r / z + (-r) / z = -1
        · rw [hq] at hadd; omega
        · by_cases hqle : r / z + (-r) / z ≤ -2
          · have hmul := mul_le_mul_right_of_pos hzpos hqle
            rw [Int.mul_comm (r / z + (-r) / z) z, Int.mul_comm (-2) z] at hmul
            omega
          · have hmul : 0 ≤ z * (r / z + (-r) / z) :=
              Int.mul_nonneg (Int.le_of_lt hzpos) (by omega)
            omega
      have hrel : -((-r) / z) - 1 = divFloor r z := by
        rw [divFloor_of_pos r hzpos]
        have hadd : z * (r / z + (-r) / z + 1) = 0 := by
          rw [Int.mul_add, Int.mul_add, Int.mul_one]
          omega
        rcases Int.mul_eq_zero.mp hadd with hzz | hq0
        · omega
        · omega
      rw [hrel]
      exact divFloor_isFloor r z hzpos
    · rw [ite_eq_right hrempos, Int.sub_zero]
      have hnremz : (-r) % z = 0 := by
        have hiff := emod_pos_neg_iff r hzpos
        omega
      have hrel : -((-r) / z) = divFloor r z := by
        rw [divFloor_of_pos r hzpos]
        have hadd : z * (r / z + (-r) / z) = 0 := by
          rw [Int.mul_add]
          omega
        rcases Int.mul_eq_zero.mp hadd with hzz | hq0
        · omega
        · omega
      rw [hrel]
      exact divFloor_isFloor r z hzpos
  · have hcond : ¬ ((r < 0 ∧ 0 < z) ∨ (0 < r ∧ z < 0)) := by omega
    unfold ozDivFloor
    rw [ite_eq_right hcond, tdiv_eq_ediv_of_nonneg (by omega) hzpos, divFloor_of_pos r hzpos]

theorem ozDivFloor_eq_divFloor (r z : Int) (hz : z ≠ 0) :
    ozDivFloor r z = divFloor r z := by
  by_cases hzpos : 0 < z
  · exact ozDivFloor_eq_divFloor_pos r hzpos
  · have hzneg : z < 0 := by omega
    have hznpos : 0 < -z := by omega
    have hkey : ozDivFloor r z = ozDivFloor (-r) (-z) := by
      by_cases hrpos : 0 < r
      · have hc1 : (r < 0 ∧ 0 < z) ∨ (0 < r ∧ z < 0) := .inr ⟨hrpos, hzneg⟩
        have hc2 : (-r < 0 ∧ 0 < -z) ∨ (0 < -r ∧ -z < 0) := .inl ⟨by omega, hznpos⟩
        unfold ozDivFloor
        rw [ite_eq_left hc1, ite_eq_left hc2]
        have ht : Int.tdiv (-r) (-z) = Int.tdiv r z := by
          rw [tdiv_neg_left, tdiv_neg_right, Int.neg_neg]
        have hrem_z : r % z = r % (-z) := by
          have h := Int.emod_neg r (-z)
          rw [Int.neg_neg] at h
          exact h
        have hiff : (0 < r % z) ↔ (0 < (-r) % (-z)) := by
          rw [hrem_z]
          exact emod_pos_neg_iff r hznpos
        by_cases hp : 0 < r % z
        · rw [ite_eq_left hp, ite_eq_left (hiff.mp hp), ht]
        · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hiff.mpr h)), ht]
      · have hc1 : ¬ ((r < 0 ∧ 0 < z) ∨ (0 < r ∧ z < 0)) := by omega
        have hc2 : ¬ ((-r < 0 ∧ 0 < -z) ∨ (0 < -r ∧ -z < 0)) := by omega
        unfold ozDivFloor
        rw [ite_eq_right hc1, ite_eq_right hc2, tdiv_neg_left, tdiv_neg_right, Int.neg_neg]
    rw [hkey, ozDivFloor_eq_divFloor_pos (-r) hznpos, divFloor_neg_both r z hz]

theorem ozDivCeil_eq_divCeil (r z : Int) (hz : z ≠ 0) :
    ozDivCeil r z = divCeil r z := by
  unfold divCeil
  rw [← ozDivFloor_eq_divFloor (-r) z hz]
  unfold ozDivCeil ozDivFloor
  have ht : Int.tdiv (-r) z = -Int.tdiv r z := tdiv_neg_left r z
  by_cases hc : (r ≤ 0 ∧ 0 < z) ∨ (0 ≤ r ∧ z < 0)
  · have hnc : ¬ ((-r < 0 ∧ 0 < z) ∨ (0 < -r ∧ z < 0)) := by omega
    rw [ite_eq_left hc, ite_eq_right hnc, ht, Int.neg_neg]
  · have hnc : (-r < 0 ∧ 0 < z) ∨ (0 < -r ∧ z < 0) := by omega
    rw [ite_eq_right hc, ite_eq_left hnc, ht]
    have hpos : (0 : Int) < (z.natAbs : Int) := by
      have : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
      omega
    have h1 : r % z = r % (z.natAbs : Int) := by
      cases Int.natAbs_eq z with
      | inl h => rw [← h]
      | inr h => conv => lhs; rw [h, Int.emod_neg]
    have h2 : (-r) % z = (-r) % (z.natAbs : Int) := by
      cases Int.natAbs_eq z with
      | inl h => rw [← h]
      | inr h => conv => lhs; rw [h, Int.emod_neg]
    have hrem_iff : (0 < r % z) ↔ (0 < (-r) % z) := by
      rw [h1, h2]
      exact emod_pos_neg_iff r hpos
    by_cases hp : 0 < r % z
    · rw [ite_eq_left hp, ite_eq_left (hrem_iff.mp hp)]
      omega
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp (hrem_iff.mpr h))]
      omega

/-! ## OpenZeppelin `i256_fixed_point` Euclidean Magnitude Phantom-Overflow Decomposition -/

/-- Exact `U256` Euclidean magnitude decomposition identity used by
`stellar_contract_utils::math::i256_fixed_point::checked_mul_div_decomposed`:
1) `(X * Y) / D = q1 * q2 * D + q1 * r2 + r1 * q2 + (r1 * r2) / D`
2) `(X * Y) % D = (r1 * r2) % D`
3) `D ≤ 2 ^ 128 → r1 * r2 < 2 ^ 256` (`r1 * r2` fits in `U256` without 512-bit intermediate overflow). -/
theorem u256_phantom_overflow_decomposition (X Y D : Nat) (hD : 0 < D) :
    let q1 := X / D
    let r1 := X % D
    let q2 := Y / D
    let r2 := Y % D
    (X * Y) / D = q1 * q2 * D + q1 * r2 + r1 * q2 + (r1 * r2) / D ∧
      (X * Y) % D = (r1 * r2) % D ∧
      (D ≤ 2 ^ 128 → r1 * r2 < 2 ^ 256) := by
  dsimp only
  let q1 := X / D
  let r1 := X % D
  let q2 := Y / D
  let r2 := Y % D
  let K := q1 * q2 * D + q1 * r2 + r1 * q2
  have hX : X = q1 * D + r1 := by
    have h := Nat.div_add_mod X D
    rw [Nat.mul_comm] at h
    exact h.symm
  have hY : Y = q2 * D + r2 := by
    have h := Nat.div_add_mod Y D
    rw [Nat.mul_comm] at h
    exact h.symm
  have hXY : X * Y = r1 * r2 + K * D := by
    conv => lhs; rw [hX, hY]
    dsimp only [K]
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · change (X * Y) / D = K + (r1 * r2) / D
    rw [hXY, Nat.add_mul_div_right (r1 * r2) K hD, Nat.add_comm]
  · change (X * Y) % D = (r1 * r2) % D
    rw [hXY, Nat.add_mul_mod_self_right]
  · intro hD128
    have hr1 : r1 < 2 ^ 128 := Nat.lt_of_lt_of_le (Nat.mod_lt X hD) hD128
    have hr2 : r2 < 2 ^ 128 := Nat.lt_of_lt_of_le (Nat.mod_lt Y hD) hD128
    have hmul : r1 * r2 < 2 ^ 128 * 2 ^ 128 := by
      calc r1 * r2
        _ ≤ r1 * (2 ^ 128 - 1) := Nat.mul_le_mul_left r1 (by omega)
        _ < 2 ^ 128 * (2 ^ 128 - 1) := Nat.mul_lt_mul_of_pos_right hr1 (by decide)
        _ < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_left (by decide) (by decide)
    exact Nat.lt_of_lt_of_eq hmul (by decide)

/-! ## `FitsI128`, `FitsI256`, `i256_fixed_point` & `i128_fixed_point` Models -/

def minI128 : Int := -(2 ^ 127 : Int)
def maxI128 : Int := (2 ^ 127 : Int) - 1

def FitsI128 (z : Int) : Prop :=
  minI128 ≤ z ∧ z ≤ maxI128

instance (z : Int) : Decidable (FitsI128 z) :=
  inferInstanceAs (Decidable (minI128 ≤ z ∧ z ≤ maxI128))

def minI256 : Int := -(2 ^ 255 : Int)
def maxI256 : Int := (2 ^ 255 : Int) - 1

def FitsI256 (z : Int) : Prop :=
  minI256 ≤ z ∧ z ≤ maxI256

instance (z : Int) : Decidable (FitsI256 z) :=
  inferInstanceAs (Decidable (minI256 ≤ z ∧ z ≤ maxI256))

theorem fitsI128_imp_fitsI256 {z : Int} (h : FitsI128 z) : FitsI256 z := by
  unfold FitsI128 minI128 maxI128 at h
  unfold FitsI256 minI256 maxI256
  omega

/-- Product of any two `i128` values strictly fits inside `I256` (`[-2^255, 2^255 - 1]`). -/
theorem i128_mul_fitsI256 {x y : Int} (hx : FitsI128 x) (hy : FitsI128 y) :
    FitsI256 (x * y) := by
  unfold FitsI128 minI128 maxI128 at hx hy
  unfold FitsI256 minI256 maxI256
  have habs_x : x.natAbs ≤ 2 ^ 127 := by omega
  have habs_y : y.natAbs ≤ 2 ^ 127 := by omega
  have habs_xy : (x * y).natAbs ≤ 2 ^ 254 := by
    rw [Int.natAbs_mul]
    calc x.natAbs * y.natAbs
      _ ≤ 2 ^ 127 * y.natAbs := Nat.mul_le_mul_right y.natAbs habs_x
      _ ≤ 2 ^ 127 * 2 ^ 127 := Nat.mul_le_mul_left (2 ^ 127) habs_y
      _ = 2 ^ 254 := by decide
  omega

/-- Checked single-step `I256` rounded division (when `r` already fits `I256`). -/
def checkedDivI256 (r d : Int) (rounding : Rounding) : Option Int :=
  if d = 0 then none
  else
    let q := divWithRounding r d rounding
    if FitsI256 q then some q else none

/-- Checked single-step `i128` rounded division (when `r` already fits `i128`). -/
def checkedDivI128 (r d : Int) (rounding : Rounding) : Option Int :=
  if d = 0 then none
  else
    let q := divWithRounding r d rounding
    if FitsI128 q then some q else none

/-- Reconstruct signed `I256` from unsigned `U256` magnitude and sign flag, matching
`i256_fixed_point::from_magnitude`. -/
def fromMagnitudeI256 (mag : Nat) (negative : Bool) : Option Int :=
  if negative then
    if 0 < mag ∧ mag ≤ 2 ^ 255 then some (-(mag : Int)) else none
  else
    if mag < 2 ^ 255 then some (mag : Int) else none

/-- OpenZeppelin `i256_fixed_point::checked_mul_div_decomposed` over `U256`-bounded magnitudes. -/
def checkedMulDivDecomposedI256 (x y d : Int) (rounding : Rounding) : Option Int :=
  let absX := x.natAbs
  let absY := y.natAbs
  let absD := d.natAbs
  if absD = 0 then none
  else if 2 ^ 256 ≤ absX ∨ 2 ^ 256 ≤ absY ∨ 2 ^ 256 ≤ absD then none
  else
    let q1 := absX / absD
    let r1 := absX % absD
    let q2 := absY / absD
    let r2 := absY % absD
    let remProduct := r1 * r2
    if 2 ^ 256 ≤ remProduct then none
    else
      let mag := q1 * q2 * absD + q1 * r2 + r1 * q2 + remProduct / absD
      if 2 ^ 256 ≤ mag then none
      else
        let exact := decide (remProduct % absD = 0)
        let negative := xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))
        let roundAway := match rounding with
          | .truncate => false
          | .floor => negative && !exact
          | .ceil => !negative && !exact
        let magRounded := if roundAway then mag + 1 else mag
        if 2 ^ 256 ≤ magRounded then none
        else fromMagnitudeI256 magRounded negative

/-- OpenZeppelin `i256_fixed_point::checked_mul_div_with_rounding`:
uses fast `I256` product when `FitsI256 (x * y)` and falls back to `U256` remainder
decomposition when `x * y` overflows `I256`. -/
def checkedMulDivI256 (x y d : Int) (rounding : Rounding) : Option Int :=
  if FitsI256 (x * y) then
    checkedDivI256 (x * y) d rounding
  else
    checkedMulDivDecomposedI256 x y d rounding

/-- Panicking/error-returning counterpart `i256_fixed_point::mul_div_with_rounding`. -/
def mulDivI256 (x y d : Int) (rounding : Rounding) : Except FixedPointError Int :=
  if d = 0 then .error .divisionByZero
  else match checkedMulDivI256 x y d rounding with
    | some q => .ok q
    | none => .error .overflow

/-- OpenZeppelin `i128_fixed_point::checked_mul_div_with_rounding`:
uses fast `i128` product when `FitsI128 (x * y)`, and transparently scales to `I256`
when the intermediate product overflows `i128`. -/
def checkedMulDivI128 (x y d : Int) (rounding : Rounding) : Option Int :=
  if FitsI128 (x * y) then
    checkedDivI128 (x * y) d rounding
  else
    match checkedMulDivI256 x y d rounding with
    | some q => if FitsI128 q then some q else none
    | none => none

/-- Panicking/error-returning counterpart `i128_fixed_point::mul_div_with_rounding`. -/
def mulDivI128 (x y d : Int) (rounding : Rounding) : Except FixedPointError Int :=
  if d = 0 then .error .divisionByZero
  else match checkedMulDivI128 x y d rounding with
    | some q => .ok q
    | none => .error .overflow

/-! ## Exactness & Phantom-Overflow Transparency Theorems -/

theorem checkedDivI256_eq_some_iff (r d : Int) (rounding : Rounding) (q : Int) :
    checkedDivI256 r d rounding = some q ↔
      d ≠ 0 ∧ q = divWithRounding r d rounding ∧ FitsI256 q := by
  unfold checkedDivI256
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    by_cases hf : FitsI256 (divWithRounding r d rounding)
    · simp only [hf, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => ⟨hd, h.symm, h ▸ hf⟩, fun ⟨_, hq, _⟩ => hq.symm⟩
    · simp only [hf, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, rfl, hfits⟩
      exact hf hfits

theorem checkedDivI128_eq_some_iff (r d : Int) (rounding : Rounding) (q : Int) :
    checkedDivI128 r d rounding = some q ↔
      d ≠ 0 ∧ q = divWithRounding r d rounding ∧ FitsI128 q := by
  unfold checkedDivI128
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    by_cases hf : FitsI128 (divWithRounding r d rounding)
    · simp only [hf, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => ⟨hd, h.symm, h ▸ hf⟩, fun ⟨_, hq, _⟩ => hq.symm⟩
    · simp only [hf, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, rfl, hfits⟩
      exact hf hfits

/-- `checkedMulDivI128` handles intermediate `i128` phantom overflow transparently:
for all valid `i128` operands `x, y, d`, `checkedMulDivI128 x y d r = some q` iff
`d ≠ 0 ∧ q = divWithRounding (x * y) d r ∧ FitsI128 q`, regardless of whether `x * y`
overflows `i128`! -/
theorem checkedMulDivI128_eq_some_iff {x y d : Int}
    (hx : FitsI128 x) (hy : FitsI128 y) (_hd : FitsI128 d)
    (r : Rounding) (q : Int) :
    checkedMulDivI128 x y d r = some q ↔
      d ≠ 0 ∧ q = divWithRounding (x * y) d r ∧ FitsI128 q := by
  unfold checkedMulDivI128
  by_cases hfast : FitsI128 (x * y)
  · simp [hfast, checkedDivI128_eq_some_iff]
  · simp only [hfast, ↓reduceIte]
    have hxy256 : FitsI256 (x * y) := i128_mul_fitsI256 hx hy
    simp only [checkedMulDivI256, hxy256, ↓reduceIte]
    by_cases hdz : d = 0
    · simp [checkedDivI256, hdz]
    · simp only [checkedDivI256, hdz, ↓reduceIte]
      by_cases hf256 : FitsI256 (divWithRounding (x * y) d r)
      · simp only [hf256, ↓reduceIte]
        by_cases hf128 : FitsI128 (divWithRounding (x * y) d r)
        · simp only [hf128, ↓reduceIte, Option.some.injEq]
          exact ⟨fun h => ⟨hdz, h.symm, h ▸ hf128⟩, fun ⟨_, hq, _⟩ => hq.symm⟩
        · simp only [hf128, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨_, rfl, hfits⟩
          exact hf128 hfits
      · simp only [hf256, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨_, rfl, hfits⟩
        exact hf256 (fitsI128_imp_fitsI256 hfits)

theorem mulDivI128_eq_ok_iff {x y d : Int}
    (hx : FitsI128 x) (hy : FitsI128 y) (hd : FitsI128 d)
    (r : Rounding) (q : Int) :
    mulDivI128 x y d r = .ok q ↔
      d ≠ 0 ∧ q = divWithRounding (x * y) d r ∧ FitsI128 q := by
  unfold mulDivI128
  by_cases hdz : d = 0
  · simp [hdz]
  · simp only [hdz, ↓reduceIte]
    cases h : checkedMulDivI128 x y d r with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro hspec
      have hsome := (checkedMulDivI128_eq_some_iff hx hy hd r q).mpr hspec
      rw [h] at hsome
      contradiction
    | some val =>
      simp only [Except.ok.injEq]
      have hspec := (checkedMulDivI128_eq_some_iff hx hy hd r val).mp h
      exact ⟨fun hval => hval ▸ hspec, fun ⟨_, hq, _⟩ => hspec.2.1.trans hq.symm⟩

private def roundedMag (P D : Nat) (negative : Bool) (rounding : Rounding) : Nat :=
  let mag := P / D
  let exact := decide (P % D = 0)
  let roundAway := match rounding with
    | .truncate => false
    | .floor => negative && !exact
    | .ceil => !negative && !exact
  if roundAway then mag + 1 else mag

private theorem le_roundedMag (P D : Nat) (negative : Bool) (rounding : Rounding) :
    P / D ≤ roundedMag P D negative rounding := by
  unfold roundedMag
  dsimp only
  by_cases h : (match rounding with
      | .truncate => false
      | .floor => negative && !decide (P % D = 0)
      | .ceil => !negative && !decide (P % D = 0)) = true
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

private theorem isFloor_neg_nat (P ad : Nat) (had : 0 < ad) :
    IsFloor (-(P : Int)) (ad : Int)
      (if P % ad = 0 then -((P / ad : Nat) : Int) else -(((P / ad + 1 : Nat) : Int))) := by
  by_cases hex : P % ad = 0
  · rw [ite_eq_left hex]
    have hPeq : (P / ad) * ad = P := by
      have h := Nat.div_add_mod P ad
      rw [Nat.mul_comm] at h
      omega
    have hPcast : ((P / ad : Nat) : Int) * (ad : Int) = (P : Int) := by
      rw [← Int.natCast_mul, hPeq]
    unfold IsFloor
    have hexp1 : (-((P / ad : Nat) : Int)) * (ad : Int) = -(((P / ad : Nat) : Int) * (ad : Int)) :=
      Int.neg_mul _ _
    have hexp2 : (-((P / ad : Nat) : Int) + 1) * (ad : Int) =
        -(((P / ad : Nat) : Int) * (ad : Int)) + (ad : Int) := by
      rw [Int.add_mul, Int.neg_mul, Int.one_mul]
    omega
  · rw [ite_eq_right hex]
    have hdivP : (P / ad) * ad + P % ad = P := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod P ad
    have hrem_lt : P % ad < ad := Nat.mod_lt P had
    have hrem_pos : 0 < P % ad := Nat.pos_of_ne_zero hex
    have hPcast : ((P / ad : Nat) : Int) * (ad : Int) + ((P % ad : Nat) : Int) = (P : Int) := by
      have hc := congrArg Int.ofNat hdivP
      simpa [Int.natCast_add, Int.natCast_mul] using hc
    unfold IsFloor
    have hexp1 : (-(((P / ad + 1 : Nat) : Int))) * (ad : Int) =
        -(((P / ad : Nat) : Int) * (ad : Int) + (ad : Int)) := by
      rw [Int.natCast_add, Int.neg_mul, Int.add_mul]
      simp
    have hexp2 : (-(((P / ad + 1 : Nat) : Int)) + 1) * (ad : Int) =
        -(((P / ad : Nat) : Int) * (ad : Int)) := by
      have hs : -(((P / ad + 1 : Nat) : Int)) + 1 = -((P / ad : Nat) : Int) := by
        rw [Int.natCast_add]; omega
      rw [hs, Int.neg_mul]
    omega

private theorem isCeil_pos_nat (P ad : Nat) (had : 0 < ad) :
    IsCeil (P : Int) (ad : Int)
      (if P % ad = 0 then ((P / ad : Nat) : Int) else (((P / ad + 1 : Nat) : Int))) := by
  by_cases hex : P % ad = 0
  · rw [ite_eq_left hex]
    have hPeq : (P / ad) * ad = P := by
      have h := Nat.div_add_mod P ad
      rw [Nat.mul_comm] at h
      omega
    have hPcast : ((P / ad : Nat) : Int) * (ad : Int) = (P : Int) := by
      rw [← Int.natCast_mul, hPeq]
    unfold IsCeil
    have hexp : (((P / ad : Nat) : Int) - 1) * (ad : Int) =
        ((P / ad : Nat) : Int) * (ad : Int) - (ad : Int) := by
      rw [Int.sub_mul, Int.one_mul]
    omega
  · rw [ite_eq_right hex]
    have hdivP : (P / ad) * ad + P % ad = P := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod P ad
    have hrem_lt : P % ad < ad := Nat.mod_lt P had
    have hrem_pos : 0 < P % ad := Nat.pos_of_ne_zero hex
    have hPcast : ((P / ad : Nat) : Int) * (ad : Int) + ((P % ad : Nat) : Int) = (P : Int) := by
      have hc := congrArg Int.ofNat hdivP
      simpa [Int.natCast_add, Int.natCast_mul] using hc
    unfold IsCeil
    have hexp1 : (((P / ad + 1 : Nat) : Int) - 1) * (ad : Int) =
        ((P / ad : Nat) : Int) * (ad : Int) := by
      have hs : ((P / ad + 1 : Nat) : Int) - 1 = ((P / ad : Nat) : Int) := by
        rw [Int.natCast_add]; omega
      rw [hs]
    have hexp2 : (((P / ad + 1 : Nat) : Int)) * (ad : Int) =
        ((P / ad : Nat) : Int) * (ad : Int) + (ad : Int) := by
      rw [Int.natCast_add, Int.add_mul]
      simp
    omega

private theorem signed_div_from_nat_decomp (x y d : Int) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hd0 : d ≠ 0)
    (rounding : Rounding) :
    (if (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) = true then
      -((roundedMag (x.natAbs * y.natAbs) d.natAbs
          (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) rounding : Nat) : Int)
     else
      ((roundedMag (x.natAbs * y.natAbs) d.natAbs
          (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) rounding : Nat) : Int)) =
      divWithRounding (x * y) d rounding := by
  have had_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
  have had_int_pos : (0 : Int) < (d.natAbs : Int) := Int.natCast_pos.mpr had_pos
  have hprod_abs : (x * y).natAbs = x.natAbs * y.natAbs := Int.natAbs_mul x y
  have hxy_ne : x * y ≠ 0 := Int.mul_ne_zero hx0 hy0
  have hneg_iff :
      (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0))) = true) ↔
        ((x * y < 0 ∧ 0 < d) ∨ (0 < x * y ∧ d < 0)) := by
    by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> by_cases hd : d < 0
    · have hxy : 0 < x * y := by
        have h := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < -y)
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h; exact h
      simp [hx, hy, hd, hxy, show ¬ (x * y < 0) by omega]
    · have hxy : 0 < x * y := by
        have h := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < -y)
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h; exact h
      simp [hx, hy, hd, hxy, show ¬ (x * y < 0) by omega]
    · have hxy : x * y < 0 := by
        have h := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < y)
        rw [Int.neg_mul] at h; omega
      simp [hx, hy, hd, hxy, show ¬ (0 < x * y) by omega, show ¬ (0 < d) by omega]
    · have hxy : x * y < 0 := by
        have h := Int.mul_pos (by omega : 0 < -x) (by omega : 0 < y)
        rw [Int.neg_mul] at h; omega
      simp [hx, hy, hd, hxy, show ¬ (0 < x * y) by omega, show 0 < d by omega]
    · have hxy : x * y < 0 := by
        have h := Int.mul_pos (by omega : 0 < x) (by omega : 0 < -y)
        rw [Int.mul_neg] at h; omega
      simp [hx, hy, hd, hxy, show ¬ (0 < x * y) by omega, show ¬ (0 < d) by omega]
    · have hxy : x * y < 0 := by
        have h := Int.mul_pos (by omega : 0 < x) (by omega : 0 < -y)
        rw [Int.mul_neg] at h; omega
      simp [hx, hy, hd, hxy, show ¬ (0 < x * y) by omega, show 0 < d by omega]
    · have hxy : 0 < x * y := Int.mul_pos (by omega : 0 < x) (by omega : 0 < y)
      simp [hx, hy, hd, hxy, show ¬ (x * y < 0) by omega]
    · have hxy : 0 < x * y := Int.mul_pos (by omega : 0 < x) (by omega : 0 < y)
      simp [hx, hy, hd, hxy, show ¬ (x * y < 0) by omega]
  have hP_int : (((x.natAbs * y.natAbs) / d.natAbs : Nat) : Int) =
      ((x.natAbs * y.natAbs : Nat) : Int) / (d.natAbs : Int) :=
    Int.natCast_ediv (x.natAbs * y.natAbs) d.natAbs
  have hxy_sign : x * y =
      if x * y < 0 then -((x.natAbs * y.natAbs : Nat) : Int)
      else ((x.natAbs * y.natAbs : Nat) : Int) := by
    rw [← hprod_abs]
    by_cases h : x * y < 0
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  have hd_sign : d = if d < 0 then -(d.natAbs : Int) else (d.natAbs : Int) := by
    by_cases h : d < 0
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  have htdiv_mag :
      Int.tdiv (x * y) d =
        if xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0))) then
          -(((x.natAbs * y.natAbs) / d.natAbs : Nat) : Int)
        else (((x.natAbs * y.natAbs) / d.natAbs : Nat) : Int) := by
    conv => lhs; rw [hxy_sign, hd_sign]
    have hbase : Int.tdiv ((x.natAbs * y.natAbs : Nat) : Int) (d.natAbs : Int) =
        (((x.natAbs * y.natAbs) / d.natAbs : Nat) : Int) := by
      rw [tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _) had_int_pos, hP_int]
    by_cases hneg : xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0))) = true
    · rw [ite_eq_left hneg]
      rcases hneg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ d < 0), tdiv_neg_left, hbase]
      · rw [ite_eq_right (by omega : ¬ x * y < 0), ite_eq_left h2, tdiv_neg_right, hbase]
    · simp only [Bool.not_eq_true] at hneg
      rw [hneg]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsame : ¬ ((x * y < 0 ∧ 0 < d) ∨ (0 < x * y ∧ d < 0)) :=
        fun hc => Bool.false_ne_true (hneg.symm.trans (hneg_iff.mpr hc))
      by_cases h1 : x * y < 0
      · rw [ite_eq_left h1, ite_eq_left (by omega : d < 0), tdiv_neg_left, tdiv_neg_right, Int.neg_neg, hbase]
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ d < 0), hbase]
  cases rounding with
  | truncate =>
    simp only [roundedMag, divWithRounding, divTruncate, Bool.false_eq_true, ↓reduceIte]
    exact htdiv_mag.symm
  | floor =>
    simp only [roundedMag, divWithRounding]
    by_cases hneg : xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0))) = true
    · simp only [hneg, Bool.true_and, ↓reduceIte]
      have hdiv_eq : divFloor (x * y) d = divFloor (-((x.natAbs * y.natAbs : Nat) : Int)) (d.natAbs : Int) := by
        rcases hneg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · conv => lhs; rw [hxy_sign, hd_sign]
          rw [ite_eq_left h1, ite_eq_right (by omega : ¬ d < 0)]
        · conv => lhs; rw [hxy_sign, hd_sign]
          rw [ite_eq_right (by omega : ¬ x * y < 0), ite_eq_left h2,
            ← divFloor_neg_both ((x.natAbs * y.natAbs : Nat) : Int) (-(d.natAbs : Int)) (by omega), Int.neg_neg]
      rw [hdiv_eq]
      apply isFloor_unique had_int_pos _
        (divFloor_isFloor (-((x.natAbs * y.natAbs : Nat) : Int)) (d.natAbs : Int) had_int_pos)
      have hf := isFloor_neg_nat (x.natAbs * y.natAbs) d.natAbs had_pos
      by_cases hex : (x.natAbs * y.natAbs) % d.natAbs = 0
      · simp only [hex, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        exact hf
      · simp only [hex, decide_false, Bool.not_false, ↓reduceIte] at hf ⊢
        exact hf
    · simp only [Bool.not_eq_true] at hneg
      simp only [hneg, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hsame : ¬ ((x * y < 0 ∧ 0 < d) ∨ (0 < x * y ∧ d < 0)) :=
        fun hc => Bool.false_ne_true (hneg.symm.trans (hneg_iff.mpr hc))
      rw [← ozDivFloor_eq_divFloor (x * y) d hd0]
      unfold ozDivFloor
      rw [ite_eq_right hsame, htdiv_mag, hneg]
      rfl
  | ceil =>
    simp only [roundedMag, divWithRounding]
    by_cases hneg : xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0))) = true
    · simp only [hneg, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hcond : (x * y ≤ 0 ∧ 0 < d) ∨ (0 ≤ x * y ∧ d < 0) := by
        rcases hneg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      rw [← ozDivCeil_eq_divCeil (x * y) d hd0]
      unfold ozDivCeil
      rw [ite_eq_left hcond, htdiv_mag, ite_eq_left hneg]
    · simp only [Bool.not_eq_true] at hneg
      simp only [hneg, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      have hsame : ¬ ((x * y < 0 ∧ 0 < d) ∨ (0 < x * y ∧ d < 0)) :=
        fun hc => Bool.false_ne_true (hneg.symm.trans (hneg_iff.mpr hc))
      have hdiv_eq : divCeil (x * y) d = divCeil ((x.natAbs * y.natAbs : Nat) : Int) (d.natAbs : Int) := by
        by_cases h1 : x * y < 0
        · have h2 : d < 0 := by omega
          conv => lhs; rw [hxy_sign, hd_sign]
          rw [ite_eq_left h1, ite_eq_left h2]
          exact divCeil_neg_both ((x.natAbs * y.natAbs : Nat) : Int) (d.natAbs : Int) (by omega)
        · have h2 : ¬ (d < 0) := by omega
          conv => lhs; rw [hxy_sign, hd_sign]
          rw [ite_eq_right h1, ite_eq_right h2]
      rw [hdiv_eq]
      apply isCeil_unique had_int_pos _
        (divCeil_isCeil ((x.natAbs * y.natAbs : Nat) : Int) (d.natAbs : Int) had_int_pos)
      have hc := isCeil_pos_nat (x.natAbs * y.natAbs) d.natAbs had_pos
      by_cases hex : (x.natAbs * y.natAbs) % d.natAbs = 0
      · simp only [hex, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        exact hc
      · simp only [hex, decide_false, Bool.not_false, ↓reduceIte] at hc ⊢
        exact hc

/-- Full phantom-overflow soundness for `checkedMulDivI256` over the `|d| ≤ 2 ^ 128` domain:
whenever `x, y, d` fit `I256` and `d.natAbs ≤ 2 ^ 128`, `checkedMulDivI256 x y d r = some q`
iff `d ≠ 0 ∧ q = divWithRounding (x * y) d r ∧ FitsI256 q` (even when `x * y` exceeds 256 bits). -/
theorem checkedMulDivI256_eq_some_iff {x y d : Int}
    (hx : FitsI256 x) (hy : FitsI256 y) (hd : FitsI256 d) (hdBound : d.natAbs ≤ 2 ^ 128)
    (r : Rounding) (q : Int) :
    checkedMulDivI256 x y d r = some q ↔
      d ≠ 0 ∧ q = divWithRounding (x * y) d r ∧ FitsI256 q := by
  unfold checkedMulDivI256
  by_cases hfast : FitsI256 (x * y)
  · simp [hfast, checkedDivI256_eq_some_iff]
  · simp only [hfast, ↓reduceIte]
    by_cases hdz : d = 0
    · subst hdz
      simp [checkedMulDivDecomposedI256]
    · have hx0 : x ≠ 0 := by intro h; subst h; simp [FitsI256, minI256, maxI256] at hfast
      have hy0 : y ≠ 0 := by intro h; subst h; simp [FitsI256, minI256, maxI256] at hfast
      have had_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hdz
      have hx_u256 : ¬ (2 ^ 256 ≤ x.natAbs) := by
        unfold FitsI256 minI256 maxI256 at hx; omega
      have hy_u256 : ¬ (2 ^ 256 ≤ y.natAbs) := by
        unfold FitsI256 minI256 maxI256 at hy; omega
      have hd_u256 : ¬ (2 ^ 256 ≤ d.natAbs) := by
        unfold FitsI256 minI256 maxI256 at hd; omega
      obtain ⟨hdecomp_div, hdecomp_mod, hdecomp_rem⟩ :=
        u256_phantom_overflow_decomposition x.natAbs y.natAbs d.natAbs had_pos
      have hrem_u256 : ¬ (2 ^ 256 ≤ (x.natAbs % d.natAbs) * (y.natAbs % d.natAbs)) :=
        Nat.not_le.mpr (hdecomp_rem hdBound)
      have hprod_ge : 2 ^ 255 ≤ x.natAbs * y.natAbs := by
        have habs : (x * y).natAbs = x.natAbs * y.natAbs := Int.natAbs_mul x y
        unfold FitsI256 minI256 maxI256 at hfast
        omega
      have hmag_pos : 0 < (x.natAbs * y.natAbs) / d.natAbs := by
        have hd_le : d.natAbs ≤ 2 ^ 255 := by omega
        exact Nat.div_pos (Nat.le_trans hd_le hprod_ge) had_pos
      have hsigned := signed_div_from_nat_decomp x y d hx0 hy0 hdz r
      unfold checkedMulDivDecomposedI256
      simp only [Nat.ne_of_gt had_pos, hx_u256, hy_u256, hd_u256, or_self, ↓reduceIte,
        hrem_u256, ← hdecomp_div, ← hdecomp_mod]
      change (if 2 ^ 256 ≤ (x.natAbs * y.natAbs) / d.natAbs then none
        else if 2 ^ 256 ≤ roundedMag (x.natAbs * y.natAbs) d.natAbs
          (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) r then none
        else fromMagnitudeI256
          (roundedMag (x.natAbs * y.natAbs) d.natAbs
            (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) r)
          (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0))))) = some q ↔
          d ≠ 0 ∧ q = divWithRounding (x * y) d r ∧ FitsI256 q
      have hmagR_ge : (x.natAbs * y.natAbs) / d.natAbs ≤
          roundedMag (x.natAbs * y.natAbs) d.natAbs
            (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) r :=
        le_roundedMag _ _ _ _
      have hmagR_pos : 0 < roundedMag (x.natAbs * y.natAbs) d.natAbs
          (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) r :=
        Nat.lt_of_lt_of_le hmag_pos hmagR_ge
      constructor
      · intro hres
        by_cases hm1 : 2 ^ 256 ≤ (x.natAbs * y.natAbs) / d.natAbs
        · rw [ite_eq_left hm1] at hres; contradiction
        · rw [ite_eq_right hm1] at hres
          by_cases hm2 : 2 ^ 256 ≤ roundedMag (x.natAbs * y.natAbs) d.natAbs
              (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) r
          · rw [ite_eq_left hm2] at hres; contradiction
          · rw [ite_eq_right hm2] at hres
            unfold fromMagnitudeI256 at hres
            by_cases hneg : (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) = true
            · rw [ite_eq_left hneg] at hres hsigned
              split at hres
              · simp only [Option.some.injEq] at hres
                refine ⟨hdz, hres.symm.trans hsigned, ?_⟩
                rw [← hres]
                unfold FitsI256 minI256 maxI256
                omega
              · contradiction
            · rw [ite_eq_right hneg] at hres hsigned
              split at hres
              · simp only [Option.some.injEq] at hres
                refine ⟨hdz, hres.symm.trans hsigned, ?_⟩
                rw [← hres]
                unfold FitsI256 minI256 maxI256
                omega
              · contradiction
      · rintro ⟨_, rfl, hfits⟩
        rw [← hsigned] at hfits ⊢
        unfold FitsI256 minI256 maxI256 at hfits
        by_cases hneg : (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) = true
        · rw [ite_eq_left hneg] at hfits ⊢
          have hle255 : roundedMag (x.natAbs * y.natAbs) d.natAbs
              (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) r ≤ 2 ^ 255 := by omega
          have hm2 : ¬ (2 ^ 256 ≤ roundedMag (x.natAbs * y.natAbs) d.natAbs
              (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) r) := by omega
          have hm1 : ¬ (2 ^ 256 ≤ (x.natAbs * y.natAbs) / d.natAbs) := by omega
          rw [ite_eq_right hm1, ite_eq_right hm2]
          unfold fromMagnitudeI256
          rw [ite_eq_left hneg, ite_eq_left ⟨hmagR_pos, hle255⟩]
        · rw [ite_eq_right hneg] at hfits ⊢
          have hlt255 : roundedMag (x.natAbs * y.natAbs) d.natAbs
              (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) r < 2 ^ 255 := by omega
          have hm2 : ¬ (2 ^ 256 ≤ roundedMag (x.natAbs * y.natAbs) d.natAbs
              (xor (decide (x < 0)) (xor (decide (y < 0)) (decide (d < 0)))) r) := by omega
          have hm1 : ¬ (2 ^ 256 ≤ (x.natAbs * y.natAbs) / d.natAbs) := by omega
          rw [ite_eq_right hm1, ite_eq_right hm2]
          unfold fromMagnitudeI256
          rw [ite_eq_right hneg, ite_eq_left hlt255]

theorem mulDivI256_eq_ok_iff {x y d : Int}
    (hx : FitsI256 x) (hy : FitsI256 y) (hd : FitsI256 d) (hdBound : d.natAbs ≤ 2 ^ 128)
    (r : Rounding) (q : Int) :
    mulDivI256 x y d r = .ok q ↔
      d ≠ 0 ∧ q = divWithRounding (x * y) d r ∧ FitsI256 q := by
  unfold mulDivI256
  by_cases hdz : d = 0
  · simp [hdz]
  · simp only [hdz, ↓reduceIte]
    cases h : checkedMulDivI256 x y d r with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro hspec
      have hsome := (checkedMulDivI256_eq_some_iff hx hy hd hdBound r q).mpr hspec
      rw [h] at hsome
      contradiction
    | some val =>
      simp only [Except.ok.injEq]
      have hspec := (checkedMulDivI256_eq_some_iff hx hy hd hdBound r val).mp h
      exact ⟨fun hval => hval ▸ hspec, fun ⟨_, hq, _⟩ => hspec.2.1.trans hq.symm⟩

/-! ## Concrete Non-Vacuity & Phantom-Overflow Witnesses -/

/-- Witness 1: `i128` phantom overflow recovery (`2^100 * 2^100 = 2^200 > i128::MAX`,
divided by `2^100` recovers `2^100` without overflow). -/
theorem checkedMulDivI128_phantom_overflow_nonvacuous :
    ¬ FitsI128 ((2 ^ 100 : Int) * (2 ^ 100 : Int)) ∧
      checkedMulDivI128 (2 ^ 100) (2 ^ 100) (2 ^ 100) .floor = some (2 ^ 100) := by
  decide

/-- Witness 2: `I256` phantom overflow recovery (`2^180 * 2^180 = 2^360 > I256::MAX`,
divided by `2^120 ≤ 2^128` recovers `2^240` via `U256` remainder decomposition). -/
theorem checkedMulDivI256_phantom_overflow_nonvacuous :
    ¬ FitsI256 ((2 ^ 180 : Int) * (2 ^ 180 : Int)) ∧
      checkedMulDivI256 (2 ^ 180) (2 ^ 180) (2 ^ 120) .floor = some (2 ^ 240) := by
  decide

/-- Witness 3: Signed rounding directions diverge on negative and positive non-exact ratios. -/
theorem rounding_directions_nonvacuous :
    divWithRounding (-7) 3 .floor = -3 ∧
      divWithRounding (-7) 3 .ceil = -2 ∧
      divWithRounding (-7) 3 .truncate = -2 ∧
      divWithRounding 7 3 .floor = 2 ∧
      divWithRounding 7 3 .ceil = 3 ∧
      divHalfUp 7 4 = 2 := by
  decide

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.Math
