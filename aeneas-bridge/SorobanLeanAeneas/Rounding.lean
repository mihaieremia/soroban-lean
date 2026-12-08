module
public import Aeneas
public import SorobanLeanAeneas.CoreModels
public import SorobanLeanAeneas.SdkModels
@[expose] public section

/-! # Scale-Agnostic Integer Rounding & OpenZeppelin Stellar `math` Models (`module`)

Formalizes:
1. Scale-agnostic relational rounding predicates (`IsFloor`, `IsCeil`, `IsHalfUp`,
   `IsTruncate`) over `Int` for any positive divisor/scale `d > 0`, together with
   uniqueness, monotonicity, Euclidean/ceiling/half-up realizations, and round-trip
   no-gain theorems (including ERC-4626 virtual-share deposit/redeem no-gain).
2. Executable Aeneas `Result` models and specification theorems for OpenZeppelin
   Stellar `0.8.0` `stellar_contract_utils::math`:
   - `Rounding` (`Floor`, `Ceil`, `Truncate`) and `SorobanFixedPointError`
   - `I256FixedPoint` (`checked_mul_div_*` and `mul_div_*`, including the exact `U256`
     Euclidean magnitude decomposition `(X * Y) / D = q1*q2*D + q1*r2 + r1*q2 + (r1*r2)/D`
     for `0 < D ≤ 2^128`)
   - `I128FixedPoint` (`checked_mul_div_*` and `mul_div_*` over `Std.I128`, with
     `mul_div_floor_spec`, `mul_div_ceil_spec`, `mul_div_floor_le_ceil`, and transparent
     phantom-overflow recovery whenever `0 < d.val` and the mathematical quotient fits
     `Std.I128`).
-/

namespace SorobanLeanAeneas.Rounding

open Aeneas Aeneas.Std Result

/-! ## 1. Rounding Mode & Error Codes (`stellar_contract_utils::math`) -/

set_option linter.dupNamespace false

/-- Rounding direction for division operations (`stellar_contract_utils::math::Rounding`). -/
inductive Rounding where
  | Floor
  | Ceil
  | Truncate
  deriving DecidableEq, Repr

/-- Error codes emitted by panicking fixed-point operations
(`stellar_contract_utils::math::SorobanFixedPointError`). -/
inductive SorobanFixedPointError where
  | Overflow
  | DivisionByZero
  | InvalidBase
  deriving DecidableEq, Repr

def SorobanFixedPointError.toU32 : SorobanFixedPointError → UInt32
  | .Overflow => 1500
  | .DivisionByZero => 1501
  | .InvalidBase => 1502

/-! ## 2. Scale-Agnostic Relational Rounding Specifications -/

/-- `q = ⌊num / d⌋` for positive divisor `d > 0`: `q * d ≤ num < (q + 1) * d`. -/
def IsFloor (num d q : Int) : Prop :=
  q * d ≤ num ∧ num < (q + 1) * d

/-- `q = ⌈num / d⌉` for positive divisor `d > 0`: `(q - 1) * d < num ≤ q * d`. -/
def IsCeil (num d q : Int) : Prop :=
  (q - 1) * d < num ∧ num ≤ q * d

/-- Half-up rounded quotient `q = ⌊(num + d/2) / d⌋` for `d > 0`:
`2 * q * d - d ≤ 2 * num < 2 * q * d + d`. -/
def IsHalfUp (num d q : Int) : Prop :=
  2 * q * d - d ≤ 2 * num ∧ 2 * num < 2 * q * d + d

/-- Truncated-toward-zero quotient `q = trunc(num / d)`. -/
def IsTruncate (num d q : Int) : Prop :=
  q = Int.tdiv num d

/-- Unified relational specification indexed by `Rounding`. -/
def IsRounded (mode : Rounding) (num d q : Int) : Prop :=
  match mode with
  | .Floor => IsFloor num d q
  | .Ceil => IsCeil num d q
  | .Truncate => IsTruncate num d q

/-! ### Uniqueness, Ordering, Monotonicity & Realization Theorems -/

private theorem mul_lt_of_lt_of_pos {a b d : Int} (hab : a < b) (hd : 0 < d) :
    a * d < b * d := by
  have h1 : (a + 1) * d ≤ b * d :=
    Int.mul_le_mul_of_nonneg_right (by omega : a + 1 ≤ b) (Int.le_of_lt hd)
  have h2 : (a + 1) * d = a * d + d := by rw [Int.add_mul, Int.one_mul]
  omega

private theorem le_of_mul_le_mul_right_pos {a b d : Int} (h : a * d ≤ b * d) (hd : 0 < d) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b * d < a * d := mul_lt_of_lt_of_pos (by omega : b < a) hd
    omega

theorem isFloor_unique {num d q1 q2 : Int}
    (hd : 0 < d) (h1 : IsFloor num d q1) (h2 : IsFloor num d q2) :
    q1 = q2 := by
  unfold IsFloor at h1 h2
  have hle1 : q1 < q2 + 1 := by
    by_cases h : q1 < q2 + 1
    · exact h
    · have hm : (q2 + 1) * d ≤ q1 * d :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)
      omega
  have hle2 : q2 < q1 + 1 := by
    by_cases h : q2 < q1 + 1
    · exact h
    · have hm : (q1 + 1) * d ≤ q2 * d :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)
      omega
  omega

theorem isCeil_unique {num d q1 q2 : Int}
    (hd : 0 < d) (h1 : IsCeil num d q1) (h2 : IsCeil num d q2) :
    q1 = q2 := by
  unfold IsCeil at h1 h2
  have hle1 : q1 - 1 < q2 := by
    by_cases h : q1 - 1 < q2
    · exact h
    · have hm : q2 * d ≤ (q1 - 1) * d :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)
      omega
  have hle2 : q2 - 1 < q1 := by
    by_cases h : q2 - 1 < q1
    · exact h
    · have hm : q1 * d ≤ (q2 - 1) * d :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)
      omega
  omega

theorem isHalfUp_unique {num d q1 q2 : Int}
    (hd : 0 < d) (h1 : IsHalfUp num d q1) (h2 : IsHalfUp num d q2) :
    q1 = q2 := by
  unfold IsHalfUp at h1 h2
  have hle1 : q1 ≤ q2 := by
    by_cases h : q1 ≤ q2
    · exact h
    · have hm : (q2 + 1) * d ≤ q1 * d :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)
      have hexp : (q2 + 1) * d = q2 * d + d := by rw [Int.add_mul, Int.one_mul]
      have h2q1 : 2 * q1 * d = 2 * (q1 * d) := Int.mul_assoc 2 q1 d
      have h2q2 : 2 * q2 * d = 2 * (q2 * d) := Int.mul_assoc 2 q2 d
      omega
  have hle2 : q2 ≤ q1 := by
    by_cases h : q2 ≤ q1
    · exact h
    · have hm : (q1 + 1) * d ≤ q2 * d :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hd)
      have hexp : (q1 + 1) * d = q1 * d + d := by rw [Int.add_mul, Int.one_mul]
      have h2q1 : 2 * q1 * d = 2 * (q1 * d) := Int.mul_assoc 2 q1 d
      have h2q2 : 2 * q2 * d = 2 * (q2 * d) := Int.mul_assoc 2 q2 d
      omega
  omega

theorem isFloor_le_isCeil {num d qf qc : Int}
    (hd : 0 < d) (hf : IsFloor num d qf) (hc : IsCeil num d qc) :
    qf ≤ qc :=
  le_of_mul_le_mul_right_pos (Int.le_trans hf.1 hc.2) hd

theorem isCeil_sub_isFloor_le_one {num d qf qc : Int}
    (hd : 0 < d) (hf : IsFloor num d qf) (hc : IsCeil num d qc) :
    qc - qf ≤ 1 := by
  unfold IsFloor at hf
  unfold IsCeil at hc
  by_cases h : qc - qf ≤ 1
  · exact h
  · have hm : (qf + 1) * d ≤ (qc - 1) * d :=
      Int.mul_le_mul_of_nonneg_right (by omega : qf + 1 ≤ qc - 1) (Int.le_of_lt hd)
    omega

theorem isFloor_mono {num1 num2 d q1 q2 : Int}
    (hd : 0 < d) (hnum : num1 ≤ num2) (h1 : IsFloor num1 d q1) (h2 : IsFloor num2 d q2) :
    q1 ≤ q2 := by
  unfold IsFloor at h1 h2
  by_cases h : q1 ≤ q2
  · exact h
  · have hm : (q2 + 1) * d ≤ q1 * d :=
      Int.mul_le_mul_of_nonneg_right (by omega : q2 + 1 ≤ q1) (Int.le_of_lt hd)
    omega

theorem isCeil_mono {num1 num2 d q1 q2 : Int}
    (hd : 0 < d) (hnum : num1 ≤ num2) (h1 : IsCeil num1 d q1) (h2 : IsCeil num2 d q2) :
    q1 ≤ q2 := by
  unfold IsCeil at h1 h2
  by_cases h : q1 ≤ q2
  · exact h
  · have hm : q2 * d ≤ (q1 - 1) * d :=
      Int.mul_le_mul_of_nonneg_right (by omega : q2 ≤ q1 - 1) (Int.le_of_lt hd)
    omega

theorem ediv_isFloor (num : Int) {d : Int} (hd : 0 < d) :
    IsFloor num d (num / d) := by
  unfold IsFloor
  have hdiv : (num / d) * d + num % d = num := Int.ediv_mul_add_emod num d
  have hlo : 0 ≤ num % d := Int.emod_nonneg num (Int.ne_of_gt hd)
  have hhi : num % d < d := Int.emod_lt_of_pos num hd
  have hstep : (num / d + 1) * d = (num / d) * d + d := by
    rw [Int.add_mul, Int.one_mul]
  omega

/-- Mathematical ceiling division `⌈num / d⌉ = -((-num) / d)` over `Int`. -/
def ceilDiv (num d : Int) : Int :=
  -((-num) / d)

theorem ceilDiv_isCeil (num : Int) {d : Int} (hd : 0 < d) :
    IsCeil num d (-((-num) / d)) := by
  have hf : IsFloor (-num) d ((-num) / d) := ediv_isFloor (-num) hd
  unfold IsFloor at hf
  unfold IsCeil
  let q := (-num) / d
  change (-q - 1) * d < num ∧ num ≤ (-q) * d
  have h1 : (-q) * d = -(q * d) := Int.neg_mul q d
  have h2 : (-q - 1) * d = -((q + 1) * d) := by
    have : -q - 1 = -(q + 1) := by omega
    rw [this, Int.neg_mul]
  have hf1 : q * d ≤ -num := hf.1
  have hf2 : -num < (q + 1) * d := hf.2
  omega

theorem add_sub_one_ediv_isCeil (num : Int) {d : Int} (hd : 0 < d) :
    IsCeil num d ((num + d - 1) / d) := by
  have hf : IsFloor (num + d - 1) d ((num + d - 1) / d) := ediv_isFloor (num + d - 1) hd
  unfold IsFloor at hf
  unfold IsCeil
  let q := (num + d - 1) / d
  change (q - 1) * d < num ∧ num ≤ q * d
  have hsub : (q - 1) * d = q * d - d := by
    rw [Int.sub_mul, Int.one_mul]
  have hadd : (q + 1) * d = q * d + d := by
    rw [Int.add_mul, Int.one_mul]
  have hf1 : q * d ≤ num + d - 1 := hf.1
  have hf2 : num + d - 1 < (q + 1) * d := hf.2
  omega

theorem ceilDiv_eq_add_sub_one_ediv (num : Int) {d : Int} (hd : 0 < d) :
    -((-num) / d) = (num + d - 1) / d :=
  isCeil_unique hd (ceilDiv_isCeil num hd) (add_sub_one_ediv_isCeil num hd)

theorem halfUp_isHalfUp {num d : Int}
    (_hnum : 0 ≤ num) (hd : 0 < d) (heven : d % 2 = 0) :
    IsHalfUp num d ((num + d / 2) / d) := by
  have hf : IsFloor (num + d / 2) d ((num + d / 2) / d) := ediv_isFloor (num + d / 2) hd
  unfold IsFloor at hf
  unfold IsHalfUp
  let q := (num + d / 2) / d
  change 2 * q * d - d ≤ 2 * num ∧ 2 * num < 2 * q * d + d
  have hhalf : 2 * (d / 2) = d := by
    have := Int.mul_ediv_add_emod d 2
    omega
  have hadd : (q + 1) * d = q * d + d := by rw [Int.add_mul, Int.one_mul]
  have hassoc : 2 * q * d = 2 * (q * d) := Int.mul_assoc 2 q d
  have hf1 : q * d ≤ num + d / 2 := hf.1
  have hf2 : num + d / 2 < (q + 1) * d := hf.2
  omega

/-! ### Round-Trip & No-Gain Theorems -/

theorem ceil_ge_floor (num : Int) {d : Int} (hd : 0 < d) :
    num / d ≤ -((-num) / d) :=
  isFloor_le_isCeil hd (ediv_isFloor num hd) (ceilDiv_isCeil num hd)

theorem floor_then_floor_le (x : Int) {n d : Int} (hn : 0 < n) (hd : 0 < d) :
    (((x * n) / d) * d) / n ≤ x := by
  let s := (x * n) / d
  have hs : s * d ≤ x * n := (ediv_isFloor (x * n) hd).1
  let x' := (s * d) / n
  have hx' : x' * n ≤ s * d := (ediv_isFloor (s * d) hn).1
  exact le_of_mul_le_mul_right_pos (Int.le_trans hx' hs) hn

/-- ERC-4626 virtual-share deposit-then-redeem round-trip no-gain theorem:
minting `s = ⌊a * (S + V) / (A + 1)⌋` shares for `a ≥ 0` assets against pool reserves
`A ≥ 0`, total shares `S ≥ 0`, and positive virtual shares `V > 0`, then immediately
redeeming `s` shares against updated reserves `A + a` and `S + s` yields at most `a` assets. -/
theorem deposit_redeem_roundtrip_le {A S V a : Int}
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hV : 0 < V) (ha : 0 ≤ a) :
    ((a * (S + V)) / (A + 1) * (A + 1 + a)) / (S + V + (a * (S + V)) / (A + 1)) ≤ a := by
  let s := (a * (S + V)) / (A + 1)
  have hA1 : 0 < A + 1 := by omega
  have hSV : 0 < S + V := by omega
  have hsNonneg : 0 ≤ s :=
    Int.ediv_nonneg (Int.mul_nonneg ha (Int.le_of_lt hSV)) (Int.le_of_lt hA1)
  let D := S + V + s
  have hD : 0 < D := by omega
  have hsFloor : s * (A + 1) ≤ a * (S + V) := (ediv_isFloor (a * (S + V)) hA1).1
  have hNumLe : s * (A + 1 + a) ≤ a * D := by
    have hL : s * (A + 1 + a) = s * (A + 1) + s * a := Int.mul_add s (A + 1) a
    have hR : a * D = a * (S + V) + a * s := Int.mul_add a (S + V) s
    have hcomm : s * a = a * s := Int.mul_comm s a
    omega
  let q := (s * (A + 1 + a)) / D
  have hqFloor : q * D ≤ s * (A + 1 + a) := (ediv_isFloor (s * (A + 1 + a)) hD).1
  exact le_of_mul_le_mul_right_pos (Int.le_trans hqFloor hNumLe) hD

/-! ### Exact Correspondence Between Rust `tdiv` + `rem_euclid` Adjustment and `IsFloor`/`IsCeil` -/

private theorem tmod_eq_zero_iff_emod_eq_zero (a : Int) {b : Int} (hb : 0 < b) :
    Int.tmod a b = 0 ↔ a % b = 0 := by
  have ht : (Int.tdiv a b) * b + Int.tmod a b = a := Int.tdiv_mul_add_tmod a b
  have he : (a / b) * b + a % b = a := Int.ediv_mul_add_emod a b
  constructor
  · intro htm
    have ha : a = (Int.tdiv a b) * b := by omega
    rw [ha, Int.mul_emod_left]
  · intro hem
    have ha : a = (a / b) * b := by omega
    have hdiv : (Int.tdiv a b) * b + Int.tmod a b = (a / b) * b := by omega
    have hlt : Int.tmod a b < b := Int.tmod_lt_of_pos a hb
    have hgt : -b < Int.tmod a b := by
      by_cases ha0 : 0 ≤ a
      · have hnn : 0 ≤ Int.tmod a b := Int.tmod_nonneg b ha0
        omega
      · have hneg : Int.tmod (-(-a)) b = -Int.tmod (-a) b := Int.neg_tmod (-a) b
        have hlt' : Int.tmod (-a) b < b := Int.tmod_lt_of_pos (-a) hb
        rw [Int.neg_neg] at hneg
        omega
    by_cases hq : Int.tdiv a b = a / b
    · rw [hq] at hdiv; omega
    · by_cases hql : Int.tdiv a b < a / b
      · have hm : (Int.tdiv a b + 1) * b ≤ (a / b) * b :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hb)
        rw [Int.add_mul, Int.one_mul] at hm
        omega
      · have hm : (a / b + 1) * b ≤ (Int.tdiv a b) * b :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hb)
        rw [Int.add_mul, Int.one_mul] at hm
        omega

private theorem tmod_neg_bounds {a b : Int} (ha : a ≤ 0) (hb : 0 < b) :
    -b < Int.tmod a b ∧ Int.tmod a b ≤ 0 := by
  have hneg : Int.tmod (-(-a)) b = -Int.tmod (-a) b := Int.neg_tmod (-a) b
  rw [Int.neg_neg] at hneg
  have hnn : 0 ≤ Int.tmod (-a) b := Int.tmod_nonneg b (by omega : 0 ≤ -a)
  have hlt : Int.tmod (-a) b < b := Int.tmod_lt_of_pos (-a) hb
  omega

theorem tdiv_floor_adjust_eq_ediv (r : Int) {z : Int} (hz : 0 < z) :
    (if (r < 0 && z > 0) || (r > 0 && z < 0) then
      Int.tdiv r z - (if Int.emod r z > 0 then 1 else 0)
    else
      Int.tdiv r z) = r / z := by
  by_cases hr : r < 0
  · have hcond : ((r < 0 && z > 0) || (r > 0 && z < 0)) = true := by
      simp [hr, hz]
    rw [hcond]
    simp only [↓reduceIte]
    apply isFloor_unique hz _ (ediv_isFloor r hz)
    have ht : (Int.tdiv r z) * z + Int.tmod r z = r := Int.tdiv_mul_add_tmod r z
    have htb := tmod_neg_bounds (Int.le_of_lt hr) hz
    have hremNonneg : 0 ≤ Int.emod r z := Int.emod_nonneg r (Int.ne_of_gt hz)
    by_cases hrem : Int.emod r z > 0
    · rw [ite_eq_left hrem]
      have htmNe : Int.tmod r z ≠ 0 := by
        intro h0
        have := (tmod_eq_zero_iff_emod_eq_zero r hz).mp h0
        change r % z = 0 at this
        change r % z > 0 at hrem
        omega
      unfold IsFloor
      have hsub : (Int.tdiv r z - 1) * z = (Int.tdiv r z) * z - z := by
        rw [Int.sub_mul, Int.one_mul]
      have hcancel : Int.tdiv r z - 1 + 1 = Int.tdiv r z := by omega
      rw [hcancel]
      omega
    · rw [ite_eq_right hrem]
      simp only [Int.sub_zero]
      have hrem0 : r % z = 0 := by
        change ¬ (r % z > 0) at hrem
        change 0 ≤ r % z at hremNonneg
        omega
      have htm0 : Int.tmod r z = 0 := (tmod_eq_zero_iff_emod_eq_zero r hz).mpr hrem0
      unfold IsFloor
      have hadd : (Int.tdiv r z + 1) * z = (Int.tdiv r z) * z + z := by
        rw [Int.add_mul, Int.one_mul]
      omega
  · have hcond : ((r < 0 && z > 0) || (r > 0 && z < 0)) = false := by
      have h1 : ¬ (r < 0) := hr
      have h2 : ¬ (z < 0) := by omega
      simp [h1, h2]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Int.tdiv_eq_ediv_of_nonneg (by omega)

theorem tdiv_ceil_adjust_eq_ceilDiv (r : Int) {z : Int} (hz : 0 < z) :
    (if (r ≤ 0 && z > 0) || (r ≥ 0 && z < 0) then
      Int.tdiv r z
    else
      Int.tdiv r z + (if Int.emod r z > 0 then 1 else 0)) = -((-r) / z) := by
  by_cases hr : r ≤ 0
  · have hcond : ((r ≤ 0 && z > 0) || (r ≥ 0 && z < 0)) = true := by
      simp [hr, hz]
    rw [hcond]
    simp only [↓reduceIte]
    apply isCeil_unique hz _ (ceilDiv_isCeil r hz)
    have ht : (Int.tdiv r z) * z + Int.tmod r z = r := Int.tdiv_mul_add_tmod r z
    have htb := tmod_neg_bounds hr hz
    unfold IsCeil
    have hsub : (Int.tdiv r z - 1) * z = (Int.tdiv r z) * z - z := by
      rw [Int.sub_mul, Int.one_mul]
    omega
  · have hcond : ((r ≤ 0 && z > 0) || (r ≥ 0 && z < 0)) = false := by
      have h1 : ¬ (r ≤ 0) := hr
      have h2 : ¬ (z < 0) := by omega
      simp [h1, h2]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply isCeil_unique hz _ (ceilDiv_isCeil r hz)
    have hrPos : 0 ≤ r := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg hrPos]
    have he : (r / z) * z + r % z = r := Int.ediv_mul_add_emod r z
    have hremNonneg : 0 ≤ r % z := Int.emod_nonneg r (Int.ne_of_gt hz)
    have hremLt : r % z < z := Int.emod_lt_of_pos r hz
    by_cases hrem : Int.emod r z > 0
    · rw [ite_eq_left hrem]
      unfold IsCeil
      have hcancel : r / z + 1 - 1 = r / z := by omega
      rw [hcancel]
      have hadd : (r / z + 1) * z = (r / z) * z + z := by rw [Int.add_mul, Int.one_mul]
      change r % z > 0 at hrem
      omega
    · rw [ite_eq_right hrem]
      have hrem0 : r % z = 0 := by
        change ¬ (r % z > 0) at hrem
        omega
      unfold IsCeil
      simp only [Int.add_zero]
      have hsub : (r / z - 1) * z = (r / z) * z - z := by rw [Int.sub_mul, Int.one_mul]
      omega

/-! ## 3. OpenZeppelin Stellar `0.8.0` `i256_fixed_point` (`I256FixedPoint`) -/

namespace I256FixedPoint

/-! ### Exact `U256` Euclidean Magnitude Decomposition (`0 < D ≤ 2^128`) -/

/-- Exact Euclidean quotient decomposition used by OpenZeppelin Stellar `0.8.0`'s
512-bit-free `I256` phantom-overflow fallback:
for `q1 = X / D`, `r1 = X % D`, `q2 = Y / D`, `r2 = Y % D`,
`(X * Y) / D = q1 * q2 * D + q1 * r2 + r1 * q2 + (r1 * r2) / D`. -/
theorem u256_mul_div_decomp {X Y D : Nat} (hD : 0 < D) :
    let q1 := X / D
    let r1 := X % D
    let q2 := Y / D
    let r2 := Y % D
    (X * Y) / D = q1 * q2 * D + q1 * r2 + r1 * q2 + (r1 * r2) / D := by
  dsimp only
  let q1 := X / D
  let r1 := X % D
  let q2 := Y / D
  let r2 := Y % D
  have hX : D * q1 + r1 = X := Nat.div_add_mod X D
  have hY : D * q2 + r2 = Y := Nat.div_add_mod Y D
  let K := q1 * q2 * D + q1 * r2 + r1 * q2
  have hExpand : X * Y = r1 * r2 + K * D := by
    rw [← hX, ← hY]
    dsimp only [K]
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  rw [hExpand, Nat.add_mul_div_right _ _ hD, Nat.add_comm]

/-- Exact Euclidean remainder decomposition: `(X * Y) % D = ((X % D) * (Y % D)) % D`,
justifying why exactness of `(X * Y) / D` is decided by `(r1 * r2) % D = 0` alone. -/
theorem u256_mul_mod_decomp (X Y D : Nat) :
    (X * Y) % D = ((X % D) * (Y % D)) % D := by
  let q1 := X / D
  let r1 := X % D
  let q2 := Y / D
  let r2 := Y % D
  have hX : D * q1 + r1 = X := Nat.div_add_mod X D
  have hY : D * q2 + r2 = Y := Nat.div_add_mod Y D
  let K := q1 * q2 * D + q1 * r2 + r1 * q2
  have hExpand : X * Y = r1 * r2 + K * D := by
    rw [← hX, ← hY]
    dsimp only [K]
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  rw [hExpand, Nat.add_mul_mod_self_right]

/-- Whenever `0 < D ≤ 2^128`, the remainder product `(X % D) * (Y % D)` strictly fits in
`U256` (`< 2^256`). -/
theorem u256_rem_product_fits_of_le_pow128 (X Y : Nat) {D : Nat}
    (hD0 : 0 < D) (hD : D ≤ 2^128) :
    SdkModels.U256.InRange ((X % D) * (Y % D)) := by
  have hr1 : X % D < D := Nat.mod_lt X hD0
  have hr2 : Y % D < D := Nat.mod_lt Y hD0
  have hle : (X % D) * (Y % D) ≤ (2^128 - 1) * (2^128 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold SdkModels.U256.InRange
  omega

/-! ### Executable Aeneas `Result` Models (`i256_fixed_point`) -/

/-- Absolute value of a signed `I256` as an unsigned `U256` magnitude. -/
def to_magnitude (v : SdkModels.I256.T) : Result SdkModels.U256.T :=
  SdkModels.U256.checked v.natAbs

/-- Reapplies `negative` to a `U256` magnitude, returning `None` if out of signed `I256`
range (or if `negative = true` and `mag = 0`, matching OpenZeppelin `0.8.0`'s
`(U256::MAX - mag).checked_add(1)?`). -/
def from_magnitude (mag : SdkModels.U256.T) (negative : Bool) :
    Result (Option SdkModels.I256.T) :=
  if negative then
    if mag = 0 ∨ mag > 2^255 then ok none
    else ok (some (-(mag : Int)))
  else
    if mag > 2^255 - 1 then ok none
    else ok (some (mag : Int))

/-- Monadic `Result (Option α)` bind (`?` operator inside Aeneas `Result`). -/
def bindOpt {α β : Type _} (m : Result (Option α)) (k : α → Result (Option β)) :
    Result (Option β) := do
  let opt ← m
  match opt with
  | none => ok none
  | some x => k x

/-- Remainder-decomposition fallback (`i256_fixed_point::checked_mul_div_decomposed`). -/
def checked_mul_div_decomposed
    (x y denominator : SdkModels.I256.T) (rounding : Rounding) :
    Result (Option SdkModels.I256.T) := do
  let abs_x ← to_magnitude x
  let abs_y ← to_magnitude y
  let abs_d ← to_magnitude denominator
  bindOpt (SdkModels.U256.checked_div abs_x abs_d) fun q1 =>
  bindOpt (SdkModels.U256.checked_rem_euclid abs_x abs_d) fun r1 =>
  bindOpt (SdkModels.U256.checked_div abs_y abs_d) fun q2 =>
  bindOpt (SdkModels.U256.checked_rem_euclid abs_y abs_d) fun r2 =>
  bindOpt (SdkModels.U256.checked_mul r1 r2) fun rem_product =>
  bindOpt (SdkModels.U256.checked_mul q1 q2) fun q1_q2 =>
  bindOpt (SdkModels.U256.checked_mul q1_q2 abs_d) fun term1 =>
  bindOpt (SdkModels.U256.checked_mul q1 r2) fun term2 =>
  bindOpt (SdkModels.U256.checked_add term1 term2) fun mag1 =>
  bindOpt (SdkModels.U256.checked_mul r1 q2) fun term3 =>
  bindOpt (SdkModels.U256.checked_add mag1 term3) fun mag2 =>
  bindOpt (SdkModels.U256.checked_div rem_product abs_d) fun term4 =>
  bindOpt (SdkModels.U256.checked_add mag2 term4) fun mag0 =>
  bindOpt (SdkModels.U256.checked_rem_euclid rem_product abs_d) fun rem_rem =>
  let exact : Bool := decide (rem_rem = 0)
  let negative : Bool := xor (xor (decide (x < 0)) (decide (y < 0))) (decide (denominator < 0))
  let round_away_from_zero : Bool :=
    match rounding with
    | .Truncate => false
    | .Floor => negative && !exact
    | .Ceil => !negative && !exact
  bindOpt
    (if round_away_from_zero then SdkModels.U256.checked_add mag0 1 else ok (some mag0))
    fun mag => from_magnitude mag negative

/-- Checked `floor(r / z)` on `I256`. -/
def checked_div_floor (r z : SdkModels.I256.T) : Result (Option SdkModels.I256.T) :=
  if (r < 0 && z > 0) || (r > 0 && z < 0) then
    bindOpt (SdkModels.I256.checked_rem_euclid r z) fun remainder =>
    bindOpt (SdkModels.I256.checked_div r z) fun quotient =>
    SdkModels.I256.checked_sub quotient (if remainder > 0 then 1 else 0)
  else
    SdkModels.I256.checked_div r z

/-- Panicking `floor(r / z)` on `I256`. -/
def div_floor (r z : SdkModels.I256.T) : Result SdkModels.I256.T := do
  if (r < 0 && z > 0) || (r > 0 && z < 0) then
    let remainder ← SdkModels.I256.rem_euclid r z
    let quotient ← SdkModels.I256.div r z
    SdkModels.I256.sub quotient (if remainder > 0 then 1 else 0)
  else
    SdkModels.I256.div r z

/-- Checked `ceil(r / z)` on `I256`. -/
def checked_div_ceil (r z : SdkModels.I256.T) : Result (Option SdkModels.I256.T) :=
  if (r ≤ 0 && z > 0) || (r ≥ 0 && z < 0) then
    SdkModels.I256.checked_div r z
  else
    bindOpt (SdkModels.I256.checked_rem_euclid r z) fun remainder =>
    bindOpt (SdkModels.I256.checked_div r z) fun quotient =>
    SdkModels.I256.checked_add quotient (if remainder > 0 then 1 else 0)

/-- Panicking `ceil(r / z)` on `I256`. -/
def div_ceil (r z : SdkModels.I256.T) : Result SdkModels.I256.T := do
  if (r ≤ 0 && z > 0) || (r ≥ 0 && z < 0) then
    SdkModels.I256.div r z
  else
    let remainder ← SdkModels.I256.rem_euclid r z
    let quotient ← SdkModels.I256.div r z
    SdkModels.I256.add quotient (if remainder > 0 then 1 else 0)

def checked_mul_div_floor (x y denominator : SdkModels.I256.T) :
    Result (Option SdkModels.I256.T) := do
  let prod ← SdkModels.I256.checked_mul x y
  match prod with
  | some r => checked_div_floor r denominator
  | none => checked_mul_div_decomposed x y denominator .Floor

def checked_mul_div_ceil (x y denominator : SdkModels.I256.T) :
    Result (Option SdkModels.I256.T) := do
  let prod ← SdkModels.I256.checked_mul x y
  match prod with
  | some r => checked_div_ceil r denominator
  | none => checked_mul_div_decomposed x y denominator .Ceil

def checked_mul_div (x y denominator : SdkModels.I256.T) :
    Result (Option SdkModels.I256.T) := do
  let prod ← SdkModels.I256.checked_mul x y
  match prod with
  | some r => SdkModels.I256.checked_div r denominator
  | none => checked_mul_div_decomposed x y denominator .Truncate

def checked_mul_div_with_rounding
    (x y denominator : SdkModels.I256.T) (rounding : Rounding) :
    Result (Option SdkModels.I256.T) :=
  match rounding with
  | .Floor => checked_mul_div_floor x y denominator
  | .Ceil => checked_mul_div_ceil x y denominator
  | .Truncate => checked_mul_div x y denominator

def mul_div_floor (x y denominator : SdkModels.I256.T) : Result SdkModels.I256.T := do
  let prod ← SdkModels.I256.checked_mul x y
  match prod with
  | some r => div_floor r denominator
  | none =>
    let dec ← checked_mul_div_decomposed x y denominator .Floor
    match dec with
    | some res => ok res
    | none => fail .panic

def mul_div_ceil (x y denominator : SdkModels.I256.T) : Result SdkModels.I256.T := do
  let prod ← SdkModels.I256.checked_mul x y
  match prod with
  | some r => div_ceil r denominator
  | none =>
    let dec ← checked_mul_div_decomposed x y denominator .Ceil
    match dec with
    | some res => ok res
    | none => fail .panic

def mul_div (x y denominator : SdkModels.I256.T) : Result SdkModels.I256.T := do
  let prod ← SdkModels.I256.checked_mul x y
  match prod with
  | some r => SdkModels.I256.div r denominator
  | none =>
    let dec ← checked_mul_div_decomposed x y denominator .Truncate
    match dec with
    | some res => ok res
    | none => fail .panic

def mul_div_with_rounding
    (x y denominator : SdkModels.I256.T) (rounding : Rounding) :
    Result SdkModels.I256.T :=
  match rounding with
  | .Floor => mul_div_floor x y denominator
  | .Ceil => mul_div_ceil x y denominator
  | .Truncate => mul_div x y denominator

/-! ### `I256FixedPoint` Fast-Path Totality Lemmas for `InRange` Numerators and `0 < z` -/

private theorem tdiv_inRange_of_inRange_pos {r z : Int}
    (hr : SdkModels.I256.InRange r) (hz : 0 < z) :
    SdkModels.I256.InRange (Int.tdiv r z) := by
  unfold SdkModels.I256.InRange SdkModels.I256.MIN SdkModels.I256.MAX at *
  by_cases hr0 : 0 ≤ r
  · rw [Int.tdiv_eq_ediv_of_nonneg hr0]
    have hlo : 0 ≤ r / z := Int.ediv_nonneg hr0 (Int.le_of_lt hz)
    have hhi : r / z ≤ r := Int.ediv_le_self z hr0
    omega
  · have hneg : Int.tdiv (-(-r)) z = -Int.tdiv (-r) z := Int.neg_tdiv (-r) z
    rw [Int.neg_neg] at hneg
    rw [hneg, Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -r)]
    have hlo : 0 ≤ (-r) / z := Int.ediv_nonneg (by omega) (Int.le_of_lt hz)
    have hhi : (-r) / z ≤ -r := Int.ediv_le_self z (by omega)
    omega

private theorem ediv_inRange_of_inRange_pos {r z : Int}
    (hr : SdkModels.I256.InRange r) (hz : 0 < z) :
    SdkModels.I256.InRange (r / z) := by
  unfold SdkModels.I256.InRange SdkModels.I256.MIN SdkModels.I256.MAX at *
  by_cases hz1 : z = 1
  · subst hz1; rw [Int.ediv_one]; exact hr
  · have hz2 : 2 ≤ z := by omega
    have hf := ediv_isFloor r hz
    unfold IsFloor at hf
    have hlo : -(2^255 : Int) ≤ r / z := by
      by_cases h : -(2^255 : Int) ≤ r / z
      · exact h
      · have hneg : 0 ≤ -(r / z + 1) := by omega
        have hmul : (-(r / z + 1)) * 2 ≤ (-(r / z + 1)) * z :=
          Int.mul_le_mul_of_nonneg_left hz2 hneg
        have heq : (-(r / z + 1)) * z = -((r / z + 1) * z) := Int.neg_mul _ _
        omega
    have hhi : r / z ≤ 2^255 - 1 := by
      by_cases h : r / z ≤ 2^255 - 1
      · exact h
      · have hpos : 0 ≤ r / z := by omega
        have hmul : (r / z) * 2 ≤ (r / z) * z := Int.mul_le_mul_of_nonneg_left hz2 hpos
        omega
    exact ⟨hlo, hhi⟩

private theorem ceilDiv_inRange_of_inRange_pos {r z : Int}
    (hr : SdkModels.I256.InRange r) (hz : 0 < z) :
    SdkModels.I256.InRange (-((-r) / z)) := by
  unfold SdkModels.I256.InRange SdkModels.I256.MIN SdkModels.I256.MAX at *
  by_cases hz1 : z = 1
  · subst hz1; simp; omega
  · have hz2 : 2 ≤ z := by omega
    have hc := ceilDiv_isCeil r hz
    unfold IsCeil at hc
    let q := -((-r) / z)
    change -(2^255 : Int) ≤ q ∧ q ≤ 2^255 - 1
    have hlo : -(2^255 : Int) ≤ q := by
      by_cases h : -(2^255 : Int) ≤ q
      · exact h
      · have hneg : 0 ≤ -q := by omega
        have hmul : (-q) * 2 ≤ (-q) * z := Int.mul_le_mul_of_nonneg_left hz2 hneg
        have heq : (-q) * z = -(q * z) := Int.neg_mul q z
        have hc2 : r ≤ q * z := hc.2
        omega
    have hhi : q ≤ 2^255 - 1 := by
      by_cases h : q ≤ 2^255 - 1
      · exact h
      · have hpos : 0 ≤ q - 1 := by omega
        have hmul : (q - 1) * 2 ≤ (q - 1) * z := Int.mul_le_mul_of_nonneg_left hz2 hpos
        have hc1 : (q - 1) * z < r := hc.1
        omega
    exact ⟨hlo, hhi⟩

theorem checked_div_floor_eq_of_inRange_pos {r z : Int}
    (hr : SdkModels.I256.InRange r) (hz : 0 < z) :
    checked_div_floor r z = ok (some (r / z)) := by
  have htIn := tdiv_inRange_of_inRange_pos hr hz
  have heIn := ediv_inRange_of_inRange_pos hr hz
  have hzNe : z ≠ 0 := Int.ne_of_gt hz
  have hNoOv : ¬ (r = SdkModels.I256.MIN ∧ z = -1) := by omega
  have hAdj := tdiv_floor_adjust_eq_ediv r hz
  unfold checked_div_floor
  by_cases hcond : ((r < 0 && z > 0) || (r > 0 && z < 0)) = true
  · rw [hcond] at hAdj ⊢
    simp only [↓reduceIte, bindOpt] at hAdj ⊢
    have hRem : SdkModels.I256.checked_rem_euclid r z = ok (some (Int.emod r z)) :=
      (SdkModels.I256.checked_rem_euclid_eq_some_iff r z _).mpr ⟨hzNe, hNoOv, rfl⟩
    have hDiv : SdkModels.I256.checked_div r z = ok (some (Int.tdiv r z)) :=
      (SdkModels.I256.checked_div_eq_some_iff r z _).mpr ⟨hzNe, htIn, rfl⟩
    rw [hRem, bind_ok]
    dsimp only []
    rw [hDiv, bind_ok]
    dsimp only []
    exact (SdkModels.I256.checked_sub_eq_some_iff _ _ (r / z)).mpr ⟨by rwa [hAdj], hAdj.symm⟩
  · have hcondF : ((r < 0 && z > 0) || (r > 0 && z < 0)) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [hcondF] at hAdj ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hAdj ⊢
    rw [← hAdj]
    exact (SdkModels.I256.checked_div_eq_some_iff r z _).mpr ⟨hzNe, htIn, rfl⟩

theorem div_floor_eq_of_inRange_pos {r z : Int}
    (hr : SdkModels.I256.InRange r) (hz : 0 < z) :
    div_floor r z = ok (r / z) := by
  have htIn := tdiv_inRange_of_inRange_pos hr hz
  have heIn := ediv_inRange_of_inRange_pos hr hz
  have hzNe : z ≠ 0 := Int.ne_of_gt hz
  have hNoOv : ¬ (r = SdkModels.I256.MIN ∧ z = -1) := by omega
  have hAdj := tdiv_floor_adjust_eq_ediv r hz
  unfold div_floor
  by_cases hcond : ((r < 0 && z > 0) || (r > 0 && z < 0)) = true
  · rw [hcond] at hAdj ⊢
    simp only [↓reduceIte] at hAdj ⊢
    have hRem : SdkModels.I256.rem_euclid r z = ok (Int.emod r z) :=
      (SdkModels.I256.rem_euclid_ok_iff r z _).mpr ⟨hzNe, hNoOv, rfl⟩
    have hDiv : SdkModels.I256.div r z = ok (Int.tdiv r z) :=
      (SdkModels.I256.div_ok_iff r z _).mpr ⟨hzNe, htIn, rfl⟩
    rw [hRem, bind_ok, hDiv, bind_ok]
    exact (SdkModels.I256.sub_ok_iff _ _ (r / z)).mpr ⟨by rwa [hAdj], hAdj.symm⟩
  · have hcondF : ((r < 0 && z > 0) || (r > 0 && z < 0)) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [hcondF] at hAdj ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hAdj ⊢
    rw [← hAdj]
    exact (SdkModels.I256.div_ok_iff r z _).mpr ⟨hzNe, htIn, rfl⟩

theorem checked_div_ceil_eq_of_inRange_pos {r z : Int}
    (hr : SdkModels.I256.InRange r) (hz : 0 < z) :
    checked_div_ceil r z = ok (some (-((-r) / z))) := by
  have htIn := tdiv_inRange_of_inRange_pos hr hz
  have hcIn := ceilDiv_inRange_of_inRange_pos hr hz
  have hzNe : z ≠ 0 := Int.ne_of_gt hz
  have hNoOv : ¬ (r = SdkModels.I256.MIN ∧ z = -1) := by omega
  have hAdj := tdiv_ceil_adjust_eq_ceilDiv r hz
  unfold checked_div_ceil
  by_cases hcond : ((r ≤ 0 && z > 0) || (r ≥ 0 && z < 0)) = true
  · rw [hcond] at hAdj ⊢
    simp only [↓reduceIte] at hAdj ⊢
    rw [← hAdj]
    exact (SdkModels.I256.checked_div_eq_some_iff r z _).mpr ⟨hzNe, htIn, rfl⟩
  · have hcondF : ((r ≤ 0 && z > 0) || (r ≥ 0 && z < 0)) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [hcondF] at hAdj ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, bindOpt] at hAdj ⊢
    have hRem : SdkModels.I256.checked_rem_euclid r z = ok (some (Int.emod r z)) :=
      (SdkModels.I256.checked_rem_euclid_eq_some_iff r z _).mpr ⟨hzNe, hNoOv, rfl⟩
    have hDiv : SdkModels.I256.checked_div r z = ok (some (Int.tdiv r z)) :=
      (SdkModels.I256.checked_div_eq_some_iff r z _).mpr ⟨hzNe, htIn, rfl⟩
    rw [hRem, bind_ok]
    dsimp only []
    rw [hDiv, bind_ok]
    dsimp only []
    exact (SdkModels.I256.checked_add_eq_some_iff _ _ (-((-r) / z))).mpr ⟨by rwa [hAdj], hAdj.symm⟩

theorem div_ceil_eq_of_inRange_pos {r z : Int}
    (hr : SdkModels.I256.InRange r) (hz : 0 < z) :
    div_ceil r z = ok (-((-r) / z)) := by
  have htIn := tdiv_inRange_of_inRange_pos hr hz
  have hcIn := ceilDiv_inRange_of_inRange_pos hr hz
  have hzNe : z ≠ 0 := Int.ne_of_gt hz
  have hNoOv : ¬ (r = SdkModels.I256.MIN ∧ z = -1) := by omega
  have hAdj := tdiv_ceil_adjust_eq_ceilDiv r hz
  unfold div_ceil
  by_cases hcond : ((r ≤ 0 && z > 0) || (r ≥ 0 && z < 0)) = true
  · rw [hcond] at hAdj ⊢
    simp only [↓reduceIte] at hAdj ⊢
    rw [← hAdj]
    exact (SdkModels.I256.div_ok_iff r z _).mpr ⟨hzNe, htIn, rfl⟩
  · have hcondF : ((r ≤ 0 && z > 0) || (r ≥ 0 && z < 0)) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [hcondF] at hAdj ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hAdj ⊢
    have hRem : SdkModels.I256.rem_euclid r z = ok (Int.emod r z) :=
      (SdkModels.I256.rem_euclid_ok_iff r z _).mpr ⟨hzNe, hNoOv, rfl⟩
    have hDiv : SdkModels.I256.div r z = ok (Int.tdiv r z) :=
      (SdkModels.I256.div_ok_iff r z _).mpr ⟨hzNe, htIn, rfl⟩
    rw [hRem, bind_ok, hDiv, bind_ok]
    exact (SdkModels.I256.add_ok_iff _ _ (-((-r) / z))).mpr ⟨by rwa [hAdj], hAdj.symm⟩

/-! ### Full `I256FixedPoint` Soundness (Fast Path + `U256` Decomposition Fallback) -/

private theorem to_magnitude_eq_of_inRange {v : Int} (hv : SdkModels.I256.InRange v) :
    to_magnitude v = ok v.natAbs := by
  unfold to_magnitude
  refine (SdkModels.U256.checked_ok_iff v.natAbs v.natAbs).mpr ⟨?_, rfl⟩
  unfold SdkModels.I256.InRange SdkModels.I256.MIN SdkModels.I256.MAX at hv
  unfold SdkModels.U256.InRange
  omega

private theorem bindOpt_eq_ok_some {α β : Type _} {m : Result (Option α)}
    {k : α → Result (Option β)} {b : β}
    (h : bindOpt m k = ok (some b)) :
    ∃ a, m = ok (some a) ∧ k a = ok (some b) := by
  unfold bindOpt at h
  cases m with
  | ret opt =>
    cases opt with
    | none => simp at h
    | some a => exact ⟨a, rfl, by simpa using h⟩
  | vis _ => simp at h
  | div => simp at h

private theorem from_magnitude_eq_some_iff (mag : Nat) (negative : Bool) (res : Int) :
    from_magnitude mag negative = ok (some res) ↔
      (negative = true ∧ 1 ≤ mag ∧ mag ≤ 2^255 ∧ res = -(mag : Int)) ∨
      (negative = false ∧ mag ≤ 2^255 - 1 ∧ res = (mag : Int)) := by
  unfold from_magnitude
  cases negative
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or]
    by_cases h : mag > 2^255 - 1
    · rw [ite_eq_left h]
      exact ⟨fun hr => by simp at hr, fun ⟨hle, _⟩ => by omega⟩
    · rw [ite_eq_right h]
      exact ⟨fun hr => ⟨by omega, (by simpa using hr.symm)⟩, fun ⟨_, hr⟩ => hr ▸ rfl⟩
  · simp only [↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false]
    by_cases h : mag = 0 ∨ mag > 2^255
    · rw [ite_eq_left h]
      exact ⟨fun hr => by simp at hr, fun ⟨h1, h2, _⟩ => by omega⟩
    · rw [ite_eq_right h]
      exact ⟨fun hr => ⟨by omega, by omega, (by simpa using hr.symm)⟩,
        fun ⟨_, _, hr⟩ => hr ▸ rfl⟩

private theorem decomposed_sound_of_nonzero {x y d res : Int} {mode : Rounding}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hd : 0 < d)
    (hxIn : SdkModels.I256.InRange x)
    (hyIn : SdkModels.I256.InRange y)
    (hdIn : SdkModels.I256.InRange d)
    (h : checked_mul_div_decomposed x y d mode = ok (some res)) :
    IsRounded mode (x * y) d res := by
  unfold checked_mul_div_decomposed at h
  rw [to_magnitude_eq_of_inRange hxIn, bind_ok,
      to_magnitude_eq_of_inRange hyIn, bind_ok,
      to_magnitude_eq_of_inRange hdIn, bind_ok] at h
  obtain ⟨q1, hq1, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨r1, hr1, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨q2, hq2, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨r2, hr2, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨rem_product, hremP, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨q1_q2, hq1q2, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨term1, hterm1, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨term2, hterm2, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨mag1, hmag1, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨term3, hterm3, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨mag2, hmag2, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨term4, hterm4, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨mag0, hmag0, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨rem_rem, hremR, h⟩ := bindOpt_eq_ok_some h
  obtain ⟨mag, hmag, hFrom⟩ := bindOpt_eq_ok_some h
  have hDpos : 0 < d.natAbs := by omega
  have eq_q1 : q1 = x.natAbs / d.natAbs :=
    ((SdkModels.U256.checked_div_eq_some_iff _ _ _).mp hq1).2
  have eq_r1 : r1 = x.natAbs % d.natAbs :=
    ((SdkModels.U256.checked_rem_euclid_eq_some_iff _ _ _).mp hr1).2
  have eq_q2 : q2 = y.natAbs / d.natAbs :=
    ((SdkModels.U256.checked_div_eq_some_iff _ _ _).mp hq2).2
  have eq_r2 : r2 = y.natAbs % d.natAbs :=
    ((SdkModels.U256.checked_rem_euclid_eq_some_iff _ _ _).mp hr2).2
  have eq_remP : rem_product = r1 * r2 :=
    ((SdkModels.U256.checked_mul_eq_some_iff _ _ _).mp hremP).2
  have eq_q1q2 : q1_q2 = q1 * q2 :=
    ((SdkModels.U256.checked_mul_eq_some_iff _ _ _).mp hq1q2).2
  have eq_t1 : term1 = q1_q2 * d.natAbs :=
    ((SdkModels.U256.checked_mul_eq_some_iff _ _ _).mp hterm1).2
  have eq_t2 : term2 = q1 * r2 :=
    ((SdkModels.U256.checked_mul_eq_some_iff _ _ _).mp hterm2).2
  have eq_m1 : mag1 = term1 + term2 :=
    ((SdkModels.U256.checked_add_eq_some_iff _ _ _).mp hmag1).2
  have eq_t3 : term3 = r1 * q2 :=
    ((SdkModels.U256.checked_mul_eq_some_iff _ _ _).mp hterm3).2
  have eq_m2 : mag2 = mag1 + term3 :=
    ((SdkModels.U256.checked_add_eq_some_iff _ _ _).mp hmag2).2
  have eq_t4 : term4 = rem_product / d.natAbs :=
    ((SdkModels.U256.checked_div_eq_some_iff _ _ _).mp hterm4).2
  have eq_m0 : mag0 = mag2 + term4 :=
    ((SdkModels.U256.checked_add_eq_some_iff _ _ _).mp hmag0).2
  have eq_remR : rem_rem = rem_product % d.natAbs :=
    ((SdkModels.U256.checked_rem_euclid_eq_some_iff _ _ _).mp hremR).2
  have hMag0Eq : mag0 = (x.natAbs * y.natAbs) / d.natAbs := by
    have hDecomp := u256_mul_div_decomp (X := x.natAbs) (Y := y.natAbs) hDpos
    dsimp only [] at hDecomp
    rw [hDecomp, eq_m0, eq_m2, eq_m1, eq_t1, eq_q1q2, eq_t2, eq_t3, eq_t4, eq_remP,
        eq_q1, eq_r1, eq_q2, eq_r2]
  have hRemEq : rem_rem = (x.natAbs * y.natAbs) % d.natAbs := by
    rw [u256_mul_mod_decomp, eq_remR, eq_remP, eq_r1, eq_r2]
  have hdNegFalse : decide (d < 0) = false := decide_eq_false (by omega)
  rw [hdNegFalse, Bool.xor_false] at hmag hFrom
  let Nnat : Nat := x.natAbs * y.natAbs
  let Dnat : Nat := d.natAbs
  have hDint : (Dnat : Int) = d := Int.natAbs_of_nonneg (Int.le_of_lt hd)
  have hNatDiv : Dnat * (Nnat / Dnat) + Nnat % Dnat = Nnat := Nat.div_add_mod Nnat Dnat
  have hModLt : Nnat % Dnat < Dnat := Nat.mod_lt Nnat hDpos
  let Q : Int := ((Nnat / Dnat : Nat) : Int)
  let R : Int := ((Nnat % Dnat : Nat) : Int)
  have hMag0Cast : (mag0 : Int) = Q := congrArg Int.ofNat hMag0Eq
  have hRbounds : 0 ≤ R ∧ R < d := by
    dsimp only [R]
    omega
  have hRzeroIff : rem_rem = 0 ↔ R = 0 := by
    rw [hRemEq]
    exact Int.natCast_eq_zero.symm
  have hIntDiv : Q * d + R = (Nnat : Int) := by
    have hcast : ((Dnat * (Nnat / Dnat) + Nnat % Dnat : Nat) : Int) = (Nnat : Int) :=
      congrArg Int.ofNat hNatDiv
    simp only [Int.natCast_add, Int.natCast_mul] at hcast
    rw [hDint, Int.mul_comm d Q] at hcast
    exact hcast
  have hQFloor : IsFloor (Nnat : Int) d Q := by
    unfold IsFloor
    have hadd : (Q + 1) * d = Q * d + d := by rw [Int.add_mul, Int.one_mul]
    omega
  have hQEdiv : (Nnat : Int) / d = Q :=
    isFloor_unique hd (ediv_isFloor (Nnat : Int) hd) hQFloor
  have hFromIff :=
    (from_magnitude_eq_some_iff mag (xor (decide (x < 0)) (decide (y < 0))) res).mp hFrom
  have hSignCases :
      (xor (decide (x < 0)) (decide (y < 0)) = false ∧ x * y = (Nnat : Int)) ∨
      (xor (decide (x < 0)) (decide (y < 0)) = true ∧ x * y = -(Nnat : Int)) := by
    have hAbsMul : (x * y).natAbs = Nnat := Int.natAbs_mul x y
    by_cases hxNeg : x < 0
    · by_cases hyNeg : y < 0
      · left
        have hpos : 0 < x * y := Int.mul_pos_of_neg_of_neg hxNeg hyNeg
        refine ⟨by simp [hxNeg, hyNeg], ?_⟩
        rw [← hAbsMul, Int.natAbs_of_nonneg (Int.le_of_lt hpos)]
      · right
        have hyPos : 0 < y := by omega
        have hneg : x * y < 0 := Int.mul_neg_of_neg_of_pos hxNeg hyPos
        refine ⟨by simp [hxNeg, hyNeg], ?_⟩
        have habs : ((x * y).natAbs : Int) = -(x * y) :=
          Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
        rw [hAbsMul] at habs
        omega
    · have hxPos : 0 < x := by omega
      by_cases hyNeg : y < 0
      · right
        have hneg : x * y < 0 := Int.mul_neg_of_pos_of_neg hxPos hyNeg
        refine ⟨by simp [hxNeg, hyNeg], ?_⟩
        have habs : ((x * y).natAbs : Int) = -(x * y) :=
          Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
        rw [hAbsMul] at habs
        omega
      · left
        have hyPos : 0 < y := by omega
        have hpos : 0 < x * y := Int.mul_pos hxPos hyPos
        refine ⟨by simp [hxNeg, hyNeg], ?_⟩
        rw [← hAbsMul, Int.natAbs_of_nonneg (Int.le_of_lt hpos)]
  rcases hSignCases with ⟨hXorF, hProdPos⟩ | ⟨hXorT, hProdNeg⟩
  · rw [hXorF] at hmag hFromIff
    have hRes : res = (mag : Int) := by
      rcases hFromIff with ⟨hF, _⟩ | ⟨_, _, hR⟩
      · exact False.elim (Bool.false_ne_true hF)
      · exact hR
    rw [hProdPos, hRes]
    cases mode with
    | Truncate =>
      dsimp only [] at hmag
      have hmagEq : mag = mag0 := by simpa using hmag.symm
      rw [hmagEq, hMag0Cast]
      unfold IsRounded IsTruncate
      rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg Nnat), hQEdiv]
    | Floor =>
      simp only [Bool.false_and] at hmag
      have hmagEq : mag = mag0 := by simpa using hmag.symm
      rw [hmagEq, hMag0Cast]
      exact hQFloor
    | Ceil =>
      by_cases hex : rem_rem = 0
      · simp only [hex, decide_true, Bool.not_true, Bool.and_false] at hmag
        have hmagEq : mag = mag0 := by simpa using hmag.symm
        have hR0 : R = 0 := hRzeroIff.mp hex
        rw [hmagEq, hMag0Cast]
        unfold IsRounded IsCeil
        have hsub : (Q - 1) * d = Q * d - d := by rw [Int.sub_mul, Int.one_mul]
        omega
      · simp only [decide_eq_false hex, Bool.not_false, Bool.and_true] at hmag
        have hmagEq : mag = mag0 + 1 := ((SdkModels.U256.checked_add_eq_some_iff _ _ _).mp hmag).2
        have hRpos : R ≠ 0 := fun h0 => hex (hRzeroIff.mpr h0)
        have hCast1 : (mag : Int) = Q + 1 := by
          rw [hmagEq, Int.natCast_add, hMag0Cast]; rfl
        rw [hCast1]
        unfold IsRounded IsCeil
        have hcancel : Q + 1 - 1 = Q := by omega
        rw [hcancel]
        have hadd : (Q + 1) * d = Q * d + d := by rw [Int.add_mul, Int.one_mul]
        omega
  · rw [hXorT] at hmag hFromIff
    have hRes : res = -(mag : Int) := by
      rcases hFromIff with ⟨_, _, _, hR⟩ | ⟨hF, _⟩
      · exact hR
      · exact False.elim (Bool.false_ne_true hF.symm)
    rw [hProdNeg, hRes]
    cases mode with
    | Truncate =>
      dsimp only [] at hmag
      have hmagEq : mag = mag0 := by simpa using hmag.symm
      rw [hmagEq, hMag0Cast]
      unfold IsRounded IsTruncate
      rw [Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg Nnat), hQEdiv]
    | Ceil =>
      simp only [Bool.not_true, Bool.false_and] at hmag
      have hmagEq : mag = mag0 := by simpa using hmag.symm
      rw [hmagEq, hMag0Cast]
      unfold IsRounded IsCeil
      have h1 : (-Q) * d = -(Q * d) := Int.neg_mul Q d
      have h2 : (-Q - 1) * d = -(Q * d) - d := by rw [Int.sub_mul, Int.one_mul, h1]
      omega
    | Floor =>
      by_cases hex : rem_rem = 0
      · simp only [hex, decide_true, Bool.not_true, Bool.and_false] at hmag
        have hmagEq : mag = mag0 := by simpa using hmag.symm
        have hR0 : R = 0 := hRzeroIff.mp hex
        rw [hmagEq, hMag0Cast]
        unfold IsRounded IsFloor
        have h1 : (-Q) * d = -(Q * d) := Int.neg_mul Q d
        have h2 : (-Q + 1) * d = -(Q * d) + d := by rw [Int.add_mul, Int.one_mul, h1]
        omega
      · simp only [decide_eq_false hex, Bool.not_false, Bool.true_and] at hmag
        have hmagEq : mag = mag0 + 1 := ((SdkModels.U256.checked_add_eq_some_iff _ _ _).mp hmag).2
        have hRpos : R ≠ 0 := fun h0 => hex (hRzeroIff.mpr h0)
        have hCast1 : (mag : Int) = Q + 1 := by
          rw [hmagEq, Int.natCast_add, hMag0Cast]; rfl
        rw [hCast1]
        unfold IsRounded IsFloor
        have h1 : (-(Q + 1)) * d = -(Q * d) - d := by
          rw [Int.neg_mul, Int.add_mul, Int.one_mul]; omega
        have h2 : (-(Q + 1) + 1) * d = -(Q * d) := by
          have hc : -(Q + 1) + 1 = -Q := by omega
          rw [hc, Int.neg_mul]
        omega

/-- Full soundness of `I256FixedPoint.mul_div_floor` across both the direct `I256` fast
path and the `U256` remainder-decomposition fallback path. -/
theorem mul_div_floor_spec {x y d r : Int}
    (hd : 0 < d)
    (hxIn : SdkModels.I256.InRange x)
    (hyIn : SdkModels.I256.InRange y)
    (hdIn : SdkModels.I256.InRange d)
    (h : mul_div_floor x y d = ok r) :
    IsFloor (x * y) d r := by
  unfold mul_div_floor at h
  by_cases hFits : SdkModels.I256.InRange (x * y)
  · have hMul : SdkModels.I256.checked_mul x y = ok (some (x * y)) :=
      (SdkModels.I256.checked_mul_eq_some_iff x y (x * y)).mpr ⟨hFits, rfl⟩
    rw [hMul, bind_ok] at h
    dsimp only [] at h
    rw [div_floor_eq_of_inRange_pos hFits hd] at h
    have hr : r = (x * y) / d := by simpa using h.symm
    rw [hr]
    exact ediv_isFloor (x * y) hd
  · have hMul : SdkModels.I256.checked_mul x y = ok none :=
      (SdkModels.I256.checked_mul_eq_none_iff x y).mpr hFits
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at hFits
      exact hFits ⟨by unfold SdkModels.I256.MIN; decide, by unfold SdkModels.I256.MAX; decide⟩
    have hy0 : y ≠ 0 := by
      intro h0; subst h0; simp at hFits
      exact hFits ⟨by unfold SdkModels.I256.MIN; decide, by unfold SdkModels.I256.MAX; decide⟩
    rw [hMul, bind_ok] at h
    dsimp only [] at h
    cases hdec : checked_mul_div_decomposed x y d .Floor with
    | vis _ => rw [hdec] at h; simp at h
    | div => rw [hdec] at h; simp at h
    | ret opt =>
      rw [hdec] at h
      cases opt with
      | none => simp at h
      | some res =>
        have hr : res = r := by simpa using h
        subst hr
        exact decomposed_sound_of_nonzero hx0 hy0 hd hxIn hyIn hdIn hdec

/-- Full soundness of `I256FixedPoint.mul_div_ceil` across both the direct `I256` fast
path and the `U256` remainder-decomposition fallback path. -/
theorem mul_div_ceil_spec {x y d r : Int}
    (hd : 0 < d)
    (hxIn : SdkModels.I256.InRange x)
    (hyIn : SdkModels.I256.InRange y)
    (hdIn : SdkModels.I256.InRange d)
    (h : mul_div_ceil x y d = ok r) :
    IsCeil (x * y) d r := by
  unfold mul_div_ceil at h
  by_cases hFits : SdkModels.I256.InRange (x * y)
  · have hMul : SdkModels.I256.checked_mul x y = ok (some (x * y)) :=
      (SdkModels.I256.checked_mul_eq_some_iff x y (x * y)).mpr ⟨hFits, rfl⟩
    rw [hMul, bind_ok] at h
    dsimp only [] at h
    rw [div_ceil_eq_of_inRange_pos hFits hd] at h
    have hr : r = -((-(x * y)) / d) := by simpa using h.symm
    rw [hr]
    exact ceilDiv_isCeil (x * y) hd
  · have hMul : SdkModels.I256.checked_mul x y = ok none :=
      (SdkModels.I256.checked_mul_eq_none_iff x y).mpr hFits
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at hFits
      exact hFits ⟨by unfold SdkModels.I256.MIN; decide, by unfold SdkModels.I256.MAX; decide⟩
    have hy0 : y ≠ 0 := by
      intro h0; subst h0; simp at hFits
      exact hFits ⟨by unfold SdkModels.I256.MIN; decide, by unfold SdkModels.I256.MAX; decide⟩
    rw [hMul, bind_ok] at h
    dsimp only [] at h
    cases hdec : checked_mul_div_decomposed x y d .Ceil with
    | vis _ => rw [hdec] at h; simp at h
    | div => rw [hdec] at h; simp at h
    | ret opt =>
      rw [hdec] at h
      cases opt with
      | none => simp at h
      | some res =>
        have hr : res = r := by simpa using h
        subst hr
        exact decomposed_sound_of_nonzero hx0 hy0 hd hxIn hyIn hdIn hdec

/-- Full soundness of `I256FixedPoint.mul_div` (truncating) across both the direct `I256`
fast path and the `U256` remainder-decomposition fallback path. -/
theorem mul_div_spec {x y d r : Int}
    (hd : 0 < d)
    (hxIn : SdkModels.I256.InRange x)
    (hyIn : SdkModels.I256.InRange y)
    (hdIn : SdkModels.I256.InRange d)
    (h : mul_div x y d = ok r) :
    IsTruncate (x * y) d r := by
  unfold mul_div at h
  by_cases hFits : SdkModels.I256.InRange (x * y)
  · have hMul : SdkModels.I256.checked_mul x y = ok (some (x * y)) :=
      (SdkModels.I256.checked_mul_eq_some_iff x y (x * y)).mpr ⟨hFits, rfl⟩
    rw [hMul, bind_ok] at h
    dsimp only [] at h
    have hDiv := (SdkModels.I256.div_ok_iff (x * y) d r).mp h
    exact hDiv.2.2
  · have hMul : SdkModels.I256.checked_mul x y = ok none :=
      (SdkModels.I256.checked_mul_eq_none_iff x y).mpr hFits
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at hFits
      exact hFits ⟨by unfold SdkModels.I256.MIN; decide, by unfold SdkModels.I256.MAX; decide⟩
    have hy0 : y ≠ 0 := by
      intro h0; subst h0; simp at hFits
      exact hFits ⟨by unfold SdkModels.I256.MIN; decide, by unfold SdkModels.I256.MAX; decide⟩
    rw [hMul, bind_ok] at h
    dsimp only [] at h
    cases hdec : checked_mul_div_decomposed x y d .Truncate with
    | vis _ => rw [hdec] at h; simp at h
    | div => rw [hdec] at h; simp at h
    | ret opt =>
      rw [hdec] at h
      cases opt with
      | none => simp at h
      | some res =>
        have hr : res = r := by simpa using h
        subst hr
        exact decomposed_sound_of_nonzero hx0 hy0 hd hxIn hyIn hdIn hdec

end I256FixedPoint

/-! ## 4. OpenZeppelin Stellar `0.8.0` `i128_fixed_point` (`I128FixedPoint`) -/

namespace I128FixedPoint

/-- Checked `i128` multiplication (`i128::checked_mul`). -/
def i128_checked_mul (x y : Std.I128) : Option Std.I128 :=
  IScalar.tryMkOpt .I128 (x.val * y.val)

/-- Checked `i128` division (`i128::checked_div`). -/
def i128_checked_div (r z : Std.I128) : Option Std.I128 :=
  if z.val = 0 then none else IScalar.tryMkOpt .I128 (Int.tdiv r.val z.val)

/-- Checked `i128` Euclidean remainder (`i128::checked_rem_euclid`). -/
def i128_checked_rem_euclid (r z : Std.I128) : Option Std.I128 :=
  if z.val = 0 ∨ (r.val = -2^127 ∧ z.val = -1) then none
  else IScalar.tryMkOpt .I128 (Int.emod r.val z.val)

/-- Trapping `i128` division (`r / z`). -/
def i128_div (r z : Std.I128) : Result Std.I128 :=
  if z.val = 0 then fail .divisionByZero else IScalar.tryMk .I128 (Int.tdiv r.val z.val)

/-- Trapping `i128` Euclidean remainder (`r.rem_euclid(z)`). -/
def i128_rem_euclid (r z : Std.I128) : Result Std.I128 :=
  if z.val = 0 then fail .divisionByZero
  else if r.val = -2^127 ∧ z.val = -1 then fail .integerOverflow
  else IScalar.tryMk .I128 (Int.emod r.val z.val)

/-- Checked `floor(r / z)` on `Std.I128` (`i128_fixed_point::checked_div_floor`). -/
def checked_div_floor (r z : Std.I128) : Option Std.I128 :=
  if (r.val < 0 && z.val > 0) || (r.val > 0 && z.val < 0) then
    match i128_checked_rem_euclid r z, i128_checked_div r z with
    | some remainder, some quotient =>
      IScalar.tryMkOpt .I128 (quotient.val - (if remainder.val > 0 then 1 else 0))
    | _, _ => none
  else
    i128_checked_div r z

/-- Panicking `floor(r / z)` on `Std.I128` (`i128_fixed_point::div_floor`). -/
def div_floor (r z : Std.I128) : Result Std.I128 := do
  if (r.val < 0 && z.val > 0) || (r.val > 0 && z.val < 0) then
    let remainder ← i128_rem_euclid r z
    let quotient ← i128_div r z
    IScalar.tryMk .I128 (quotient.val - (if remainder.val > 0 then 1 else 0))
  else
    i128_div r z

/-- Checked `ceil(r / z)` on `Std.I128` (`i128_fixed_point::checked_div_ceil`). -/
def checked_div_ceil (r z : Std.I128) : Option Std.I128 :=
  if (r.val ≤ 0 && z.val > 0) || (r.val ≥ 0 && z.val < 0) then
    i128_checked_div r z
  else
    match i128_checked_rem_euclid r z, i128_checked_div r z with
    | some remainder, some quotient =>
      IScalar.tryMkOpt .I128 (quotient.val + (if remainder.val > 0 then 1 else 0))
    | _, _ => none

/-- Panicking `ceil(r / z)` on `Std.I128` (`i128_fixed_point::div_ceil`). -/
def div_ceil (r z : Std.I128) : Result Std.I128 := do
  if (r.val ≤ 0 && z.val > 0) || (r.val ≥ 0 && z.val < 0) then
    i128_div r z
  else
    let remainder ← i128_rem_euclid r z
    let quotient ← i128_div r z
    IScalar.tryMk .I128 (quotient.val + (if remainder.val > 0 then 1 else 0))

/-- `i128_fixed_point::checked_mul_div_floor`: scales transparently to `I256` on
intermediate overflow. -/
def checked_mul_div_floor {Env : Type _} (e : Env) (x y denominator : Std.I128) :
    Result (Option Std.I128) := do
  match i128_checked_mul x y with
  | some r => ok (checked_div_floor r denominator)
  | none =>
    let x_i256 ← SdkModels.I256.from_i128 e x
    let y_i256 ← SdkModels.I256.from_i128 e y
    let z_i256 ← SdkModels.I256.from_i128 e denominator
    let resOpt ← I256FixedPoint.checked_mul_div_floor x_i256 y_i256 z_i256
    match resOpt with
    | some res => SdkModels.I256.to_i128 res
    | none => ok none

/-- `i128_fixed_point::checked_mul_div_ceil`: scales transparently to `I256` on
intermediate overflow. -/
def checked_mul_div_ceil {Env : Type _} (e : Env) (x y denominator : Std.I128) :
    Result (Option Std.I128) := do
  match i128_checked_mul x y with
  | some r => ok (checked_div_ceil r denominator)
  | none =>
    let x_i256 ← SdkModels.I256.from_i128 e x
    let y_i256 ← SdkModels.I256.from_i128 e y
    let z_i256 ← SdkModels.I256.from_i128 e denominator
    let resOpt ← I256FixedPoint.checked_mul_div_ceil x_i256 y_i256 z_i256
    match resOpt with
    | some res => SdkModels.I256.to_i128 res
    | none => ok none

/-- `i128_fixed_point::checked_mul_div`: truncated toward zero with `I256` scaling. -/
def checked_mul_div {Env : Type _} (e : Env) (x y denominator : Std.I128) :
    Result (Option Std.I128) := do
  match i128_checked_mul x y with
  | some r => ok (i128_checked_div r denominator)
  | none =>
    let x_i256 ← SdkModels.I256.from_i128 e x
    let y_i256 ← SdkModels.I256.from_i128 e y
    let z_i256 ← SdkModels.I256.from_i128 e denominator
    let resOpt ← I256FixedPoint.checked_mul_div x_i256 y_i256 z_i256
    match resOpt with
    | some res => SdkModels.I256.to_i128 res
    | none => ok none

/-- `i128_fixed_point::checked_mul_div_with_rounding`. -/
def checked_mul_div_with_rounding {Env : Type _}
    (e : Env) (x y denominator : Std.I128) (rounding : Rounding) :
    Result (Option Std.I128) :=
  match rounding with
  | .Floor => checked_mul_div_floor e x y denominator
  | .Ceil => checked_mul_div_ceil e x y denominator
  | .Truncate => checked_mul_div e x y denominator

/-- `i128_fixed_point::mul_div_floor`: panics only when `denominator == 0` or the final
floor quotient overflows `i128`. -/
def mul_div_floor {Env : Type _} (e : Env) (x y denominator : Std.I128) :
    Result Std.I128 := do
  match i128_checked_mul x y with
  | some r => div_floor r denominator
  | none =>
    let x_i256 ← SdkModels.I256.from_i128 e x
    let y_i256 ← SdkModels.I256.from_i128 e y
    let z_i256 ← SdkModels.I256.from_i128 e denominator
    let res ← I256FixedPoint.mul_div_floor x_i256 y_i256 z_i256
    let outOpt ← SdkModels.I256.to_i128 res
    match outOpt with
    | some out => ok out
    | none => fail .panic

/-- `i128_fixed_point::mul_div_ceil`: panics only when `denominator == 0` or the final
ceiling quotient overflows `i128`. -/
def mul_div_ceil {Env : Type _} (e : Env) (x y denominator : Std.I128) :
    Result Std.I128 := do
  match i128_checked_mul x y with
  | some r => div_ceil r denominator
  | none =>
    let x_i256 ← SdkModels.I256.from_i128 e x
    let y_i256 ← SdkModels.I256.from_i128 e y
    let z_i256 ← SdkModels.I256.from_i128 e denominator
    let res ← I256FixedPoint.mul_div_ceil x_i256 y_i256 z_i256
    let outOpt ← SdkModels.I256.to_i128 res
    match outOpt with
    | some out => ok out
    | none => fail .panic

/-- `i128_fixed_point::mul_div`: truncated toward zero with `I256` phantom-overflow
handling. -/
def mul_div {Env : Type _} (e : Env) (x y denominator : Std.I128) :
    Result Std.I128 := do
  match i128_checked_mul x y with
  | some r => i128_div r denominator
  | none =>
    let x_i256 ← SdkModels.I256.from_i128 e x
    let y_i256 ← SdkModels.I256.from_i128 e y
    let z_i256 ← SdkModels.I256.from_i128 e denominator
    let res ← I256FixedPoint.mul_div x_i256 y_i256 z_i256
    let outOpt ← SdkModels.I256.to_i128 res
    match outOpt with
    | some out => ok out
    | none => fail .panic

/-- `i128_fixed_point::mul_div_with_rounding`. -/
def mul_div_with_rounding {Env : Type _}
    (e : Env) (x y denominator : Std.I128) (rounding : Rounding) :
    Result Std.I128 :=
  match rounding with
  | .Floor => mul_div_floor e x y denominator
  | .Ceil => mul_div_ceil e x y denominator
  | .Truncate => mul_div e x y denominator

/-! ### `I128FixedPoint` Specification & Phantom-Overflow Transparency Theorems -/

private theorem tryMkOpt_i128_some_of_bounds {v : Int}
    (hlo : -2^127 ≤ v) (hhi : v < 2^127) :
    ∃ z : Std.I128, IScalar.tryMkOpt .I128 v = some z ∧ z.val = v := by
  have hspec := IScalar.tryMkOpt_eq .I128 v
  cases hopt : IScalar.tryMkOpt .I128 v with
  | none =>
    rw [hopt] at hspec
    exfalso
    apply hspec
    dsimp only [IScalar.inBounds, IScalarTy.numBits]
    omega
  | some z =>
    rw [hopt] at hspec
    exact ⟨z, rfl, hspec.1⟩

private theorem tryMkOpt_i128_val_of_some {v : Int} {z : Std.I128}
    (h : IScalar.tryMkOpt .I128 v = some z) :
    z.val = v := by
  have hspec := IScalar.tryMkOpt_eq .I128 v
  rw [h] at hspec
  exact hspec.1

private theorem tryMk_i128_eq_ok_iff {v : Int} {z : Std.I128} :
    IScalar.tryMk .I128 v = ok z ↔ IScalar.tryMkOpt .I128 v = some z := by
  unfold IScalar.tryMk
  cases IScalar.tryMkOpt .I128 v <;> simp [Result.ofOption]

private theorem i128_tdiv_bounds_of_pos (r z : Std.I128) (hz : 0 < z.val) :
    -2^127 ≤ Int.tdiv r.val z.val ∧ Int.tdiv r.val z.val < 2^127 := by
  have hr := r.hBounds
  dsimp only [IScalarTy.numBits] at hr
  by_cases hr0 : 0 ≤ r.val
  · rw [Int.tdiv_eq_ediv_of_nonneg hr0]
    have hlo : 0 ≤ r.val / z.val := Int.ediv_nonneg hr0 (Int.le_of_lt hz)
    have hhi : r.val / z.val ≤ r.val := Int.ediv_le_self z.val hr0
    omega
  · by_cases hz1 : z.val = 1
    · rw [hz1, Int.tdiv_one]; omega
    · have hz2 : 2 ≤ z.val := by omega
      have hneg : Int.tdiv (-(-r.val)) z.val = -Int.tdiv (-r.val) z.val :=
        Int.neg_tdiv (-r.val) z.val
      rw [Int.neg_neg] at hneg
      rw [hneg, Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -r.val)]
      have hlo : 0 ≤ (-r.val) / z.val := Int.ediv_nonneg (by omega) (Int.le_of_lt hz)
      have hf := ediv_isFloor (-r.val) hz
      unfold IsFloor at hf
      have hhi : (-r.val) / z.val ≤ 2^126 := by
        by_cases h : (-r.val) / z.val ≤ 2^126
        · exact h
        · have hmul : ((-r.val) / z.val) * 2 ≤ ((-r.val) / z.val) * z.val :=
            Int.mul_le_mul_of_nonneg_left hz2 hlo
          omega
      omega

private theorem i128_emod_bounds_of_pos (r z : Std.I128) (hz : 0 < z.val) :
    -2^127 ≤ Int.emod r.val z.val ∧ Int.emod r.val z.val < 2^127 := by
  have hzB := z.hBounds
  dsimp only [IScalarTy.numBits] at hzB
  have hlo : 0 ≤ r.val % z.val := Int.emod_nonneg r.val (Int.ne_of_gt hz)
  have hhi : r.val % z.val < z.val := Int.emod_lt_of_pos r.val hz
  change -2^127 ≤ r.val % z.val ∧ r.val % z.val < 2^127
  omega

private theorem i128_ediv_bounds_of_pos (r z : Std.I128) (hz : 0 < z.val) :
    -2^127 ≤ r.val / z.val ∧ r.val / z.val < 2^127 := by
  have hr := r.hBounds
  dsimp only [IScalarTy.numBits] at hr
  by_cases hz1 : z.val = 1
  · rw [hz1, Int.ediv_one]; omega
  · have hz2 : 2 ≤ z.val := by omega
    have hf := ediv_isFloor r.val hz
    unfold IsFloor at hf
    have hlo : -2^127 ≤ r.val / z.val := by
      by_cases h : -2^127 ≤ r.val / z.val
      · exact h
      · have hneg : 0 ≤ -(r.val / z.val + 1) := by omega
        have hmul : (-(r.val / z.val + 1)) * 2 ≤ (-(r.val / z.val + 1)) * z.val :=
          Int.mul_le_mul_of_nonneg_left hz2 hneg
        have heq : (-(r.val / z.val + 1)) * z.val = -((r.val / z.val + 1) * z.val) :=
          Int.neg_mul _ _
        omega
    have hhi : r.val / z.val < 2^127 := by
      by_cases h : r.val / z.val < 2^127
      · exact h
      · have hpos : 0 ≤ r.val / z.val := by omega
        have hmul : (r.val / z.val) * 2 ≤ (r.val / z.val) * z.val :=
          Int.mul_le_mul_of_nonneg_left hz2 hpos
        omega
    exact ⟨hlo, hhi⟩

private theorem i128_ceilDiv_bounds_of_pos (r z : Std.I128) (hz : 0 < z.val) :
    -2^127 ≤ -((-r.val) / z.val) ∧ -((-r.val) / z.val) < 2^127 := by
  have hr := r.hBounds
  dsimp only [IScalarTy.numBits] at hr
  by_cases hz1 : z.val = 1
  · rw [hz1]; simp; omega
  · have hz2 : 2 ≤ z.val := by omega
    have hc := ceilDiv_isCeil r.val hz
    unfold IsCeil at hc
    let q := -((-r.val) / z.val)
    change -2^127 ≤ q ∧ q < 2^127
    have hlo : -2^127 ≤ q := by
      by_cases h : -2^127 ≤ q
      · exact h
      · have hneg : 0 ≤ -q := by omega
        have hmul : (-q) * 2 ≤ (-q) * z.val := Int.mul_le_mul_of_nonneg_left hz2 hneg
        have heq : (-q) * z.val = -(q * z.val) := Int.neg_mul q z.val
        have hc2 : r.val ≤ q * z.val := hc.2
        omega
    have hhi : q < 2^127 := by
      by_cases h : q < 2^127
      · exact h
      · have hpos : 0 ≤ q - 1 := by omega
        have hmul : (q - 1) * 2 ≤ (q - 1) * z.val := Int.mul_le_mul_of_nonneg_left hz2 hpos
        have hc1 : (q - 1) * z.val < r.val := hc.1
        omega
    exact ⟨hlo, hhi⟩

private theorem fast_div_floor_eq (r z : Std.I128) (hz : 0 < z.val) :
    ∃ q : Std.I128,
      checked_div_floor r z = some q ∧
      div_floor r z = ok q ∧
      q.val = r.val / z.val := by
  have htB := i128_tdiv_bounds_of_pos r z hz
  have hmB := i128_emod_bounds_of_pos r z hz
  have heB := i128_ediv_bounds_of_pos r z hz
  obtain ⟨qt, hqtOpt, hqtVal⟩ := tryMkOpt_i128_some_of_bounds htB.1 htB.2
  obtain ⟨rm, hrmOpt, hrmVal⟩ := tryMkOpt_i128_some_of_bounds hmB.1 hmB.2
  obtain ⟨qe, hqeOpt, hqeVal⟩ := tryMkOpt_i128_some_of_bounds heB.1 heB.2
  have hzNe : z.val ≠ 0 := Int.ne_of_gt hz
  have hNoOv : ¬ (z.val = 0 ∨ (r.val = -2^127 ∧ z.val = -1)) := by omega
  have hNoOv2 : ¬ (r.val = -2^127 ∧ z.val = -1) := by omega
  have hChkDiv : i128_checked_div r z = some qt := by
    unfold i128_checked_div; rw [ite_eq_right hzNe, hqtOpt]
  have hChkRem : i128_checked_rem_euclid r z = some rm := by
    unfold i128_checked_rem_euclid; rw [ite_eq_right hNoOv, hrmOpt]
  have hDiv : i128_div r z = ok qt := by
    unfold i128_div; rw [ite_eq_right hzNe]; exact tryMk_i128_eq_ok_iff.mpr hqtOpt
  have hRem : i128_rem_euclid r z = ok rm := by
    unfold i128_rem_euclid; rw [ite_eq_right hzNe, ite_eq_right hNoOv2]
    exact tryMk_i128_eq_ok_iff.mpr hrmOpt
  have hAdj := tdiv_floor_adjust_eq_ediv r.val hz
  refine ⟨qe, ?_, ?_, hqeVal⟩
  · unfold checked_div_floor
    by_cases hcond : ((r.val < 0 && z.val > 0) || (r.val > 0 && z.val < 0)) = true
    · rw [hcond] at hAdj ⊢
      simp only [↓reduceIte] at hAdj ⊢
      rw [hChkRem, hChkDiv]
      dsimp only []
      rw [hqtVal, hrmVal, hAdj, hqeOpt]
    · have hcondF : ((r.val < 0 && z.val > 0) || (r.val > 0 && z.val < 0)) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hcondF] at hAdj ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hAdj ⊢
      rw [hChkDiv]
      congr 1
      exact IScalar.eq_of_val_eq (by omega)
  · unfold div_floor
    by_cases hcond : ((r.val < 0 && z.val > 0) || (r.val > 0 && z.val < 0)) = true
    · rw [hcond] at hAdj ⊢
      simp only [↓reduceIte] at hAdj ⊢
      rw [hRem, bind_ok, hDiv, bind_ok, hqtVal, hrmVal, hAdj]
      exact tryMk_i128_eq_ok_iff.mpr hqeOpt
    · have hcondF : ((r.val < 0 && z.val > 0) || (r.val > 0 && z.val < 0)) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hcondF] at hAdj ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hAdj ⊢
      rw [hDiv]
      congr 1
      exact IScalar.eq_of_val_eq (by omega)

private theorem fast_div_ceil_eq (r z : Std.I128) (hz : 0 < z.val) :
    ∃ q : Std.I128,
      checked_div_ceil r z = some q ∧
      div_ceil r z = ok q ∧
      q.val = -((-r.val) / z.val) := by
  have htB := i128_tdiv_bounds_of_pos r z hz
  have hmB := i128_emod_bounds_of_pos r z hz
  have hcB := i128_ceilDiv_bounds_of_pos r z hz
  obtain ⟨qt, hqtOpt, hqtVal⟩ := tryMkOpt_i128_some_of_bounds htB.1 htB.2
  obtain ⟨rm, hrmOpt, hrmVal⟩ := tryMkOpt_i128_some_of_bounds hmB.1 hmB.2
  obtain ⟨qc, hqcOpt, hqcVal⟩ := tryMkOpt_i128_some_of_bounds hcB.1 hcB.2
  have hzNe : z.val ≠ 0 := Int.ne_of_gt hz
  have hNoOv : ¬ (z.val = 0 ∨ (r.val = -2^127 ∧ z.val = -1)) := by omega
  have hNoOv2 : ¬ (r.val = -2^127 ∧ z.val = -1) := by omega
  have hChkDiv : i128_checked_div r z = some qt := by
    unfold i128_checked_div; rw [ite_eq_right hzNe, hqtOpt]
  have hChkRem : i128_checked_rem_euclid r z = some rm := by
    unfold i128_checked_rem_euclid; rw [ite_eq_right hNoOv, hrmOpt]
  have hDiv : i128_div r z = ok qt := by
    unfold i128_div; rw [ite_eq_right hzNe]; exact tryMk_i128_eq_ok_iff.mpr hqtOpt
  have hRem : i128_rem_euclid r z = ok rm := by
    unfold i128_rem_euclid; rw [ite_eq_right hzNe, ite_eq_right hNoOv2]
    exact tryMk_i128_eq_ok_iff.mpr hrmOpt
  have hAdj := tdiv_ceil_adjust_eq_ceilDiv r.val hz
  refine ⟨qc, ?_, ?_, hqcVal⟩
  · unfold checked_div_ceil
    by_cases hcond : ((r.val ≤ 0 && z.val > 0) || (r.val ≥ 0 && z.val < 0)) = true
    · rw [hcond] at hAdj ⊢
      simp only [↓reduceIte] at hAdj ⊢
      rw [hChkDiv]
      congr 1
      exact IScalar.eq_of_val_eq (by omega)
    · have hcondF : ((r.val ≤ 0 && z.val > 0) || (r.val ≥ 0 && z.val < 0)) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hcondF] at hAdj ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hAdj ⊢
      rw [hChkRem, hChkDiv]
      dsimp only []
      rw [hqtVal, hrmVal, hAdj, hqcOpt]
  · unfold div_ceil
    by_cases hcond : ((r.val ≤ 0 && z.val > 0) || (r.val ≥ 0 && z.val < 0)) = true
    · rw [hcond] at hAdj ⊢
      simp only [↓reduceIte] at hAdj ⊢
      rw [hDiv]
      congr 1
      exact IScalar.eq_of_val_eq (by omega)
    · have hcondF : ((r.val ≤ 0 && z.val > 0) || (r.val ≥ 0 && z.val < 0)) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hcondF] at hAdj ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hAdj ⊢
      rw [hRem, bind_ok, hDiv, bind_ok, hqtVal, hrmVal, hAdj]
      exact tryMk_i128_eq_ok_iff.mpr hqcOpt

/-- Master characterization of `checked_mul_div_floor`: for `0 < d.val`, across BOTH
the `i128` fast path and the `I256` phantom-overflow fallback path, the result is
`ok (IScalar.tryMkOpt .I128 ((x.val * y.val) / d.val))`. -/
theorem checked_mul_div_floor_eq_tryMkOpt {Env : Type _} (e : Env) (x y d : Std.I128)
    (hd : 0 < d.val) :
    checked_mul_div_floor e x y d =
      ok (IScalar.tryMkOpt .I128 ((x.val * y.val) / d.val)) := by
  unfold checked_mul_div_floor
  cases hmul : i128_checked_mul x y with
  | some r =>
    dsimp only []
    have hrVal : r.val = x.val * y.val := tryMkOpt_i128_val_of_some hmul
    obtain ⟨q, hqChk, _, hqVal⟩ := fast_div_floor_eq r d hd
    rw [hqChk, ← hrVal, ← hqVal]
    obtain ⟨q', hq'Opt, hq'Val⟩ :=
      tryMkOpt_i128_some_of_bounds (v := q.val)
        (by have hb := q.hBounds; dsimp only [IScalarTy.numBits] at hb; omega)
        (by have hb := q.hBounds; dsimp only [IScalarTy.numBits] at hb; omega)
    rw [hq'Opt]
    congr 2
    exact IScalar.eq_of_val_eq hq'Val.symm
  | none =>
    dsimp only []
    have hFits : SdkModels.I256.InRange (x.val * y.val) := SdkModels.I256.i128_mul_fits_i256 x y
    have hMul256 : SdkModels.I256.checked_mul x.val y.val = ok (some (x.val * y.val)) :=
      (SdkModels.I256.checked_mul_eq_some_iff _ _ _).mpr ⟨hFits, rfl⟩
    simp only [SdkModels.I256.from_i128, bind_ok, I256FixedPoint.checked_mul_div_floor]
    rw [hMul256, bind_ok]
    dsimp only []
    rw [I256FixedPoint.checked_div_floor_eq_of_inRange_pos hFits hd, bind_ok]
    rfl

/-- Master characterization of `checked_mul_div_ceil`: for `0 < d.val`, across BOTH
the `i128` fast path and the `I256` phantom-overflow fallback path, the result is
`ok (IScalar.tryMkOpt .I128 (-((-(x.val * y.val)) / d.val)))`. -/
theorem checked_mul_div_ceil_eq_tryMkOpt {Env : Type _} (e : Env) (x y d : Std.I128)
    (hd : 0 < d.val) :
    checked_mul_div_ceil e x y d =
      ok (IScalar.tryMkOpt .I128 (-((-(x.val * y.val)) / d.val))) := by
  unfold checked_mul_div_ceil
  cases hmul : i128_checked_mul x y with
  | some r =>
    dsimp only []
    have hrVal : r.val = x.val * y.val := tryMkOpt_i128_val_of_some hmul
    obtain ⟨q, hqChk, _, hqVal⟩ := fast_div_ceil_eq r d hd
    rw [hqChk, ← hrVal, ← hqVal]
    obtain ⟨q', hq'Opt, hq'Val⟩ :=
      tryMkOpt_i128_some_of_bounds (v := q.val)
        (by have hb := q.hBounds; dsimp only [IScalarTy.numBits] at hb; omega)
        (by have hb := q.hBounds; dsimp only [IScalarTy.numBits] at hb; omega)
    rw [hq'Opt]
    congr 2
    exact IScalar.eq_of_val_eq hq'Val.symm
  | none =>
    dsimp only []
    have hFits : SdkModels.I256.InRange (x.val * y.val) := SdkModels.I256.i128_mul_fits_i256 x y
    have hMul256 : SdkModels.I256.checked_mul x.val y.val = ok (some (x.val * y.val)) :=
      (SdkModels.I256.checked_mul_eq_some_iff _ _ _).mpr ⟨hFits, rfl⟩
    simp only [SdkModels.I256.from_i128, bind_ok, I256FixedPoint.checked_mul_div_ceil]
    rw [hMul256, bind_ok]
    dsimp only []
    rw [I256FixedPoint.checked_div_ceil_eq_of_inRange_pos hFits hd, bind_ok]
    rfl

/-- Master characterization of `checked_mul_div` (truncating): for `0 < d.val`, the result is
`ok (IScalar.tryMkOpt .I128 (Int.tdiv (x.val * y.val) d.val))`. -/
theorem checked_mul_div_eq_tryMkOpt {Env : Type _} (e : Env) (x y d : Std.I128)
    (hd : 0 < d.val) :
    checked_mul_div e x y d =
      ok (IScalar.tryMkOpt .I128 (Int.tdiv (x.val * y.val) d.val)) := by
  unfold checked_mul_div
  have hdNe : d.val ≠ 0 := Int.ne_of_gt hd
  cases hmul : i128_checked_mul x y with
  | some r =>
    dsimp only []
    have hrVal : r.val = x.val * y.val := tryMkOpt_i128_val_of_some hmul
    unfold i128_checked_div
    rw [ite_eq_right hdNe, hrVal]
  | none =>
    dsimp only []
    have hFits : SdkModels.I256.InRange (x.val * y.val) := SdkModels.I256.i128_mul_fits_i256 x y
    have htIn : SdkModels.I256.InRange (Int.tdiv (x.val * y.val) d.val) :=
      I256FixedPoint.tdiv_inRange_of_inRange_pos hFits hd
    have hMul256 : SdkModels.I256.checked_mul x.val y.val = ok (some (x.val * y.val)) :=
      (SdkModels.I256.checked_mul_eq_some_iff _ _ _).mpr ⟨hFits, rfl⟩
    have hDiv256 :
        SdkModels.I256.checked_div (x.val * y.val) d.val =
          ok (some (Int.tdiv (x.val * y.val) d.val)) :=
      (SdkModels.I256.checked_div_eq_some_iff _ _ _).mpr ⟨hdNe, htIn, rfl⟩
    simp only [SdkModels.I256.from_i128, bind_ok, I256FixedPoint.checked_mul_div]
    rw [hMul256, bind_ok]
    dsimp only []
    rw [hDiv256, bind_ok]
    rfl

private theorem mul_div_floor_eq_of_tryMkOpt {Env : Type _} (e : Env) (x y d : Std.I128)
    (hd : 0 < d.val) :
    mul_div_floor e x y d =
      match IScalar.tryMkOpt .I128 ((x.val * y.val) / d.val) with
      | some out => ok out
      | none => fail .panic := by
  unfold mul_div_floor
  cases hmul : i128_checked_mul x y with
  | some r =>
    dsimp only []
    have hrVal : r.val = x.val * y.val := tryMkOpt_i128_val_of_some hmul
    obtain ⟨q, _, hqDiv, hqVal⟩ := fast_div_floor_eq r d hd
    rw [hqDiv, ← hrVal, ← hqVal]
    obtain ⟨q', hq'Opt, hq'Val⟩ :=
      tryMkOpt_i128_some_of_bounds (v := q.val)
        (by have hb := q.hBounds; dsimp only [IScalarTy.numBits] at hb; omega)
        (by have hb := q.hBounds; dsimp only [IScalarTy.numBits] at hb; omega)
    rw [hq'Opt]
    congr 1
    exact IScalar.eq_of_val_eq hq'Val.symm
  | none =>
    dsimp only []
    have hFits : SdkModels.I256.InRange (x.val * y.val) := SdkModels.I256.i128_mul_fits_i256 x y
    have hMul256 : SdkModels.I256.checked_mul x.val y.val = ok (some (x.val * y.val)) :=
      (SdkModels.I256.checked_mul_eq_some_iff _ _ _).mpr ⟨hFits, rfl⟩
    simp only [SdkModels.I256.from_i128, bind_ok, I256FixedPoint.mul_div_floor]
    rw [hMul256, bind_ok]
    dsimp only []
    rw [I256FixedPoint.div_floor_eq_of_inRange_pos hFits hd, bind_ok]
    simp only [SdkModels.I256.to_i128, bind_ok]
    rfl

private theorem mul_div_ceil_eq_of_tryMkOpt {Env : Type _} (e : Env) (x y d : Std.I128)
    (hd : 0 < d.val) :
    mul_div_ceil e x y d =
      match IScalar.tryMkOpt .I128 (-((-(x.val * y.val)) / d.val)) with
      | some out => ok out
      | none => fail .panic := by
  unfold mul_div_ceil
  cases hmul : i128_checked_mul x y with
  | some r =>
    dsimp only []
    have hrVal : r.val = x.val * y.val := tryMkOpt_i128_val_of_some hmul
    obtain ⟨q, _, hqDiv, hqVal⟩ := fast_div_ceil_eq r d hd
    rw [hqDiv, ← hrVal, ← hqVal]
    obtain ⟨q', hq'Opt, hq'Val⟩ :=
      tryMkOpt_i128_some_of_bounds (v := q.val)
        (by have hb := q.hBounds; dsimp only [IScalarTy.numBits] at hb; omega)
        (by have hb := q.hBounds; dsimp only [IScalarTy.numBits] at hb; omega)
    rw [hq'Opt]
    congr 1
    exact IScalar.eq_of_val_eq hq'Val.symm
  | none =>
    dsimp only []
    have hFits : SdkModels.I256.InRange (x.val * y.val) := SdkModels.I256.i128_mul_fits_i256 x y
    have hMul256 : SdkModels.I256.checked_mul x.val y.val = ok (some (x.val * y.val)) :=
      (SdkModels.I256.checked_mul_eq_some_iff _ _ _).mpr ⟨hFits, rfl⟩
    simp only [SdkModels.I256.from_i128, bind_ok, I256FixedPoint.mul_div_ceil]
    rw [hMul256, bind_ok]
    dsimp only []
    rw [I256FixedPoint.div_ceil_eq_of_inRange_pos hFits hd, bind_ok]
    simp only [SdkModels.I256.to_i128, bind_ok]
    rfl

/-- `I128FixedPoint.mul_div_floor` soundness specification: whenever `0 < d.val` and
`mul_div_floor e x y d = ok r`, `r` is the exact floor quotient (`IsFloor (x.val * y.val) d.val r.val`). -/
theorem mul_div_floor_spec {Env : Type _} {e : Env} {x y d r : Std.I128}
    (hd : 0 < d.val) (h : mul_div_floor e x y d = ok r) :
    IsFloor (x.val * y.val) d.val r.val := by
  rw [mul_div_floor_eq_of_tryMkOpt e x y d hd] at h
  cases hopt : IScalar.tryMkOpt .I128 ((x.val * y.val) / d.val) with
  | none => rw [hopt] at h; simp at h
  | some out =>
    rw [hopt] at h
    have houtEq : out = r := by simpa using h
    subst houtEq
    have hval : out.val = (x.val * y.val) / d.val := tryMkOpt_i128_val_of_some hopt
    rw [hval]
    exact ediv_isFloor (x.val * y.val) hd

/-- `I128FixedPoint.mul_div_ceil` soundness specification: whenever `0 < d.val` and
`mul_div_ceil e x y d = ok r`, `r` is the exact ceiling quotient (`IsCeil (x.val * y.val) d.val r.val`). -/
theorem mul_div_ceil_spec {Env : Type _} {e : Env} {x y d r : Std.I128}
    (hd : 0 < d.val) (h : mul_div_ceil e x y d = ok r) :
    IsCeil (x.val * y.val) d.val r.val := by
  rw [mul_div_ceil_eq_of_tryMkOpt e x y d hd] at h
  cases hopt : IScalar.tryMkOpt .I128 (-((-(x.val * y.val)) / d.val)) with
  | none => rw [hopt] at h; simp at h
  | some out =>
    rw [hopt] at h
    have houtEq : out = r := by simpa using h
    subst houtEq
    have hval : out.val = -((-(x.val * y.val)) / d.val) := tryMkOpt_i128_val_of_some hopt
    rw [hval]
    exact ceilDiv_isCeil (x.val * y.val) hd

/-- `I128FixedPoint.mul_div` (truncating) soundness specification: whenever `0 < d.val`
and `mul_div e x y d = ok r`, `IsTruncate (x.val * y.val) d.val r.val`. -/
theorem mul_div_spec {Env : Type _} {e : Env} {x y d r : Std.I128}
    (hd : 0 < d.val) (h : mul_div e x y d = ok r) :
    IsTruncate (x.val * y.val) d.val r.val := by
  unfold mul_div at h
  have hdNe : d.val ≠ 0 := Int.ne_of_gt hd
  cases hmul : i128_checked_mul x y with
  | some prod =>
    rw [hmul] at h
    dsimp only [] at h
    have hprodVal : prod.val = x.val * y.val := tryMkOpt_i128_val_of_some hmul
    unfold i128_div at h
    rw [ite_eq_right hdNe] at h
    have hopt := tryMk_i128_eq_ok_iff.mp h
    have hrVal := tryMkOpt_i128_val_of_some hopt
    unfold IsTruncate
    rwa [hprodVal] at hrVal
  | none =>
    rw [hmul] at h
    dsimp only [] at h
    have hFits : SdkModels.I256.InRange (x.val * y.val) := SdkModels.I256.i128_mul_fits_i256 x y
    have htIn : SdkModels.I256.InRange (Int.tdiv (x.val * y.val) d.val) :=
      I256FixedPoint.tdiv_inRange_of_inRange_pos hFits hd
    have hMul256 : SdkModels.I256.checked_mul x.val y.val = ok (some (x.val * y.val)) :=
      (SdkModels.I256.checked_mul_eq_some_iff _ _ _).mpr ⟨hFits, rfl⟩
    have hDiv256 :
        SdkModels.I256.div (x.val * y.val) d.val = ok (Int.tdiv (x.val * y.val) d.val) :=
      (SdkModels.I256.div_ok_iff _ _ _).mpr ⟨hdNe, htIn, rfl⟩
    simp only [SdkModels.I256.from_i128, bind_ok, I256FixedPoint.mul_div] at h
    rw [hMul256, bind_ok] at h
    dsimp only [] at h
    rw [hDiv256, bind_ok] at h
    simp only [SdkModels.I256.to_i128, bind_ok] at h
    cases hopt : IScalar.tryMkOpt .I128 (Int.tdiv (x.val * y.val) d.val) with
    | none => rw [hopt] at h; simp at h
    | some out =>
      rw [hopt] at h
      have houtEq : out = r := by simpa using h
      subst houtEq
      exact tryMkOpt_i128_val_of_some hopt

/-- Unified soundness specification for `I128FixedPoint.mul_div_with_rounding`. -/
theorem mul_div_with_rounding_spec {Env : Type _} {e : Env} {x y d r : Std.I128}
    {mode : Rounding} (hd : 0 < d.val)
    (h : mul_div_with_rounding e x y d mode = ok r) :
    IsRounded mode (x.val * y.val) d.val r.val := by
  cases mode with
  | Floor => exact mul_div_floor_spec (e := e) hd h
  | Ceil => exact mul_div_ceil_spec (e := e) hd h
  | Truncate => exact mul_div_spec (e := e) hd h

/-- Floor never exceeds ceiling in `I128FixedPoint` (and differs by at most `1`). -/
theorem mul_div_floor_le_ceil {Env : Type _} {e : Env} {x y d rf rc : Std.I128}
    (hd : 0 < d.val)
    (hf : mul_div_floor e x y d = ok rf)
    (hc : mul_div_ceil e x y d = ok rc) :
    rf.val ≤ rc.val ∧ rc.val - rf.val ≤ 1 := by
  have hIsF := mul_div_floor_spec hd hf
  have hIsC := mul_div_ceil_spec hd hc
  exact ⟨isFloor_le_isCeil hd hIsF hIsC, isCeil_sub_isFloor_le_one hd hIsF hIsC⟩

/-- **Phantom-overflow transparency (`mul_div_floor`)**: succeeds whenever `0 < d.val`
and the mathematical floor quotient `(x.val * y.val) / d.val` fits in `Std.I128`,
even when the intermediate product `x.val * y.val` overflows `i128`! -/
theorem mul_div_floor_phantom_overflow_total {Env : Type _} (e : Env) (x y d : Std.I128)
    (hd : 0 < d.val)
    (hlo : -2^127 ≤ (x.val * y.val) / d.val)
    (hhi : (x.val * y.val) / d.val < 2^127) :
    ∃ r : Std.I128,
      mul_div_floor e x y d = ok r ∧
      checked_mul_div_floor e x y d = ok (some r) ∧
      r.val = (x.val * y.val) / d.val ∧
      IsFloor (x.val * y.val) d.val r.val := by
  obtain ⟨r, hrOpt, hrVal⟩ := tryMkOpt_i128_some_of_bounds hlo hhi
  refine ⟨r, ?_, ?_, hrVal, ?_⟩
  · rw [mul_div_floor_eq_of_tryMkOpt e x y d hd, hrOpt]
  · rw [checked_mul_div_floor_eq_tryMkOpt e x y d hd, hrOpt]
  · rw [hrVal]; exact ediv_isFloor (x.val * y.val) hd

/-- **Phantom-overflow transparency (`mul_div_ceil`)**: succeeds whenever `0 < d.val`
and the mathematical ceiling quotient fits in `Std.I128`, even when `x.val * y.val`
overflows `i128`! -/
theorem mul_div_ceil_phantom_overflow_total {Env : Type _} (e : Env) (x y d : Std.I128)
    (hd : 0 < d.val)
    (hlo : -2^127 ≤ -((-(x.val * y.val)) / d.val))
    (hhi : -((-(x.val * y.val)) / d.val) < 2^127) :
    ∃ r : Std.I128,
      mul_div_ceil e x y d = ok r ∧
      checked_mul_div_ceil e x y d = ok (some r) ∧
      r.val = -((-(x.val * y.val)) / d.val) ∧
      IsCeil (x.val * y.val) d.val r.val := by
  obtain ⟨r, hrOpt, hrVal⟩ := tryMkOpt_i128_some_of_bounds hlo hhi
  refine ⟨r, ?_, ?_, hrVal, ?_⟩
  · rw [mul_div_ceil_eq_of_tryMkOpt e x y d hd, hrOpt]
  · rw [checked_mul_div_ceil_eq_tryMkOpt e x y d hd, hrOpt]
  · rw [hrVal]; exact ceilDiv_isCeil (x.val * y.val) hd

/-- Non-vacuity witness for phantom-overflow recovery: `x = y = d = 2^100` has
`x * y = 2^200 ≥ 2^127` (`i128_checked_mul x y = none`), yet `mul_div_floor () x y d`
recovers `ok (2^100)` via `I256` scaling. -/
theorem phantom_overflow_nonvacuous :
    ∃ x y d r : Std.I128,
      i128_checked_mul x y = none ∧
      mul_div_floor () x y d = ok r ∧
      r.val = 2^100 := by
  obtain ⟨x, _, hxVal⟩ :=
    tryMkOpt_i128_some_of_bounds (v := (2^100 : Int)) (by decide) (by decide)
  have hOv : i128_checked_mul x x = none := by
    unfold i128_checked_mul
    have hspec := IScalar.tryMkOpt_eq .I128 (x.val * x.val)
    cases hopt : IScalar.tryMkOpt .I128 (x.val * x.val) with
    | none => rfl
    | some z =>
      rw [hopt] at hspec
      exfalso
      dsimp only [IScalar.inBounds, IScalarTy.numBits] at hspec
      rw [hxVal] at hspec
      have : ¬ ((2^100 : Int) * 2^100 < 2^(128 - 1)) := by decide
      exact this hspec.2.2
  have hxPos : 0 < x.val := by rw [hxVal]; decide
  have hqVal : (x.val * x.val) / x.val = 2^100 := by
    rw [hxVal]
    decide
  obtain ⟨r, hrOk, _, hrVal, _⟩ :=
    mul_div_floor_phantom_overflow_total () x x x hxPos
      (by rw [hqVal]; decide) (by rw [hqVal]; decide)
  exact ⟨x, x, x, r, hOv, hrOk, by rw [hrVal, hqVal]⟩

end I128FixedPoint

end SorobanLeanAeneas.Rounding
