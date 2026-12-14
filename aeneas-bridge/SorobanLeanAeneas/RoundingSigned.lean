module
public import Aeneas
public import SorobanLeanAeneas.Rounding
@[expose] public section

/-! # Rounding with a divisor of either sign

`Rounding.IsFloor` / `IsCeil` assume a positive divisor. Signed fixed-point code (for example
`fp_core` with negative rates or scales) divides by a divisor of either sign. `IsFloorSigned` and
`IsCeilSigned` specify `⌊n / d⌋` and `⌈n / d⌉` for every `d ≠ 0`, division-free, and agree with
`IsFloor` / `IsCeil` when `d > 0`. They are realised by the truncate-and-adjust pattern
(`truncFloor`, `truncCeil`, the usual Rust implementation over `tdiv` / `tmod`) and by Euclidean
division (`floorDivSigned`).

The section on `IsHalfUp` adds monotonicity, sign and divisor-antitonicity lemmas for the existing
positive-divisor predicate.
-/

namespace SorobanLeanAeneas.Rounding

/-! ## Signed floor -/

/-- `q = ⌊n / d⌋` for any `d ≠ 0`. -/
def IsFloorSigned (n d q : Int) : Prop :=
  if 0 < d then q * d ≤ n ∧ n < q * d + d else n ≤ q * d ∧ q * d + d < n

theorem isFloorSigned_iff_isFloor {n d q : Int} (hd : 0 < d) :
    IsFloorSigned n d q ↔ IsFloor n d q := by
  unfold IsFloorSigned IsFloor; simp only [hd, ↓reduceIte]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem IsFloorSigned.unique {n d q₁ q₂ : Int} (hd : d ≠ 0)
    (h₁ : IsFloorSigned n d q₁) (h₂ : IsFloorSigned n d q₂) : q₁ = q₂ := by
  by_contra hne; wlog hlt : q₁ < q₂
  · exact this hd h₂ h₁ (Ne.symm hne) (by omega)
  unfold IsFloorSigned at h₁ h₂; split_ifs at h₁ h₂ with h
  · nlinarith [mul_le_mul_of_nonneg_right (by omega : q₁ + 1 ≤ q₂) h.le]
  · nlinarith [mul_le_mul_of_nonpos_right (by omega : q₁ + 1 ≤ q₂) (by omega : d ≤ 0)]

/-- Floor division for either sign of divisor, via Euclidean division. -/
def floorDivSigned (n d : Int) : Int :=
  if 0 < d then n / d else (-n) / (-d)

theorem floorDivSigned_isFloorSigned (n : Int) {d : Int} (hd : d ≠ 0) :
    IsFloorSigned n d (floorDivSigned n d) := by
  unfold floorDivSigned
  by_cases hpos : 0 < d
  · simp only [hpos, ↓reduceIte]; rw [isFloorSigned_iff_isFloor hpos]; exact ediv_isFloor n hpos
  · simp only [hpos, ↓reduceIte]
    have hf := ediv_isFloor (-n) (show 0 < -d by omega)
    unfold IsFloor at hf; unfold IsFloorSigned; simp only [hpos, ↓reduceIte]
    constructor <;> nlinarith [hf.1, hf.2]

/-- The truncate-and-adjust floor: `tdiv`, minus one when inexact with opposite signs. -/
def truncFloor (n d : Int) (inexact : Bool) : Int :=
  if inexact ∧ ((n < 0) ≠ (d < 0)) then Int.tdiv n d - 1 else Int.tdiv n d

theorem truncFloor_isFloorSigned (n d : Int) (hd : d ≠ 0) (inexact : Bool)
    (hinex : inexact = true ↔ ¬ d ∣ n) : IsFloorSigned n d (truncFloor n d inexact) := by
  unfold truncFloor IsFloorSigned
  have hsum := Int.mul_tdiv_add_tmod n d
  have hlt : (Int.tmod n d).natAbs < d.natAbs :=
    Int.natAbs_tmod n d ▸ Nat.mod_lt _ (Int.natAbs_pos.mpr hd)
  have hr0 : inexact = true ↔ Int.tmod n d ≠ 0 := hinex.trans Int.dvd_iff_tmod_eq_zero.not
  have hnn : 0 ≤ n → 0 ≤ Int.tmod n d := Int.tmod_nonneg d
  have hnp : n ≤ 0 → Int.tmod n d ≤ 0 := fun h => by
    have := Int.tmod_nonneg d (Int.neg_nonneg_of_nonpos h); rw [Int.neg_tmod] at this; omega
  cases inexact with
  | false =>
    have hz : Int.tmod n d = 0 := by simpa using hr0.not.mp (by decide)
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    rcases lt_or_gt_of_ne hd with hneg | hpos <;> split_ifs <;> constructor <;> nlinarith
  | true =>
    have hnz : Int.tmod n d ≠ 0 := hr0.mp rfl
    rcases lt_or_gt_of_ne hd with hneg | hpos <;> by_cases hn : n < 0
    · have : d < Int.tmod n d ∧ Int.tmod n d ≤ 0 := ⟨by omega, hnp hn.le⟩
      rw [ite_eq_right (by omega), ite_eq_right (by simp [hn, hneg])]; constructor <;> nlinarith
    · have : 0 < Int.tmod n d ∧ Int.tmod n d < -d := ⟨by have := hnn (by omega); omega, by omega⟩
      rw [ite_eq_right (by omega), ite_eq_left (by simp [hn, hneg])]; constructor <;> nlinarith
    · have : -d < Int.tmod n d ∧ Int.tmod n d < 0 := ⟨by omega, by have := hnp hn.le; omega⟩
      rw [ite_eq_left hpos, ite_eq_left (by simp [hn, show ¬ d < 0 by omega])]
      constructor <;> nlinarith
    · have : 0 ≤ Int.tmod n d ∧ Int.tmod n d < d := ⟨hnn (by omega), by omega⟩
      rw [ite_eq_left hpos, ite_eq_right (by simp [hn, show ¬ d < 0 by omega])]
      constructor <;> nlinarith

theorem IsFloorSigned.exists (n : Int) {d : Int} (hd : d ≠ 0) : ∃ q, IsFloorSigned n d q :=
  ⟨_, floorDivSigned_isFloorSigned n hd⟩

/-- The floor is negative exactly when `n ≠ 0` and `n`, `d` have opposite signs. -/
theorem IsFloorSigned.neg_iff {n d f : Int} (hd : d ≠ 0) (hf : IsFloorSigned n d f) :
    f < 0 ↔ (n ≠ 0 ∧ ((n < 0) ≠ (d < 0))) := by
  unfold IsFloorSigned at hf
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · rw [ite_eq_right (by omega)] at hf
    refine ⟨fun hf0 => ⟨by nlinarith, by simp [hneg]; nlinarith⟩, fun ⟨_, hs⟩ => ?_⟩
    have hn : 0 < n := by simp [hneg] at hs; omega
    by_contra hf0; nlinarith
  · rw [ite_eq_left hpos] at hf
    refine ⟨fun hf0 => ⟨by nlinarith, by simp [show ¬ d < 0 by omega]; nlinarith⟩,
      fun ⟨_, hs⟩ => ?_⟩
    have hn : n < 0 := by simp [show ¬ d < 0 by omega] at hs; omega
    by_contra hf0; nlinarith

/-- Flipping the sign of both numerator and divisor does not change the floor. -/
theorem isFloorSigned_neg_neg {n d q : Int} :
    IsFloorSigned (-n) (-d) q ↔ IsFloorSigned n d q := by
  unfold IsFloorSigned
  by_cases h1 : 0 < d
  · have h2 : ¬ 0 < -d := by omega
    simp only [h1, h2, ↓reduceIte]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · by_cases h0 : d = 0
    · subst h0; simp only [lt_irrefl, ↓reduceIte, neg_zero, mul_zero, add_zero]
      constructor <;> rintro ⟨a, b⟩ <;> omega
    · have h2 : 0 < -d := by omega
      simp only [h1, h2, ↓reduceIte]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-! ## Signed ceiling -/

/-- `q = ⌈n / d⌉` for any `d ≠ 0`. -/
def IsCeilSigned (n d q : Int) : Prop :=
  if 0 < d then n ≤ q * d ∧ q * d < n + d else q * d ≤ n ∧ n + d < q * d

theorem isCeilSigned_iff_isFloorSigned_neg {n d q : Int} :
    IsCeilSigned n d q ↔ IsFloorSigned (-n) d (-q) := by
  unfold IsCeilSigned IsFloorSigned
  split_ifs <;> constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem isCeilSigned_iff_isCeil {n d q : Int} (hd : 0 < d) :
    IsCeilSigned n d q ↔ IsCeil n d q := by
  unfold IsCeilSigned IsCeil; simp only [hd, ↓reduceIte]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem IsCeilSigned.unique {n d q₁ q₂ : Int} (hd : d ≠ 0)
    (h₁ : IsCeilSigned n d q₁) (h₂ : IsCeilSigned n d q₂) : q₁ = q₂ :=
  neg_inj.mp (IsFloorSigned.unique hd (isCeilSigned_iff_isFloorSigned_neg.mp h₁)
    (isCeilSigned_iff_isFloorSigned_neg.mp h₂))

/-- Ceiling division for either sign of divisor. -/
def ceilDivSigned (n d : Int) : Int := -floorDivSigned (-n) d

theorem ceilDivSigned_isCeilSigned (n : Int) {d : Int} (hd : d ≠ 0) :
    IsCeilSigned n d (ceilDivSigned n d) := by
  rw [isCeilSigned_iff_isFloorSigned_neg, ceilDivSigned, Int.neg_neg]
  exact floorDivSigned_isFloorSigned (-n) hd

/-- The truncate-and-adjust ceiling: `tdiv`, plus one when inexact with equal signs. -/
def truncCeil (n d : Int) (inexact : Bool) : Int :=
  if inexact ∧ ((n < 0) = (d < 0)) then Int.tdiv n d + 1 else Int.tdiv n d

theorem truncCeil_isCeilSigned (n d : Int) (hd : d ≠ 0) (inexact : Bool)
    (hinex : inexact = true ↔ ¬ d ∣ n) : IsCeilSigned n d (truncCeil n d inexact) := by
  rw [isCeilSigned_iff_isFloorSigned_neg]
  have hfl := truncFloor_isFloorSigned (-n) d hd inexact (by simpa [Int.dvd_neg] using hinex)
  suffices h : -truncCeil n d inexact = truncFloor (-n) d inexact by rwa [h]
  unfold truncCeil truncFloor; rw [Int.neg_tdiv]
  by_cases hn0 : n = 0
  · subst hn0; have : inexact = false := by simpa using hinex.not.mpr (by simp)
    simp [this]
  · by_cases hi : inexact = true <;> by_cases hn : n < 0 <;> by_cases hdn : d < 0 <;>
      simp [hi, hn, hdn] <;> omega

theorem IsCeilSigned.exists (n : Int) {d : Int} (hd : d ≠ 0) : ∃ q, IsCeilSigned n d q :=
  ⟨_, ceilDivSigned_isCeilSigned n hd⟩

theorem IsFloorSigned.le_isCeilSigned {n d f c : Int}
    (hf : IsFloorSigned n d f) (hc : IsCeilSigned n d c) : f ≤ c := by
  unfold IsFloorSigned at hf; unfold IsCeilSigned at hc
  split_ifs at hf hc with h
  · by_contra hlt; nlinarith [mul_le_mul_of_nonneg_right (by omega : c + 1 ≤ f) h.le]
  · by_contra hlt; nlinarith [mul_le_mul_of_nonpos_right (by omega : c + 1 ≤ f) (by omega : d ≤ 0)]

theorem IsCeilSigned.sub_floor_le_one {n d f c : Int}
    (hf : IsFloorSigned n d f) (hc : IsCeilSigned n d c) : c - f ≤ 1 := by
  unfold IsFloorSigned at hf; unfold IsCeilSigned at hc
  split_ifs at hf hc with h
  · by_contra hlt; nlinarith [mul_le_mul_of_nonneg_right (by omega : f + 2 ≤ c) h.le]
  · by_contra hlt; nlinarith [mul_le_mul_of_nonpos_right (by omega : f + 2 ≤ c) (by omega : d ≤ 0)]

/-! ## `IsHalfUp` (positive divisor): sign, monotonicity, divisor antitonicity -/

theorem IsHalfUp.nonneg {n d q : Int} (hd : 0 < d) (hn : 0 ≤ n) (h : IsHalfUp n d q) : 0 ≤ q := by
  unfold IsHalfUp at h; by_contra hq; nlinarith

theorem IsHalfUp.mono {n₁ n₂ d q₁ q₂ : Int} (hd : 0 < d) (hn : n₁ ≤ n₂)
    (h₁ : IsHalfUp n₁ d q₁) (h₂ : IsHalfUp n₂ d q₂) : q₁ ≤ q₂ := by
  unfold IsHalfUp at h₁ h₂; by_contra h
  nlinarith [mul_le_mul_of_nonneg_right (by omega : q₂ + 1 ≤ q₁) hd.le]

/-- For a non-negative numerator, a larger divisor never rounds to a larger quotient. -/
theorem IsHalfUp.anti_div {n d₁ d₂ q₁ q₂ : Int} (hn : 0 ≤ n) (hd : 0 < d₁) (hdd : d₁ ≤ d₂)
    (h₁ : IsHalfUp n d₁ q₁) (h₂ : IsHalfUp n d₂ q₂) : q₂ ≤ q₁ := by
  have hq1 := IsHalfUp.nonneg hd hn h₁
  unfold IsHalfUp at h₁ h₂; by_contra h
  nlinarith [mul_le_mul_of_nonneg_right (by omega : q₁ + 1 ≤ q₂) (by omega : 0 ≤ d₂),
    mul_le_mul_of_nonneg_left (by omega : 0 ≤ d₂ - d₁) (by omega : 0 ≤ 2 * q₁ + 1)]

theorem isHalfUp_iff_isFloor {n d q : Int} :
    IsHalfUp n d q ↔ IsFloor (2 * n + d) (2 * d) q := by
  unfold IsHalfUp IsFloor
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem IsHalfUp.exists (n : Int) {d : Int} (hd : 0 < d) : ∃ q, IsHalfUp n d q :=
  ⟨_, isHalfUp_iff_isFloor.mpr (ediv_isFloor (2 * n + d) (by omega))⟩

theorem IsHalfUp.mul_self (x : Int) {d : Int} (hd : 0 < d) : IsHalfUp (x * d) d x := by
  unfold IsHalfUp; constructor <;> nlinarith

end SorobanLeanAeneas.Rounding
