import Aeneas
import SorobanLeanAeneas.RoundingSigned
import SorobanLeanAeneas.Int256Specs
import SorobanLeanAeneas.ResultLemmas
import SorobanLeanAeneas.FixedPointMath.Funs

/-! # Rounding Specifications for Extracted `soroban-fixed-point-math` v1.3.0

Proves `IsFloorSigned` and `IsCeilSigned` directly over the Aeneas-extracted
functions in `FixedPointMath.Funs` (`i128`, `i256`, `u128`, `FixedPoint`,
`SorobanFixedPoint`), together with mutual-exclusivity refutation lemmas for
wrong rounding direction when `¬ d ∣ n`.

Note: `soroban-fixed-point-math` v1.3.0's `i128::div_floor` / `div_ceil` and
`i256::mul_div_floor` / `mul_div_ceil` assume `¬ (n < 0 ∧ d < 0)` (in
particular, they hold for all `0 < d`, and for `0 ≤ n` with `d < 0`; when
both `n < 0` and `d < 0` and `¬ d ∣ n`, `div_floor (-5) (-2)` returns `1`
instead of `⌊5/2⌋ = 2`). -/

namespace SorobanLeanAeneas.FixedPointMathSpecs

open Aeneas Aeneas.Std Result ControlFlow
open SorobanLeanAeneas.Rounding
open SorobanLeanAeneas.ResultLemmas
open soroban_fixed_point_math

/-! ## 1. Helper lemmas for `tdiv`, `emod`, and `Std.I128` / `Std.U128` checked ops -/

private theorem emod_pos_iff_not_dvd {r z : Int} (hz : z ≠ 0) :
    0 < Int.emod r z ↔ ¬ z ∣ r := by
  have h0 : 0 ≤ Int.emod r z := Int.emod_nonneg r hz
  rw [Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h heq; exact absurd heq (Int.ne_of_gt h)
  · intro hne; exact lt_of_le_of_ne h0 (Ne.symm hne)

private theorem i128_checked_rem_euclid_eq_some {r z val : Std.I128}
    (h : core.num.I128.checked_rem_euclid r z = ok (some val)) :
    z.val ≠ 0 ∧ ¬ (r.val = -2^127 ∧ z.val = -1) ∧ val.val = Int.emod r.val z.val := by
  unfold core.num.I128.checked_rem_euclid at h
  split_ifs at h with hz
  · simp at h
  · simp only [ok.injEq] at h
    have hspec := IScalar.tryMkOpt_eq .I128 (Int.emod r.val z.val)
    rw [h] at hspec
    refine ⟨?_, ?_, hspec.1⟩ <;> omega

private theorem i128_checked_div_eq_some {r z q : Std.I128}
    (h : I128.checked_div r z = some q) :
    z.val ≠ 0 ∧ ¬ (r.val = -2^127 ∧ z.val = -1) ∧ q.val = Int.tdiv r.val z.val := by
  have hspec := I128.checked_div_bv_spec r z
  rw [show I128.checked_div r z = core.num.checked_div_IScalar r z from rfl] at h
  rw [h] at hspec
  dsimp only [] at hspec
  obtain ⟨hne, hnov, hval, _⟩ := hspec
  refine ⟨by omega, ?_, by simpa using hval⟩
  intro ⟨hr, hz⟩
  exact hnov ⟨by simpa [I128.min, I128.numBits] using hr, hz⟩

private theorem i128_checked_mul_eq_some {x y r : Std.I128}
    (h : I128.checked_mul x y = some r) :
    r.val = x.val * y.val := by
  have hspec := I128.checked_mul_bv_spec x y
  rw [show I128.checked_mul x y = core.num.checked_mul_IScalar x y from rfl] at h
  rw [h] at hspec
  simpa using hspec.2.2.1

private theorem i128_checked_add_eq_some {a b q : Std.I128}
    (h : I128.checked_add a b = some q) :
    q.val = a.val + b.val := by
  have hspec := I128.checked_add_bv_spec a b
  rw [show I128.checked_add a b = core.num.checked_add_IScalar a b from rfl] at h
  rw [h] at hspec
  simpa using hspec.2.2.1

private theorem i128_checked_sub_eq_some {a b q : Std.I128}
    (h : I128.checked_sub a b = some q) :
    q.val = a.val - b.val := by
  have hspec := I128.checked_sub_bv_spec a b
  rw [show I128.checked_sub a b = core.num.checked_sub_IScalar a b from rfl] at h
  rw [h] at hspec
  simpa using hspec.2.2.1

private theorem i128_div_eq_ok {r z q : Std.I128} (hz : z.val ≠ 0)
    (hnov : ¬ (r.val = -2^127 ∧ z.val = -1)) (h : r / z = ok q) :
    q.val = Int.tdiv r.val z.val := by
  obtain ⟨q', hq', hqv, _⟩ := IScalar.div_bv_spec (x := r) (y := z) hz (by
    intro hmin
    apply hnov
    refine ⟨?_, ?_⟩
    · have := hmin.1; simpa [I128.min, I128.numBits] using this
    · omega)
  rw [hq'] at h
  simp only [ok.injEq] at h
  subst h
  simpa using hqv

private theorem option_try_branch_some {T : Type _} {o : Option T} {val : T}
    (h : core.option.Option.Insts.CoreOpsTry_traitTry.branch o = ok (.Continue val)) :
    o = some val := by
  unfold core.option.Option.Insts.CoreOpsTry_traitTry.branch at h
  cases o with
  | none => simp at h
  | some x => simp at h; subst h; rfl

private theorem option_from_residual_ne_some {T : Type _} (res : Option Never) (q : T) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T res ≠ ok (some q) := by
  unfold core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  simp

private theorem unwrap_optimized_eq_ok {T : Type _} {o : Option T} {q : T}
    (h : core.option.Option.Insts.Soroban_sdk_aeneas_shimUnwrapUnwrapOptimized.unwrap_optimized o = ok q) :
    o = some q := by
  unfold core.option.Option.Insts.Soroban_sdk_aeneas_shimUnwrapUnwrapOptimized.unwrap_optimized at h
  cases o with
  | none => simp at h
  | some x => simp only [ok.injEq] at h; subst h; rfl

private theorem truncFloor_of_nonneg_pos {r z : Int} (hr : 0 ≤ r) (hz : 0 < z) :
    IsFloorSigned r z (Int.tdiv r z) := by
  have htf : Int.tdiv r z = truncFloor r z false := by
    unfold truncFloor; simp
  by_cases hdvd : z ∣ r
  · rw [htf]
    exact truncFloor_isFloorSigned r z (by omega) false (by simp [hdvd])
  · rw [isFloorSigned_iff_isFloor hz, Int.tdiv_eq_ediv_of_nonneg hr]
    exact ediv_isFloor r hz

private theorem truncFloor_zero {z : Int} (hz : z ≠ 0) :
    IsFloorSigned 0 z (Int.tdiv 0 z) := by
  rw [Int.zero_tdiv]
  unfold IsFloorSigned
  split_ifs <;> constructor <;> omega

private theorem truncCeil_zero {z : Int} (hz : z ≠ 0) :
    IsCeilSigned 0 z (Int.tdiv 0 z) := by
  rw [Int.zero_tdiv]
  unfold IsCeilSigned
  split_ifs <;> constructor <;> omega

private theorem truncCeil_of_opp_sign {r z : Int} (hr : r ≤ 0 ∧ 0 < z ∨ 0 < r ∧ z < 0) :
    IsCeilSigned r z (Int.tdiv r z) := by
  have hne : z ≠ 0 := by omega
  rcases hr with ⟨hr0, hz0⟩ | ⟨hr0, hz0⟩
  · have hsum := Int.mul_tdiv_add_tmod r z
    have hnp : Int.tmod r z ≤ 0 := by
      have := Int.tmod_nonneg z (Int.neg_nonneg_of_nonpos hr0); rw [Int.neg_tmod] at this; omega
    have hlt : -z < Int.tmod r z := by
      have hna : (Int.tmod r z).natAbs < z.natAbs :=
        Int.natAbs_tmod r z ▸ Nat.mod_lt _ (Int.natAbs_pos.mpr hne)
      omega
    unfold IsCeilSigned; simp only [hz0, ↓reduceIte]; constructor <;> nlinarith
  · have hsum := Int.mul_tdiv_add_tmod r z
    have hnn : 0 ≤ Int.tmod r z := Int.tmod_nonneg z hr0.le
    have hlt : Int.tmod r z < -z := by
      have hna : (Int.tmod r z).natAbs < z.natAbs :=
        Int.natAbs_tmod r z ▸ Nat.mod_lt _ (Int.natAbs_pos.mpr hne)
      omega
    unfold IsCeilSigned; simp only [show ¬ (0 < z) by omega, ↓reduceIte]; constructor <;> nlinarith

/-! ## 2. Extracted `i128` `div_floor` / `div_ceil` / `mul_div_*` -/

theorem i128_div_floor_isFloorSigned {r z q : Std.I128}
    (hnn : ¬ (r.val < 0 ∧ z.val < 0))
    (h : i128.div_floor r z = ok (some q)) :
    z.val ≠ 0 ∧ IsFloorSigned r.val z.val q.val := by
  unfold i128.div_floor at h
  by_cases hneg : r < 0#i128
  · rw [if_pos hneg] at h
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
    cases cf with
    | Break res => exact absurd h2 (option_from_residual_ne_some res q)
    | Continue rem =>
      have hro := option_try_branch_some hcf
      subst hro
      obtain ⟨hz, hnov, hrem⟩ := i128_checked_rem_euclid_eq_some ho
      obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      simp only [ok.injEq] at h4
      have hq := i128_checked_sub_eq_some h4
      have hidiv := i128_div_eq_ok hz hnov hi
      have hrneg : r.val < 0 := hneg
      have hzpos : 0 < z.val := by omega
      have hi1v : i1.val = if 0 < Int.emod r.val z.val then 1 else 0 := by
        split_ifs at hi1 with hpos
        · simp only [ok.injEq] at hi1; subst hi1; have : 0 < rem.val := hpos; rw [hrem] at this; simp [this]
        · simp only [ok.injEq] at hi1; subst hi1; have : ¬ 0 < rem.val := hpos; rw [hrem] at this; simp [this]
      have htf : q.val = truncFloor r.val z.val (decide (0 < Int.emod r.val z.val)) := by
        unfold truncFloor
        have hopp : (r.val < 0) ≠ (z.val < 0) := by
          have h1 : r.val < 0 := hrneg
          have h2 : ¬ z.val < 0 := by omega
          simp [h1, h2]
        simp only [decide_eq_true_eq, hopp, and_true]
        split_ifs at hi1v with hm
        · rw [hq, hi1v, hidiv]; simp [hm, hopp]
        · rw [hq, hi1v, hidiv, Int.sub_zero]; simp [hm]
      exact ⟨hz, htf ▸ truncFloor_isFloorSigned r.val z.val hz _ (by simp [emod_pos_iff_not_dvd hz])⟩
  · rw [if_neg hneg] at h
    have hrge : 0 ≤ r.val := Int.not_lt.mp hneg
    by_cases hrpos : r > 0#i128
    · rw [if_pos hrpos] at h
      by_cases hzneg : z < 0#i128
      · rw [if_pos hzneg] at h
        obtain ⟨o, ho, h1⟩ := bind_eq_ok h
        obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
        cases cf with
        | Break res => exact absurd h2 (option_from_residual_ne_some res q)
        | Continue rem =>
          have hro := option_try_branch_some hcf
          subst hro
          obtain ⟨hz, hnov, hrem⟩ := i128_checked_rem_euclid_eq_some ho
          obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          simp only [ok.injEq] at h4
          have hq := i128_checked_sub_eq_some h4
          have hidiv := i128_div_eq_ok hz hnov hi
          have hi1v : i1.val = if 0 < Int.emod r.val z.val then 1 else 0 := by
            split_ifs at hi1 with hpos
            · simp only [ok.injEq] at hi1; subst hi1; have : 0 < rem.val := hpos; rw [hrem] at this; simp [this]
            · simp only [ok.injEq] at hi1; subst hi1; have : ¬ 0 < rem.val := hpos; rw [hrem] at this; simp [this]
          have htf : q.val = truncFloor r.val z.val (decide (0 < Int.emod r.val z.val)) := by
            unfold truncFloor
            have hopp : (r.val < 0) ≠ (z.val < 0) := by
              have h1 : ¬ r.val < 0 := by omega
              have h2 : z.val < 0 := hzneg
              simp [h1, h2]
            simp only [decide_eq_true_eq, hopp, and_true]
            split_ifs at hi1v with hm
            · rw [hq, hi1v, hidiv]; simp [hm, hopp]
            · rw [hq, hi1v, hidiv, Int.sub_zero]; simp [hm]
          exact ⟨hz, htf ▸ truncFloor_isFloorSigned r.val z.val hz _ (by simp [emod_pos_iff_not_dvd hz])⟩
      · rw [if_neg hzneg] at h
        simp only [ok.injEq] at h
        obtain ⟨hz, _, hq⟩ := i128_checked_div_eq_some h
        have hzpos : 0 < z.val := by have : ¬ z.val < 0 := hzneg; omega
        exact ⟨hz, hq ▸ truncFloor_of_nonneg_pos hrge hzpos⟩
    · rw [if_neg hrpos] at h
      simp only [ok.injEq] at h
      obtain ⟨hz, _, hq⟩ := i128_checked_div_eq_some h
      have hr0 : r.val = 0 := by have : ¬ 0 < r.val := hrpos; omega
      rw [hr0] at hq ⊢
      exact ⟨hz, hq ▸ truncFloor_zero hz⟩

theorem i128_div_ceil_isCeilSigned {r z q : Std.I128}
    (hnn : ¬ (r.val < 0 ∧ z.val < 0))
    (h : i128.div_ceil r z = ok (some q)) :
    z.val ≠ 0 ∧ IsCeilSigned r.val z.val q.val := by
  unfold i128.div_ceil at h
  by_cases hrle : r ≤ 0#i128
  · rw [if_pos hrle] at h
    simp only [ok.injEq] at h
    obtain ⟨hz, _, hq⟩ := i128_checked_div_eq_some h
    have hr0 : r.val ≤ 0 := hrle
    by_cases hzpos : 0 < z.val
    · exact ⟨hz, hq ▸ truncCeil_of_opp_sign (Or.inl ⟨hr0, hzpos⟩)⟩
    · have hrzero : r.val = 0 := by omega
      rw [hrzero] at hq ⊢
      exact ⟨hz, hq ▸ truncCeil_zero hz⟩
  · rw [if_neg hrle] at h
    have hrpos : 0 < r.val := Int.lt_of_not_ge hrle
    have hrgt : r > 0#i128 := hrpos
    rw [if_pos hrgt] at h
    by_cases hzneg : z < 0#i128
    · rw [if_pos hzneg] at h
      simp only [ok.injEq] at h
      obtain ⟨hz, _, hq⟩ := i128_checked_div_eq_some h
      have hz0 : z.val < 0 := hzneg
      exact ⟨hz, hq ▸ truncCeil_of_opp_sign (Or.inr ⟨hrpos, hz0⟩)⟩
    · rw [if_neg hzneg] at h
      obtain ⟨o, ho, h1⟩ := bind_eq_ok h
      obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
      cases cf with
      | Break res => exact absurd h2 (option_from_residual_ne_some res q)
      | Continue rem =>
        have hro := option_try_branch_some hcf
        subst hro
        obtain ⟨hz, hnov, hrem⟩ := i128_checked_rem_euclid_eq_some ho
        obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        simp only [ok.injEq] at h4
        have hq := i128_checked_add_eq_some h4
        have hidiv := i128_div_eq_ok hz hnov hi
        have hzpos : 0 < z.val := by have : ¬ z.val < 0 := hzneg; omega
        have hi1v : i1.val = if 0 < Int.emod r.val z.val then 1 else 0 := by
          split_ifs at hi1 with hpos
          · simp only [ok.injEq] at hi1; subst hi1; have : 0 < rem.val := hpos; rw [hrem] at this; simp [this]
          · simp only [ok.injEq] at hi1; subst hi1; have : ¬ 0 < rem.val := hpos; rw [hrem] at this; simp [this]
        have htc : q.val = truncCeil r.val z.val (decide (0 < Int.emod r.val z.val)) := by
          unfold truncCeil
          have heq : (r.val < 0) = (z.val < 0) := by
            have : ¬ r.val < 0 := by omega
            have : ¬ z.val < 0 := by omega
            simp [this, ‹¬ r.val < 0›]
          simp only [decide_eq_true_eq, heq, and_true]
          split_ifs at hi1v with hm
          · simp only [hm, ↓reduceIte]; omega
          · simp only [hm, ↓reduceIte]; omega
        exact ⟨hz, htc ▸ truncCeil_isCeilSigned r.val z.val hz _ (by simp [emod_pos_iff_not_dvd hz])⟩

theorem i128_mul_div_floor_isFloorSigned {x y z q : Std.I128}
    (hnn : ¬ (x.val * y.val < 0 ∧ z.val < 0))
    (h : i128.mul_div_floor x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsFloorSigned (x.val * y.val) z.val q.val := by
  unfold i128.mul_div_floor at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  subst ho
  cases cf with
  | Break res => exact absurd h (option_from_residual_ne_some res q)
  | Continue val =>
    have hvo := option_try_branch_some hcf
    have hval := i128_checked_mul_eq_some hvo
    rw [← hval]
    exact i128_div_floor_isFloorSigned (hval ▸ hnn) h

theorem i128_mul_div_ceil_isCeilSigned {x y z q : Std.I128}
    (hnn : ¬ (x.val * y.val < 0 ∧ z.val < 0))
    (h : i128.mul_div_ceil x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsCeilSigned (x.val * y.val) z.val q.val := by
  unfold i128.mul_div_ceil at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  subst ho
  cases cf with
  | Break res => exact absurd h (option_from_residual_ne_some res q)
  | Continue val =>
    have hvo := option_try_branch_some hcf
    have hval := i128_checked_mul_eq_some hvo
    rw [← hval]
    exact i128_div_ceil_isCeilSigned (hval ▸ hnn) h

/-! ## 3. `FixedPoint` trait methods on `Std.I128` -/

theorem i128_fixed_mul_floor_isFloorSigned {x y d q : Std.I128}
    (hd : 0 < d.val)
    (h : I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor x y d = ok (some q)) :
    IsFloorSigned (x.val * y.val) d.val q.val :=
  (i128_mul_div_floor_isFloorSigned (by omega) h).2

theorem i128_fixed_mul_ceil_isCeilSigned {x y d q : Std.I128}
    (hd : 0 < d.val)
    (h : I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil x y d = ok (some q)) :
    IsCeilSigned (x.val * y.val) d.val q.val :=
  (i128_mul_div_ceil_isCeilSigned (by omega) h).2

theorem i128_fixed_div_floor_isFloorSigned {x y d q : Std.I128}
    (hy : 0 < y.val)
    (h : I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor x y d = ok (some q)) :
    IsFloorSigned (x.val * d.val) y.val q.val :=
  (i128_mul_div_floor_isFloorSigned (by omega) h).2

theorem i128_fixed_div_ceil_isCeilSigned {x y d q : Std.I128}
    (hy : 0 < y.val)
    (h : I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil x y d = ok (some q)) :
    IsCeilSigned (x.val * d.val) y.val q.val :=
  (i128_mul_div_ceil_isCeilSigned (by omega) h).2

/-! ## 4. Extracted `i256` & `SorobanFixedPoint` for `Std.I128` -/

private theorem i256_checked_ok {v : Int} {r : soroban_sdk_aeneas_shim.I256}
    (h : SdkModels.I256.checked v = ok r) : r = v := by
  unfold SdkModels.I256.checked at h
  split_ifs at h with hr
  · simp only [ok.injEq] at h; exact h.symm
  · simp at h

private theorem i256_from_i32_ok {env : soroban_sdk_aeneas_shim.Env} {i : Std.I32}
    {r : soroban_sdk_aeneas_shim.I256}
    (h : soroban_sdk_aeneas_shim.I256.from_i32 env i = ok r) : r = i.val := by
  unfold soroban_sdk_aeneas_shim.I256.from_i32 SdkModels.I256.from_i32 at h
  simp only [ok.injEq] at h; exact h.symm

private theorem i256_from_i32_zero {env : soroban_sdk_aeneas_shim.Env}
    {r : soroban_sdk_aeneas_shim.I256}
    (h : soroban_sdk_aeneas_shim.I256.from_i32 env 0#i32 = ok r) : r = 0 := by
  simpa using i256_from_i32_ok h

private theorem i256_from_i32_one {env : soroban_sdk_aeneas_shim.Env}
    {r : soroban_sdk_aeneas_shim.I256}
    (h : soroban_sdk_aeneas_shim.I256.from_i32 env 1#i32 = ok r) : r = 1 := by
  simpa using i256_from_i32_ok h

private theorem i256_from_i128_ok {env : soroban_sdk_aeneas_shim.Env} {i : Std.I128}
    {r : soroban_sdk_aeneas_shim.I256}
    (h : soroban_sdk_aeneas_shim.I256.from_i128 env i = ok r) : r = i.val := by
  unfold soroban_sdk_aeneas_shim.I256.from_i128 SdkModels.I256.from_i128 at h
  simp only [ok.injEq] at h; exact h.symm

private theorem i256_to_i128_some {v : soroban_sdk_aeneas_shim.I256} {q : Std.I128}
    (h : soroban_sdk_aeneas_shim.I256.to_i128 v = ok (some q)) : q.val = v := by
  unfold soroban_sdk_aeneas_shim.I256.to_i128 SdkModels.I256.to_i128 at h
  simp only [ok.injEq] at h
  have hspec := IScalar.tryMkOpt_eq .I128 v
  rw [h] at hspec
  exact hspec.1

private theorem i256_mul_ok {a b r : soroban_sdk_aeneas_shim.I256}
    (h : soroban_sdk_aeneas_shim.I256.mul a b = ok r) : r = a * b :=
  i256_checked_ok h

private theorem i256_add_ok {a b r : soroban_sdk_aeneas_shim.I256}
    (h : soroban_sdk_aeneas_shim.I256.add a b = ok r) : r = a + b :=
  i256_checked_ok h

private theorem i256_sub_ok {a b r : soroban_sdk_aeneas_shim.I256}
    (h : soroban_sdk_aeneas_shim.I256.sub a b = ok r) : r = a - b :=
  i256_checked_ok h

private theorem i256_div_ok {a b r : soroban_sdk_aeneas_shim.I256}
    (h : soroban_sdk_aeneas_shim.I256.div a b = ok r) :
    b ≠ 0 ∧ r = Int.tdiv a b := by
  unfold soroban_sdk_aeneas_shim.I256.div SdkModels.I256.div at h
  split_ifs at h with hb
  · simp at h
  · exact ⟨hb, i256_checked_ok h⟩

private theorem i256_rem_euclid_ok {a b r : soroban_sdk_aeneas_shim.I256}
    (h : soroban_sdk_aeneas_shim.I256.rem_euclid a b = ok r) :
    b ≠ 0 ∧ r = Int.emod a b := by
  unfold soroban_sdk_aeneas_shim.I256.rem_euclid SdkModels.I256.rem_euclid at h
  split_ifs at h with hb hmin
  · simp at h
  · simp at h
  · simp only [ok.injEq] at h; exact ⟨hb, h.symm⟩

private theorem i256_lt_ok {a b : soroban_sdk_aeneas_shim.I256} {res : Bool}
    (h : core.cmp.PartialOrd.lt.trait_default
      soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256 a b = ok res) :
    res = decide (a < b) := by
  unfold core.cmp.PartialOrd.lt.trait_default soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256
    soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256.partial_cmp SdkModels.I256.partial_cmp at h
  simp only [core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body, compare, compareOfLessAndEq] at h
  rcases lt_trichotomy (a : Int) (b : Int) with hlt | heq | hgt
  · have h1 : ¬ (b : Int) < (a : Int) := Int.not_lt.mpr hlt.le
    have h2 : (a : Int) ≠ (b : Int) := Int.ne_of_lt hlt
    simp_all
  · simp_all
  · have h1 : ¬ (a : Int) < (b : Int) := Int.not_lt.mpr hgt.le
    have h2 : (a : Int) ≠ (b : Int) := Int.ne_of_gt hgt
    simp_all

private theorem i256_le_ok {a b : soroban_sdk_aeneas_shim.I256} {res : Bool}
    (h : core.cmp.PartialOrd.le.trait_default
      soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256 a b = ok res) :
    res = decide (a ≤ b) := by
  unfold core.cmp.PartialOrd.le.trait_default soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256
    soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256.partial_cmp SdkModels.I256.partial_cmp at h
  simp only [core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.le_body, compare, compareOfLessAndEq] at h
  rcases lt_trichotomy (a : Int) (b : Int) with hlt | heq | hgt
  · have h1 : (a : Int) ≤ (b : Int) := hlt.le
    simp_all
  · simp_all
  · have h1 : ¬ (a : Int) ≤ (b : Int) := Int.not_le.mpr hgt
    have h2 : (a : Int) ≠ (b : Int) := Int.ne_of_gt hgt
    have h3 : ¬ (a : Int) < (b : Int) := Int.not_lt.mpr hgt.le
    simp_all

private theorem i256_gt_ok {a b : soroban_sdk_aeneas_shim.I256} {res : Bool}
    (h : core.cmp.PartialOrd.gt.trait_default
      soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256 a b = ok res) :
    res = decide (a > b) := by
  unfold core.cmp.PartialOrd.gt.trait_default soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256
    soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256.partial_cmp SdkModels.I256.partial_cmp at h
  simp only [core.cmp.PartialOrd.gt.default, core.cmp.PartialOrd.gt_body, compare, compareOfLessAndEq] at h
  rcases lt_trichotomy (a : Int) (b : Int) with hlt | heq | hgt
  · have h1 : ¬ (a : Int) > (b : Int) := Int.not_lt.mpr hlt.le
    have h2 : (a : Int) ≠ (b : Int) := Int.ne_of_lt hlt
    simp_all
  · simp_all
  · have h1 : (a : Int) > (b : Int) := hgt
    have h2 : (a : Int) ≠ (b : Int) := Int.ne_of_gt hgt
    have h3 : ¬ (a : Int) < (b : Int) := Int.not_lt.mpr hgt.le
    simp_all

theorem i256_mul_div_floor_isFloorSigned
    {env : soroban_sdk_aeneas_shim.Env} {x y z q : soroban_sdk_aeneas_shim.I256}
    (hzpos : 0 < z)
    (h : i256.mul_div_floor env x y z = ok q) :
    IsFloorSigned (x * y) z q := by
  unfold i256.mul_div_floor at h
  obtain ⟨zero, hzero, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hz0 := i256_from_i32_zero hzero
  have hr0 := i256_mul_ok hr
  have hb0 := i256_lt_ok hb
  subst hz0 hr0 hb0
  by_cases hrlt : x * y < 0
  · rw [if_pos (by simp [hrlt])] at h
    obtain ⟨rem, hrem, h⟩ := bind_eq_ok h
    obtain ⟨one, hone, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨one1, hone1, h⟩ := bind_eq_ok h
    obtain ⟨hzne, hremv⟩ := i256_rem_euclid_ok hrem
    have honev := i256_from_i32_one hone
    obtain ⟨_, hiv⟩ := i256_div_ok hi
    have hb1v := i256_gt_ok hb1
    have hqv := i256_sub_ok h
    subst honev hb1v
    have hone1v : one1 = if 0 < Int.emod (x * y) z then 1 else 0 := by
      split_ifs at hone1 with hm
      · simp only [ok.injEq] at hone1; subst hone1; rw [hremv] at hm; simp at hm; simp [hm]
      · simp only [ok.injEq] at hone1; subst hone1; rw [hremv] at hm; simp at hm; simp [hm]
    have htf : q = truncFloor (x * y) z (decide (0 < Int.emod (x * y) z)) := by
      unfold truncFloor
      have hopp : (x * y < 0) ≠ (z < 0) := by
        have h1 : (x * y : Int) < 0 := hrlt
        have h2 : ¬ ((z : Int) < 0) := Int.not_lt.mpr hzpos.le
        simp [h1, h2]
      simp only [decide_eq_true_eq, hopp, and_true]
      split_ifs at hone1v with hm
      · rw [hqv, hone1v, hiv]; simp [hm, hopp]
      · rw [hqv, hone1v, hiv, Int.sub_zero]; simp [hm]
    exact htf ▸ truncFloor_isFloorSigned (x * y) z hzne _ (by simp [emod_pos_iff_not_dvd hzne])
  · rw [if_neg (by simp [hrlt])] at h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    have hb1v := i256_gt_ok hb1
    subst hb1v
    by_cases hrgt : 0 < x * y
    · rw [if_pos (by simp [hrgt])] at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      have hiv : i = z := by
        unfold soroban_sdk_aeneas_shim.I256.Insts.CoreCloneClone.clone SdkModels.I256.clone at hi
        simp only [ok.injEq] at hi; exact hi.symm
      have hb2v := i256_lt_ok hb2
      rw [hiv] at hb2v
      subst hb2v
      have hznot : ¬ ((z : Int) < 0) := Int.not_lt.mpr hzpos.le
      rw [if_neg (by simp [hznot])] at h
      obtain ⟨_, hqv⟩ := i256_div_ok h
      exact hqv ▸ truncFloor_of_nonneg_pos (Int.le_of_lt hrgt) hzpos
    · rw [if_neg (by simp [hrgt])] at h
      obtain ⟨_, hqv⟩ := i256_div_ok h
      have hxy0 : (x * y : Int) = 0 := Int.le_antisymm (Int.not_lt.mp hrgt) (Int.not_lt.mp hrlt)
      rw [hxy0] at hqv ⊢
      exact hqv ▸ truncFloor_zero (Int.ne_of_gt hzpos)

theorem i256_mul_div_ceil_isCeilSigned
    {env : soroban_sdk_aeneas_shim.Env} {x y z q : soroban_sdk_aeneas_shim.I256}
    (hzpos : 0 < z)
    (h : i256.mul_div_ceil env x y z = ok q) :
    IsCeilSigned (x * y) z q := by
  unfold i256.mul_div_ceil at h
  obtain ⟨zero, hzero, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hz0 := i256_from_i32_zero hzero
  have hr0 := i256_mul_ok hr
  have hb0 := i256_le_ok hb
  subst hz0 hr0 hb0
  by_cases hrle : x * y ≤ 0
  · rw [if_pos (by simp [hrle])] at h
    obtain ⟨_, hqv⟩ := i256_div_ok h
    exact hqv ▸ truncCeil_of_opp_sign (Or.inl ⟨hrle, hzpos⟩)
  · rw [if_neg (by simp [hrle])] at h
    have hrpos : (0 : Int) < x * y := Int.lt_of_not_ge hrle
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    have hb1v := i256_gt_ok hb1
    subst hb1v
    rw [if_pos (by simp [hrpos])] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
    have hiv : i = z := by
      unfold soroban_sdk_aeneas_shim.I256.Insts.CoreCloneClone.clone SdkModels.I256.clone at hi
      simp only [ok.injEq] at hi; exact hi.symm
    have hb2v := i256_lt_ok hb2
    rw [hiv] at hb2v
    subst hb2v
    have hznot : ¬ ((z : Int) < 0) := Int.not_lt.mpr hzpos.le
    rw [if_neg (by simp [hznot])] at h
    obtain ⟨rem, hrem, h⟩ := bind_eq_ok h
    obtain ⟨one, hone, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
    obtain ⟨one1, hone1, h⟩ := bind_eq_ok h
    obtain ⟨hzne, hremv⟩ := i256_rem_euclid_ok hrem
    have honev := i256_from_i32_one hone
    obtain ⟨_, hi1v⟩ := i256_div_ok hi1
    have hb3v := i256_gt_ok hb3
    have hqv := i256_add_ok h
    subst honev hb3v
    have hone1v : one1 = if 0 < Int.emod (x * y) z then 1 else 0 := by
      split_ifs at hone1 with hm
      · simp only [ok.injEq] at hone1; subst hone1; rw [hremv] at hm; simp at hm; simp [hm]
      · simp only [ok.injEq] at hone1; subst hone1; rw [hremv] at hm; simp at hm; simp [hm]
    have htc : q = truncCeil (x * y) z (decide (0 < Int.emod (x * y) z)) := by
      unfold truncCeil
      have heq : (x * y < 0) = (z < 0) := by
        have h1 : ¬ ((x * y : Int) < 0) := Int.not_lt.mpr hrpos.le
        have h2 : ¬ ((z : Int) < 0) := Int.not_lt.mpr hzpos.le
        simp [h1, h2]
      simp only [decide_eq_true_eq, heq, and_true]
      split_ifs at hone1v with hm
      · simp only [hm, ↓reduceIte]
        rw [hqv, hone1v, hi1v]
      · simp only [hm, ↓reduceIte]
        rw [hqv, hone1v, hi1v, Int.add_zero]
    exact htc ▸ truncCeil_isCeilSigned (x * y) z hzne _ (by simp [emod_pos_iff_not_dvd hzne])

theorem i128_scaled_mul_div_floor_isFloorSigned
    {x : Std.I128} {env : soroban_sdk_aeneas_shim.Env} {y z q : Std.I128}
    (hzpos : 0 < z.val)
    (h : i128.scaled_mul_div_floor x env y z = ok q) :
    IsFloorSigned (x.val * y.val) z.val q.val := by
  unfold i128.scaled_mul_div_floor at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  rw [← ho] at h
  cases hmul : I128.checked_mul x y with
  | none =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨ix, hix, h1⟩ := bind_eq_ok h
    obtain ⟨iy, hiy, h2⟩ := bind_eq_ok h1
    obtain ⟨iz, hiz, h3⟩ := bind_eq_ok h2
    obtain ⟨res, hres, h4⟩ := bind_eq_ok h3
    obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h4
    have hixv := i256_from_i128_ok hix
    have hiyv := i256_from_i128_ok hiy
    have hizv := i256_from_i128_ok hiz
    rw [hixv, hiyv, hizv] at hres
    have ho1s := unwrap_optimized_eq_ok h5
    rw [ho1s] at ho1
    have hqv := i256_to_i128_some ho1
    rw [hqv]
    exact i256_mul_div_floor_isFloorSigned hzpos hres
  | some r =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    have ho1s := unwrap_optimized_eq_ok h
    rw [ho1s] at ho1
    have hrv := i128_checked_mul_eq_some hmul
    rw [← hrv]
    exact (i128_div_floor_isFloorSigned (by omega) ho1).2

theorem i128_scaled_mul_div_ceil_isCeilSigned
    {x : Std.I128} {env : soroban_sdk_aeneas_shim.Env} {y z q : Std.I128}
    (hzpos : 0 < z.val)
    (h : i128.scaled_mul_div_ceil x env y z = ok q) :
    IsCeilSigned (x.val * y.val) z.val q.val := by
  unfold i128.scaled_mul_div_ceil at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  rw [← ho] at h
  cases hmul : I128.checked_mul x y with
  | none =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨ix, hix, h1⟩ := bind_eq_ok h
    obtain ⟨iy, hiy, h2⟩ := bind_eq_ok h1
    obtain ⟨iz, hiz, h3⟩ := bind_eq_ok h2
    obtain ⟨res, hres, h4⟩ := bind_eq_ok h3
    obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h4
    have hixv := i256_from_i128_ok hix
    have hiyv := i256_from_i128_ok hiy
    have hizv := i256_from_i128_ok hiz
    rw [hixv, hiyv, hizv] at hres
    have ho1s := unwrap_optimized_eq_ok h5
    rw [ho1s] at ho1
    have hqv := i256_to_i128_some ho1
    rw [hqv]
    exact i256_mul_div_ceil_isCeilSigned hzpos hres
  | some r =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    have ho1s := unwrap_optimized_eq_ok h
    rw [ho1s] at ho1
    have hrv := i128_checked_mul_eq_some hmul
    rw [← hrv]
    exact (i128_div_ceil_isCeilSigned (by omega) ho1).2

theorem i128_soroban_fixed_mul_floor_isFloorSigned
    {x : Std.I128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.I128}
    (hd : 0 < d.val)
    (h : I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor x env y d = ok q) :
    IsFloorSigned (x.val * y.val) d.val q.val :=
  i128_scaled_mul_div_floor_isFloorSigned hd h

theorem i128_soroban_fixed_mul_ceil_isCeilSigned
    {x : Std.I128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.I128}
    (hd : 0 < d.val)
    (h : I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil x env y d = ok q) :
    IsCeilSigned (x.val * y.val) d.val q.val :=
  i128_scaled_mul_div_ceil_isCeilSigned hd h

theorem i128_soroban_fixed_div_floor_isFloorSigned
    {x : Std.I128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.I128}
    (hy : 0 < y.val)
    (h : I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor x env y d = ok q) :
    IsFloorSigned (x.val * d.val) y.val q.val :=
  i128_scaled_mul_div_floor_isFloorSigned hy h

theorem i128_soroban_fixed_div_ceil_isCeilSigned
    {x : Std.I128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.I128}
    (hy : 0 < y.val)
    (h : I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil x env y d = ok q) :
    IsCeilSigned (x.val * d.val) y.val q.val :=
  i128_scaled_mul_div_ceil_isCeilSigned hy h

/-! ## 5. Refutation / direction-mismatch lemma -/

/-- When `d ≠ 0` and `¬ d ∣ n`, floor and ceiling of `n / d` are strictly distinct. -/
theorem isFloorSigned_ne_isCeilSigned_of_not_dvd {n d f c : Int} (_hd : d ≠ 0)
    (hndvd : ¬ d ∣ n) (hf : IsFloorSigned n d f) (hc : IsCeilSigned n d c) :
    f ≠ c := by
  intro heq
  subst heq
  unfold IsFloorSigned at hf
  unfold IsCeilSigned at hc
  split_ifs at hf hc with hpos
  · have hmul : f * d = n := by omega
    exact hndvd ⟨f, by linarith⟩
  · have hmul : f * d = n := by omega
    exact hndvd ⟨f, by linarith⟩

/-- Floor-rounded result cannot satisfy `IsCeilSigned` when `¬ d ∣ n`. -/
theorem isFloorSigned_not_isCeilSigned_of_not_dvd {n d q : Int} (hd : d ≠ 0)
    (hndvd : ¬ d ∣ n) (hf : IsFloorSigned n d q) : ¬ IsCeilSigned n d q :=
  fun hc => isFloorSigned_ne_isCeilSigned_of_not_dvd hd hndvd hf hc rfl

/-- Ceil-rounded result cannot satisfy `IsFloorSigned` when `¬ d ∣ n`. -/
theorem isCeilSigned_not_isFloorSigned_of_not_dvd {n d q : Int} (hd : d ≠ 0)
    (hndvd : ¬ d ∣ n) (hc : IsCeilSigned n d q) : ¬ IsFloorSigned n d q :=
  fun hf => isFloorSigned_ne_isCeilSigned_of_not_dvd hd hndvd hf hc rfl

end SorobanLeanAeneas.FixedPointMathSpecs
