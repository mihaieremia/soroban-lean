import Aeneas
import SorobanLeanAeneas.Audit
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
    have h2 : ¬ (a : Int) < (b : Int) := Int.not_lt.mpr hgt.le
    have h3 : (a : Int) ≠ (b : Int) := Int.ne_of_gt hgt
    simp [h2, h3, Bind.bind] at h
    simp [h1, h]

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

/-- When `0 < d` and `¬ d ∣ n`, `IsFloor` and `IsCeil` are strictly distinct. -/
theorem isFloor_ne_isCeil_of_not_dvd {n d f c : Int} (hd : 0 < d)
    (hndvd : ¬ d ∣ n) (hf : IsFloor n d f) (hc : IsCeil n d c) :
    f ≠ c :=
  isFloorSigned_ne_isCeilSigned_of_not_dvd (Int.ne_of_gt hd) hndvd
    ((isFloorSigned_iff_isFloor hd).mpr hf) ((isCeilSigned_iff_isCeil hd).mpr hc)

/-- Floor-rounded result cannot satisfy `IsCeil` when `0 < d` and `¬ d ∣ n`. -/
theorem isFloor_not_isCeil_of_not_dvd {n d q : Int} (hd : 0 < d)
    (hndvd : ¬ d ∣ n) (hf : IsFloor n d q) : ¬ IsCeil n d q :=
  fun hc => isFloor_ne_isCeil_of_not_dvd hd hndvd hf hc rfl

/-- Ceil-rounded result cannot satisfy `IsFloor` when `0 < d` and `¬ d ∣ n`. -/
theorem isCeil_not_isFloor_of_not_dvd {n d q : Int} (hd : 0 < d)
    (hndvd : ¬ d ∣ n) (hc : IsCeil n d q) : ¬ IsFloor n d q :=
  fun hf => isFloor_ne_isCeil_of_not_dvd hd hndvd hf hc rfl

/-! ## 6. `i256` `SorobanFixedPoint` trait & overflow/div-by-zero specs for `i128` / `i256` -/

theorem i256_soroban_fixed_mul_floor_isFloorSigned
    {x : soroban_sdk_aeneas_shim.I256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.I256} (hd : 0 < d)
    (h : soroban_sdk_aeneas_shim.I256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor
      x env y d = ok q) :
    IsFloorSigned (x * y) d q :=
  i256_mul_div_floor_isFloorSigned hd h

theorem i256_soroban_fixed_mul_ceil_isCeilSigned
    {x : soroban_sdk_aeneas_shim.I256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.I256} (hd : 0 < d)
    (h : soroban_sdk_aeneas_shim.I256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil
      x env y d = ok q) :
    IsCeilSigned (x * y) d q :=
  i256_mul_div_ceil_isCeilSigned hd h

theorem i256_soroban_fixed_div_floor_isFloorSigned
    {x : soroban_sdk_aeneas_shim.I256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.I256} (hy : 0 < y)
    (h : soroban_sdk_aeneas_shim.I256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor
      x env y d = ok q) :
    IsFloorSigned (x * d) y q :=
  i256_mul_div_floor_isFloorSigned hy h

theorem i256_soroban_fixed_div_ceil_isCeilSigned
    {x : soroban_sdk_aeneas_shim.I256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.I256} (hy : 0 < y)
    (h : soroban_sdk_aeneas_shim.I256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil
      x env y d = ok q) :
    IsCeilSigned (x * d) y q :=
  i256_mul_div_ceil_isCeilSigned hy h

theorem i256_lt_eq (a b : soroban_sdk_aeneas_shim.I256) :
    core.cmp.PartialOrd.lt.trait_default
      soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256 a b = ok (decide (a < b)) := by
  unfold core.cmp.PartialOrd.lt.trait_default soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256
    soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256.partial_cmp SdkModels.I256.partial_cmp
  simp only [core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body, compare, compareOfLessAndEq,
    Bind.bind, bind_ok]
  rcases lt_trichotomy (a : Int) (b : Int) with hlt | heq | hgt
  · have h1 : ¬ (b : Int) < (a : Int) := Int.not_lt.mpr hlt.le
    have h2 : (a : Int) ≠ (b : Int) := Int.ne_of_lt hlt
    simp_all
  · simp_all
  · have h1 : ¬ (a : Int) < (b : Int) := Int.not_lt.mpr hgt.le
    have h2 : (a : Int) ≠ (b : Int) := Int.ne_of_gt hgt
    simp_all

theorem i256_le_eq (a b : soroban_sdk_aeneas_shim.I256) :
    core.cmp.PartialOrd.le.trait_default
      soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256 a b = ok (decide (a ≤ b)) := by
  unfold core.cmp.PartialOrd.le.trait_default soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256
    soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256.partial_cmp SdkModels.I256.partial_cmp
  simp only [core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.le_body, compare, compareOfLessAndEq,
    Bind.bind, bind_ok]
  rcases lt_trichotomy (a : Int) (b : Int) with hlt | heq | hgt
  · have h1 : (a : Int) ≤ (b : Int) := hlt.le
    simp_all
  · simp_all
  · have h1 : ¬ (a : Int) ≤ (b : Int) := Int.not_le.mpr hgt
    have h2 : ¬ (a : Int) < (b : Int) := Int.not_lt.mpr hgt.le
    have h3 : (a : Int) ≠ (b : Int) := Int.ne_of_gt hgt
    simp [h1, h2, h3]

theorem i256_gt_eq (a b : soroban_sdk_aeneas_shim.I256) :
    core.cmp.PartialOrd.gt.trait_default
      soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256 a b = ok (decide (a > b)) := by
  unfold core.cmp.PartialOrd.gt.trait_default soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256
    soroban_sdk_aeneas_shim.I256.Insts.CoreCmpPartialOrdI256.partial_cmp SdkModels.I256.partial_cmp
  simp only [core.cmp.PartialOrd.gt.default, core.cmp.PartialOrd.gt_body, compare, compareOfLessAndEq,
    Bind.bind, bind_ok]
  rcases lt_trichotomy (a : Int) (b : Int) with hlt | heq | hgt
  · have h1 : ¬ (a : Int) > (b : Int) := Int.not_lt.mpr hlt.le
    have h2 : (a : Int) ≠ (b : Int) := Int.ne_of_lt hlt
    simp_all
  · simp_all
  · have h1 : (a : Int) > (b : Int) := hgt
    have h2 : (a : Int) ≠ (b : Int) := Int.ne_of_gt hgt
    have h3 : ¬ (a : Int) < (b : Int) := Int.not_lt.mpr hgt.le
    simp_all

theorem i256_mul_div_floor_div_zero
    {env : soroban_sdk_aeneas_shim.Env} {x y : soroban_sdk_aeneas_shim.I256}
    (hfit : SdkModels.I256.InRange (x * y)) :
    i256.mul_div_floor env x y 0 = fail .divisionByZero := by
  have hmul : soroban_sdk_aeneas_shim.I256.mul x y = ok (x * y) := by
    change SdkModels.I256.mul x y = ok (x * y)
    exact (SdkModels.I256.mul_ok_iff x y (x * y)).mpr ⟨hfit, rfl⟩
  have h0 : soroban_sdk_aeneas_shim.I256.from_i32 env 0#i32 = ok (0 : Int) := rfl
  have hcl : soroban_sdk_aeneas_shim.I256.Insts.CoreCloneClone.clone (0 : Int) = ok 0 := rfl
  unfold i256.mul_div_floor
  rw [h0]
  simp only [bind_ok]
  rw [hmul]
  simp only [bind_ok]
  rw [i256_lt_eq]
  simp only [bind_ok]
  by_cases hlt : x * y < 0
  · simp [hlt, soroban_sdk_aeneas_shim.I256.rem_euclid, SdkModels.I256.rem_euclid]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [i256_gt_eq]
    simp only [bind_ok]
    by_cases hgt : 0 < x * y
    · have hgt' : decide (x * y > 0) = true := decide_eq_true hgt
      simp only [hgt', ↓reduceIte]
      rw [hcl]
      simp only [bind_ok]
      rw [i256_lt_eq]
      simp [soroban_sdk_aeneas_shim.I256.div, SdkModels.I256.div]
    · have hgt' : decide (x * y > 0) = false := decide_eq_false (by show ¬ x * y > 0; omega)
      simp [hgt', soroban_sdk_aeneas_shim.I256.div, SdkModels.I256.div]

theorem i256_mul_div_ceil_div_zero
    {env : soroban_sdk_aeneas_shim.Env} {x y : soroban_sdk_aeneas_shim.I256}
    (hfit : SdkModels.I256.InRange (x * y)) :
    i256.mul_div_ceil env x y 0 = fail .divisionByZero := by
  have hmul : soroban_sdk_aeneas_shim.I256.mul x y = ok (x * y) := by
    change SdkModels.I256.mul x y = ok (x * y)
    exact (SdkModels.I256.mul_ok_iff x y (x * y)).mpr ⟨hfit, rfl⟩
  have h0 : soroban_sdk_aeneas_shim.I256.from_i32 env 0#i32 = ok (0 : Int) := rfl
  have hcl : soroban_sdk_aeneas_shim.I256.Insts.CoreCloneClone.clone (0 : Int) = ok 0 := rfl
  unfold i256.mul_div_ceil
  rw [h0]
  simp only [bind_ok]
  rw [hmul]
  simp only [bind_ok]
  rw [i256_le_eq]
  simp only [bind_ok]
  by_cases hle : x * y ≤ 0
  · simp [hle, soroban_sdk_aeneas_shim.I256.div, SdkModels.I256.div]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [i256_gt_eq]
    simp only [bind_ok]
    have hgt : decide (x * y > 0) = true := decide_eq_true (Int.lt_of_not_ge hle)
    simp only [hgt, ↓reduceIte]
    rw [hcl]
    simp only [bind_ok]
    rw [i256_lt_eq]
    simp [soroban_sdk_aeneas_shim.I256.rem_euclid, SdkModels.I256.rem_euclid]

theorem i256_mul_div_floor_mul_overflow
    {env : soroban_sdk_aeneas_shim.Env} {x y z : soroban_sdk_aeneas_shim.I256}
    (hov : ¬ SdkModels.I256.InRange (x * y)) :
    i256.mul_div_floor env x y z = fail .integerOverflow := by
  have hmul : soroban_sdk_aeneas_shim.I256.mul x y = fail .integerOverflow := by
    change SdkModels.I256.mul x y = fail .integerOverflow
    exact Int256Specs.SdkI256.mul_overflow hov
  simp [i256.mul_div_floor, hmul, show soroban_sdk_aeneas_shim.I256.from_i32 env 0#i32 = ok (0 : Int) from rfl]

theorem i256_mul_div_ceil_mul_overflow
    {env : soroban_sdk_aeneas_shim.Env} {x y z : soroban_sdk_aeneas_shim.I256}
    (hov : ¬ SdkModels.I256.InRange (x * y)) :
    i256.mul_div_ceil env x y z = fail .integerOverflow := by
  have hmul : soroban_sdk_aeneas_shim.I256.mul x y = fail .integerOverflow := by
    change SdkModels.I256.mul x y = fail .integerOverflow
    exact Int256Specs.SdkI256.mul_overflow hov
  simp [i256.mul_div_ceil, hmul, show soroban_sdk_aeneas_shim.I256.from_i32 env 0#i32 = ok (0 : Int) from rfl]

theorem i128_div_floor_div_zero (r : Std.I128) :
    i128.div_floor r 0#i128 = ok none := by
  have hrem0 : core.num.I128.checked_rem_euclid r 0#i128 = ok none := by
    simp [core.num.I128.checked_rem_euclid]
  have hdiv0 : I128.checked_div r 0#i128 = none := by
    have hs := I128.checked_div_bv_spec r 0#i128
    cases hc : core.num.checked_div_IScalar r 0#i128 with
    | none => exact hc
    | some z => rw [hc] at hs; exact absurd rfl hs.1
  unfold i128.div_floor
  split_ifs
  · simp [hrem0, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · simp [hrem0, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · simp [hdiv0]
  · simp [hdiv0]

theorem i128_div_ceil_div_zero (r : Std.I128) :
    i128.div_ceil r 0#i128 = ok none := by
  have hrem0 : core.num.I128.checked_rem_euclid r 0#i128 = ok none := by
    simp [core.num.I128.checked_rem_euclid]
  have hdiv0 : I128.checked_div r 0#i128 = none := by
    have hs := I128.checked_div_bv_spec r 0#i128
    cases hc : core.num.checked_div_IScalar r 0#i128 with
    | none => exact hc
    | some z => rw [hc] at hs; exact absurd rfl hs.1
  unfold i128.div_ceil
  split_ifs
  · simp [hdiv0]
  · simp [hdiv0]
  · simp [hrem0, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · simp [hrem0, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem i128_mul_div_floor_div_zero (x y : Std.I128) :
    i128.mul_div_floor x y 0#i128 = ok none := by
  unfold i128.mul_div_floor
  simp only [lift, bind_pure_comp]
  cases I128.checked_mul x y with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some r =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, i128_div_floor_div_zero]

theorem i128_mul_div_ceil_div_zero (x y : Std.I128) :
    i128.mul_div_ceil x y 0#i128 = ok none := by
  unfold i128.mul_div_ceil
  simp only [lift, bind_pure_comp]
  cases I128.checked_mul x y with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some r =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, i128_div_ceil_div_zero]

theorem i128_scaled_mul_div_floor_div_zero
    (x : Std.I128) (env : soroban_sdk_aeneas_shim.Env) (y : Std.I128) :
    i128.scaled_mul_div_floor x env y 0#i128 = fail .divisionByZero ∨
    i128.scaled_mul_div_floor x env y 0#i128 = fail .panic := by
  unfold i128.scaled_mul_div_floor
  simp only [lift]
  cases I128.checked_mul x y with
  | none =>
    left
    have hx : soroban_sdk_aeneas_shim.I256.from_i128 env x = ok (x.val : Int) := rfl
    have hy : soroban_sdk_aeneas_shim.I256.from_i128 env y = ok (y.val : Int) := rfl
    have hz : soroban_sdk_aeneas_shim.I256.from_i128 env 0#i128 = ok (0 : Int) := rfl
    simp only [bind_ok]
    rw [hx, hy, hz]
    simp only [bind_ok]
    rw [i256_mul_div_floor_div_zero (SdkModels.I256.i128_mul_fits_i256 x y)]
    simp
  | some r =>
    right
    simp only [bind_ok]
    rw [i128_div_floor_div_zero r]
    simp [core.option.Option.Insts.Soroban_sdk_aeneas_shimUnwrapUnwrapOptimized.unwrap_optimized]

theorem i128_scaled_mul_div_ceil_div_zero
    (x : Std.I128) (env : soroban_sdk_aeneas_shim.Env) (y : Std.I128) :
    i128.scaled_mul_div_ceil x env y 0#i128 = fail .divisionByZero ∨
    i128.scaled_mul_div_ceil x env y 0#i128 = fail .panic := by
  unfold i128.scaled_mul_div_ceil
  simp only [lift]
  cases I128.checked_mul x y with
  | none =>
    left
    have hx : soroban_sdk_aeneas_shim.I256.from_i128 env x = ok (x.val : Int) := rfl
    have hy : soroban_sdk_aeneas_shim.I256.from_i128 env y = ok (y.val : Int) := rfl
    have hz : soroban_sdk_aeneas_shim.I256.from_i128 env 0#i128 = ok (0 : Int) := rfl
    simp only [bind_ok]
    rw [hx, hy, hz]
    simp only [bind_ok]
    rw [i256_mul_div_ceil_div_zero (SdkModels.I256.i128_mul_fits_i256 x y)]
    simp
  | some r =>
    right
    simp only [bind_ok]
    rw [i128_div_ceil_div_zero r]
    simp [core.option.Option.Insts.Soroban_sdk_aeneas_shimUnwrapUnwrapOptimized.unwrap_optimized]

/-! ## 7. Extracted `u256` `mul_div_floor` / `mul_div_ceil` & `SorobanFixedPoint` -/

private theorem u256_checked_ok {v : Nat} {r : soroban_sdk_aeneas_shim.U256}
    (h : SdkModels.U256.checked v = ok r) : v < 2^256 ∧ r = v := by
  unfold SdkModels.U256.checked at h
  split_ifs at h with hr
  · simp only [ok.injEq] at h; exact ⟨hr, h.symm⟩
  · simp at h

private theorem u256_from_u32_ok {env : soroban_sdk_aeneas_shim.Env} {u : Std.U32}
    {r : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.from_u32 env u = ok r) : r = u.val := by
  unfold soroban_sdk_aeneas_shim.U256.from_u32 SdkModels.U256.from_u32 at h
  simp only [ok.injEq] at h; exact h.symm

private theorem u256_from_u128_ok {env : soroban_sdk_aeneas_shim.Env} {u : Std.U128}
    {r : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.from_u128 env u = ok r) : r = u.val := by
  unfold soroban_sdk_aeneas_shim.U256.from_u128 SdkModels.U256.from_u128 at h
  simp only [ok.injEq] at h; exact h.symm

private theorem u256_to_u128_some {v : soroban_sdk_aeneas_shim.U256} {q : Std.U128}
    (h : soroban_sdk_aeneas_shim.U256.to_u128 v = ok (some q)) : q.val = v := by
  unfold soroban_sdk_aeneas_shim.U256.to_u128 SdkModels.U256.to_u128 at h
  simp only [ok.injEq] at h
  have hspec := UScalar.tryMkOpt_eq .U128 v
  rw [h] at hspec
  exact hspec.1

private theorem u256_mul_ok {a b r : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.mul a b = ok r) : a * b < 2^256 ∧ r = a * b :=
  u256_checked_ok h

private theorem u256_add_ok {a b r : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.add a b = ok r) : a + b < 2^256 ∧ r = a + b :=
  u256_checked_ok h

private theorem u256_div_ok {a b r : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.div a b = ok r) : b ≠ 0 ∧ r = a / b := by
  unfold soroban_sdk_aeneas_shim.U256.div SdkModels.U256.div at h
  split_ifs at h with hb
  · simp at h
  · simp only [ok.injEq] at h; exact ⟨hb, h.symm⟩

private theorem u256_rem_euclid_ok {a b r : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.rem_euclid a b = ok r) : b ≠ 0 ∧ r = a % b := by
  unfold soroban_sdk_aeneas_shim.U256.rem_euclid SdkModels.U256.rem_euclid at h
  split_ifs at h with hb
  · simp at h
  · simp only [ok.injEq] at h; exact ⟨hb, h.symm⟩

private theorem u256_gt_ok {a b : soroban_sdk_aeneas_shim.U256} {res : Bool}
    (h : core.cmp.PartialOrd.gt.trait_default
      soroban_sdk_aeneas_shim.U256.Insts.CoreCmpPartialOrdU256 a b = ok res) :
    res = decide (a > b) := by
  unfold core.cmp.PartialOrd.gt.trait_default soroban_sdk_aeneas_shim.U256.Insts.CoreCmpPartialOrdU256
    soroban_sdk_aeneas_shim.U256.Insts.CoreCmpPartialOrdU256.partial_cmp SdkModels.U256.partial_cmp at h
  simp only [core.cmp.PartialOrd.gt.default, core.cmp.PartialOrd.gt_body, compare, compareOfLessAndEq] at h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h1 : ¬ a > b := Nat.not_lt.mpr hlt.le
    have h2 : a ≠ b := Nat.ne_of_lt hlt
    simp_all
  · simp_all
  · have h1 : a > b := hgt
    have h2 : a ≠ b := Nat.ne_of_gt hgt
    have h3 : ¬ a < b := Nat.not_lt.mpr hgt.le
    simp_all

private theorem u256_gt_eq (a b : soroban_sdk_aeneas_shim.U256) :
    core.cmp.PartialOrd.gt.trait_default
      soroban_sdk_aeneas_shim.U256.Insts.CoreCmpPartialOrdU256 a b = ok (decide (a > b)) := by
  unfold core.cmp.PartialOrd.gt.trait_default soroban_sdk_aeneas_shim.U256.Insts.CoreCmpPartialOrdU256
    soroban_sdk_aeneas_shim.U256.Insts.CoreCmpPartialOrdU256.partial_cmp SdkModels.U256.partial_cmp
  simp only [core.cmp.PartialOrd.gt.default, core.cmp.PartialOrd.gt_body, compare, compareOfLessAndEq,
    Bind.bind, bind_ok]
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h1 : ¬ a > b := Nat.not_lt.mpr hlt.le
    have h2 : a ≠ b := Nat.ne_of_lt hlt
    simp_all
  · simp_all
  · have h1 : a > b := hgt
    have h2 : a ≠ b := Nat.ne_of_gt hgt
    have h3 : ¬ a < b := Nat.not_lt.mpr hgt.le
    simp_all

private theorem nat_div_isFloor {n d : Nat} (hd : 0 < d) :
    IsFloor (n : Int) (d : Int) ((n / d : Nat) : Int) := by
  have hdI : (0 : Int) < (d : Int) := by omega
  have h := ediv_isFloor (n : Int) hdI
  simpa using h

private theorem nat_ceil_adjust_isCeil {n d : Nat} (hd : 0 < d) :
    IsCeil (n : Int) (d : Int) (((n / d + if 0 < n % d then 1 else 0 : Nat) : Int)) := by
  have hsum : (n / d) * d + n % d = n := Nat.div_add_mod' n d
  have hlt : n % d < d := Nat.mod_lt n hd
  have hsumI : (↑(n / d) : Int) * ↑d + ↑(n % d) = ↑n := by exact_mod_cast hsum
  have hltI : (↑(n % d) : Int) < ↑d := by exact_mod_cast hlt
  have hdI : (0 : Int) < ↑d := by omega
  unfold IsCeil
  by_cases hrem : 0 < n % d
  · simp only [hrem, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hremI : (0 : Int) < ↑(n % d) := by omega
    constructor <;> nlinarith
  · have hrem0 : n % d = 0 := by omega
    simp only [hrem, ↓reduceIte, Nat.add_zero]
    have hremI : (↑(n % d) : Int) = 0 := by omega
    constructor <;> nlinarith

theorem u256_mul_div_floor_isFloor
    {x y z q : soroban_sdk_aeneas_shim.U256}
    (h : u256.mul_div_floor x y z = ok q) :
    z ≠ 0 ∧ x * y < 2^256 ∧ IsFloor ((x : Int) * (y : Int)) (z : Int) (q : Int) := by
  unfold u256.mul_div_floor at h
  obtain ⟨u, hu, hdiv⟩ := bind_eq_ok h
  obtain ⟨hfit, rfl⟩ := u256_mul_ok hu
  obtain ⟨hz, rfl⟩ := u256_div_ok hdiv
  refine ⟨hz, hfit, ?_⟩
  simpa [Nat.cast_mul] using nat_div_isFloor (n := x * y) (Nat.pos_of_ne_zero hz)

theorem u256_mul_div_floor_isFloorSigned
    {x y z q : soroban_sdk_aeneas_shim.U256}
    (h : u256.mul_div_floor x y z = ok q) :
    z ≠ 0 ∧ IsFloorSigned ((x : Int) * (y : Int)) (z : Int) (q : Int) := by
  obtain ⟨hz, _, hf⟩ := u256_mul_div_floor_isFloor h
  have hzpos : 0 < z := Nat.pos_of_ne_zero hz
  exact ⟨hz, (isFloorSigned_iff_isFloor (Int.natCast_pos.mpr hzpos)).mpr hf⟩

theorem u256_mul_div_floor_div_zero {x y : soroban_sdk_aeneas_shim.U256}
    (hfit : x * y < 2^256) :
    u256.mul_div_floor x y 0 = fail .divisionByZero := by
  have hmul : soroban_sdk_aeneas_shim.U256.mul x y = ok (x * y) := by
    change SdkModels.U256.mul x y = ok (x * y)
    exact (SdkModels.U256.mul_ok_iff x y (x * y)).mpr ⟨hfit, rfl⟩
  simp [u256.mul_div_floor, hmul, soroban_sdk_aeneas_shim.U256.div, SdkModels.U256.div]

theorem u256_mul_div_floor_mul_overflow {x y z : soroban_sdk_aeneas_shim.U256}
    (hov : 2^256 ≤ x * y) :
    u256.mul_div_floor x y z = fail .integerOverflow := by
  have hmul : soroban_sdk_aeneas_shim.U256.mul x y = fail .integerOverflow := by
    change SdkModels.U256.mul x y = fail .integerOverflow
    exact Int256Specs.SdkU256.mul_overflow (by unfold SdkModels.U256.InRange; exact Nat.not_lt.mpr hov)
  simp [u256.mul_div_floor, hmul]

theorem u256_mul_div_ceil_isCeil
    {env : soroban_sdk_aeneas_shim.Env} {x y z q : soroban_sdk_aeneas_shim.U256}
    (h : u256.mul_div_ceil env x y z = ok q) :
    z ≠ 0 ∧ x * y < 2^256 ∧ IsCeil ((x : Int) * (y : Int)) (z : Int) (q : Int) := by
  unfold u256.mul_div_ceil at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨rem, hrem, h⟩ := bind_eq_ok h
  obtain ⟨zero, hzero, h⟩ := bind_eq_ok h
  obtain ⟨one, hone, h⟩ := bind_eq_ok h
  obtain ⟨u, hu, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨one1, hone1, hadd⟩ := bind_eq_ok h
  obtain ⟨hfit, rfl⟩ := u256_mul_ok hr
  obtain ⟨hz, rfl⟩ := u256_rem_euclid_ok hrem
  have hz0 : zero = 0 := by simpa using u256_from_u32_ok hzero
  have ho1 : one = 1 := by simpa using u256_from_u32_ok hone
  obtain ⟨_, rfl⟩ := u256_div_ok hu
  have hbv := u256_gt_ok hb
  obtain ⟨_, rfl⟩ := u256_add_ok hadd
  subst hz0 ho1 hbv
  have hone1v : one1 = if 0 < (x * y) % z then 1 else 0 := by
    split_ifs at hone1 with hm
    · simp only [ok.injEq] at hone1; subst hone1; have : 0 < (x * y) % z := of_decide_eq_true hm; simp [this]
    · simp only [ok.injEq] at hone1; subst hone1
      have : ¬ 0 < (x * y) % z := fun hpos => hm (decide_eq_true hpos)
      simp [this]
  rw [hone1v]
  refine ⟨hz, hfit, ?_⟩
  simpa [Nat.cast_mul] using nat_ceil_adjust_isCeil (n := x * y) (Nat.pos_of_ne_zero hz)

theorem u256_mul_div_ceil_isCeilSigned
    {env : soroban_sdk_aeneas_shim.Env} {x y z q : soroban_sdk_aeneas_shim.U256}
    (h : u256.mul_div_ceil env x y z = ok q) :
    z ≠ 0 ∧ IsCeilSigned ((x : Int) * (y : Int)) (z : Int) (q : Int) := by
  obtain ⟨hz, _, hc⟩ := u256_mul_div_ceil_isCeil h
  have hzpos : 0 < z := Nat.pos_of_ne_zero hz
  exact ⟨hz, (isCeilSigned_iff_isCeil (Int.natCast_pos.mpr hzpos)).mpr hc⟩

theorem u256_mul_div_ceil_div_zero
    {env : soroban_sdk_aeneas_shim.Env} {x y : soroban_sdk_aeneas_shim.U256}
    (hfit : x * y < 2^256) :
    u256.mul_div_ceil env x y 0 = fail .divisionByZero := by
  have hmul : soroban_sdk_aeneas_shim.U256.mul x y = ok (x * y) := by
    change SdkModels.U256.mul x y = ok (x * y)
    exact (SdkModels.U256.mul_ok_iff x y (x * y)).mpr ⟨hfit, rfl⟩
  simp [u256.mul_div_ceil, hmul, soroban_sdk_aeneas_shim.U256.rem_euclid, SdkModels.U256.rem_euclid]

theorem u256_mul_div_ceil_mul_overflow
    {env : soroban_sdk_aeneas_shim.Env} {x y z : soroban_sdk_aeneas_shim.U256}
    (hov : 2^256 ≤ x * y) :
    u256.mul_div_ceil env x y z = fail .integerOverflow := by
  have hmul : soroban_sdk_aeneas_shim.U256.mul x y = fail .integerOverflow := by
    change SdkModels.U256.mul x y = fail .integerOverflow
    exact Int256Specs.SdkU256.mul_overflow (by unfold SdkModels.U256.InRange; exact Nat.not_lt.mpr hov)
  simp [u256.mul_div_ceil, hmul]

theorem u256_mul_div_ceil_add_overflow
    {env : soroban_sdk_aeneas_shim.Env} {x y z : soroban_sdk_aeneas_shim.U256}
    (hfit : x * y < 2^256) (hz : z ≠ 0)
    (hov : 2^256 ≤ (x * y) / z + if 0 < (x * y) % z then 1 else 0) :
    u256.mul_div_ceil env x y z = fail .integerOverflow := by
  have hmul : soroban_sdk_aeneas_shim.U256.mul x y = ok (x * y) := by
    change SdkModels.U256.mul x y = ok (x * y)
    exact (SdkModels.U256.mul_ok_iff x y (x * y)).mpr ⟨hfit, rfl⟩
  have hrem : soroban_sdk_aeneas_shim.U256.rem_euclid (x * y) z = ok ((x * y) % z) := by
    simp [soroban_sdk_aeneas_shim.U256.rem_euclid, SdkModels.U256.rem_euclid, hz]
  have hdiv : soroban_sdk_aeneas_shim.U256.div (x * y) z = ok ((x * y) / z) := by
    simp [soroban_sdk_aeneas_shim.U256.div, SdkModels.U256.div, hz]
  have hz0 : soroban_sdk_aeneas_shim.U256.from_u32 env 0#u32 = ok 0 := rfl
  have ho1 : soroban_sdk_aeneas_shim.U256.from_u32 env 1#u32 = ok 1 := rfl
  unfold u256.mul_div_ceil
  rw [hmul]
  simp only [bind_ok]
  rw [hrem]
  simp only [bind_ok]
  rw [hz0, ho1, hdiv]
  simp only [bind_ok]
  rw [u256_gt_eq]
  simp only [bind_ok]
  by_cases hp : 0 < (x * y) % z
  · have hdt : decide ((x * y) % z > 0) = true := decide_eq_true hp
    simp only [hdt, ↓reduceIte, bind_ok]
    change SdkModels.U256.add ((x * y) / z) 1 = fail .integerOverflow
    exact Int256Specs.SdkU256.add_overflow (by
      unfold SdkModels.U256.InRange
      simp [hp] at hov
      omega)
  · have hdf : decide ((x * y) % z > 0) = false := decide_eq_false hp
    simp only [hdf, Bool.false_eq_true, ↓reduceIte, bind_ok]
    change SdkModels.U256.add ((x * y) / z) 0 = fail .integerOverflow
    exact Int256Specs.SdkU256.add_overflow (by
      unfold SdkModels.U256.InRange
      simp [hp] at hov
      rw [Nat.add_zero]
      exact Nat.not_lt.mpr hov)

theorem u256_soroban_fixed_mul_floor_isFloor
    {x : soroban_sdk_aeneas_shim.U256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor
      x env y d = ok q) :
    d ≠ 0 ∧ IsFloor ((x : Int) * (y : Int)) (d : Int) (q : Int) :=
  let ⟨hd, _, hf⟩ := u256_mul_div_floor_isFloor h
  ⟨hd, hf⟩

theorem u256_soroban_fixed_mul_floor_isFloorSigned
    {x : soroban_sdk_aeneas_shim.U256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor
      x env y d = ok q) :
    d ≠ 0 ∧ IsFloorSigned ((x : Int) * (y : Int)) (d : Int) (q : Int) :=
  u256_mul_div_floor_isFloorSigned h

theorem u256_soroban_fixed_mul_ceil_isCeil
    {x : soroban_sdk_aeneas_shim.U256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil
      x env y d = ok q) :
    d ≠ 0 ∧ IsCeil ((x : Int) * (y : Int)) (d : Int) (q : Int) :=
  let ⟨hd, _, hc⟩ := u256_mul_div_ceil_isCeil h
  ⟨hd, hc⟩

theorem u256_soroban_fixed_mul_ceil_isCeilSigned
    {x : soroban_sdk_aeneas_shim.U256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil
      x env y d = ok q) :
    d ≠ 0 ∧ IsCeilSigned ((x : Int) * (y : Int)) (d : Int) (q : Int) :=
  u256_mul_div_ceil_isCeilSigned h

theorem u256_soroban_fixed_div_floor_isFloor
    {x : soroban_sdk_aeneas_shim.U256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor
      x env y d = ok q) :
    y ≠ 0 ∧ IsFloor ((x : Int) * (d : Int)) (y : Int) (q : Int) :=
  let ⟨hy, _, hf⟩ := u256_mul_div_floor_isFloor h
  ⟨hy, hf⟩

theorem u256_soroban_fixed_div_floor_isFloorSigned
    {x : soroban_sdk_aeneas_shim.U256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor
      x env y d = ok q) :
    y ≠ 0 ∧ IsFloorSigned ((x : Int) * (d : Int)) (y : Int) (q : Int) :=
  u256_mul_div_floor_isFloorSigned h

theorem u256_soroban_fixed_div_ceil_isCeil
    {x : soroban_sdk_aeneas_shim.U256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil
      x env y d = ok q) :
    y ≠ 0 ∧ IsCeil ((x : Int) * (d : Int)) (y : Int) (q : Int) :=
  let ⟨hy, _, hc⟩ := u256_mul_div_ceil_isCeil h
  ⟨hy, hc⟩

theorem u256_soroban_fixed_div_ceil_isCeilSigned
    {x : soroban_sdk_aeneas_shim.U256} {env : soroban_sdk_aeneas_shim.Env}
    {y d q : soroban_sdk_aeneas_shim.U256}
    (h : soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil
      x env y d = ok q) :
    y ≠ 0 ∧ IsCeilSigned ((x : Int) * (d : Int)) (y : Int) (q : Int) :=
  u256_mul_div_ceil_isCeilSigned h

/-! ## 8. Extracted `u128` `div_ceil`, `mul_div_*`, `scaled_mul_div_*`, `FixedPoint`, & `SorobanFixedPoint` -/

private theorem u128_checked_rem_euclid_eq_some {r z val : Std.U128}
    (h : core.num.U128.checked_rem_euclid r z = ok (some val)) :
    z.val ≠ 0 ∧ val.val = r.val % z.val := by
  unfold core.num.U128.checked_rem_euclid at h
  split_ifs at h with hz
  · simp at h
  · simp only [ok.injEq] at h
    have hspec := UScalar.tryMkOpt_eq .U128 (r.val % z.val)
    rw [h] at hspec
    exact ⟨hz, hspec.1⟩

private theorem u128_checked_div_eq_some {r z q : Std.U128}
    (h : U128.checked_div r z = some q) :
    z.val ≠ 0 ∧ q.val = r.val / z.val := by
  have hspec := U128.checked_div_bv_spec r z
  rw [h] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

private theorem u128_checked_mul_eq_some {x y r : Std.U128}
    (h : U128.checked_mul x y = some r) :
    x.val * y.val ≤ U128.max ∧ r.val = x.val * y.val := by
  have hspec := U128.checked_mul_bv_spec x y
  rw [h] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

private theorem u128_checked_add_eq_some {a b q : Std.U128}
    (h : U128.checked_add a b = some q) :
    a.val + b.val ≤ U128.max ∧ q.val = a.val + b.val := by
  have hspec := U128.checked_add_bv_spec a b
  rw [h] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

private theorem u128_div_eq_ok {r z q : Std.U128} (hz : z.val ≠ 0) (h : r / z = ok q) :
    q.val = r.val / z.val := by
  obtain ⟨q', hq', hqv, _⟩ := UScalar.div_bv_spec r hz
  rw [hq'] at h
  simp only [ok.injEq] at h
  subst h
  simpa using hqv

theorem u128_div_ceil_isCeil {r z q : Std.U128}
    (h : u128.div_ceil r z = ok (some q)) :
    z.val ≠ 0 ∧ IsCeil (r.val : Int) (z.val : Int) (q.val : Int) := by
  unfold u128.div_ceil at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
  cases cf with
  | Break res => exact absurd h2 (option_from_residual_ne_some res q)
  | Continue rem =>
    have hro := option_try_branch_some hcf
    subst hro
    obtain ⟨hz, hrem⟩ := u128_checked_rem_euclid_eq_some ho
    obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
    simp only [ok.injEq] at h4
    obtain ⟨_, hq⟩ := u128_checked_add_eq_some h4
    have hidiv := u128_div_eq_ok hz hi
    have hi1v : i1.val = if 0 < r.val % z.val then 1 else 0 := by
      split_ifs at hi1 with hpos
      · simp only [ok.injEq] at hi1; subst hi1; have : 0 < rem.val := hpos; rw [hrem] at this; simp [this]
      · simp only [ok.injEq] at hi1; subst hi1; have : ¬ 0 < rem.val := hpos; rw [hrem] at this; simp [this]
    have hqv : q.val = r.val / z.val + if 0 < r.val % z.val then 1 else 0 := by
      rw [hq, hidiv, hi1v]
    refine ⟨hz, ?_⟩
    rw [hqv]
    exact nat_ceil_adjust_isCeil (n := r.val) (Nat.pos_of_ne_zero hz)

theorem u128_div_ceil_isCeilSigned {r z q : Std.U128}
    (h : u128.div_ceil r z = ok (some q)) :
    z.val ≠ 0 ∧ IsCeilSigned (r.val : Int) (z.val : Int) (q.val : Int) :=
  let ⟨hz, hc⟩ := u128_div_ceil_isCeil h
  ⟨hz, (isCeilSigned_iff_isCeil (by omega : (0 : Int) < (z.val : Int))).mpr hc⟩

theorem u128_div_ceil_div_zero (r : Std.U128) :
    u128.div_ceil r 0#u128 = ok none := by
  simp [u128.div_ceil, core.num.U128.checked_rem_euclid,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem u128_mul_div_floor_isFloor {x y z q : Std.U128}
    (h : u128.mul_div_floor x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsFloor ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) := by
  unfold u128.mul_div_floor at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  subst ho
  cases cf with
  | Break res => exact absurd h (option_from_residual_ne_some res q)
  | Continue val =>
    have hvo := option_try_branch_some hcf
    obtain ⟨_, hval⟩ := u128_checked_mul_eq_some hvo
    simp only [ok.injEq] at h
    obtain ⟨hz, hq⟩ := u128_checked_div_eq_some h
    refine ⟨hz, ?_⟩
    rw [hq, hval]
    simpa [Nat.cast_mul] using nat_div_isFloor (n := x.val * y.val) (Nat.pos_of_ne_zero hz)

theorem u128_mul_div_floor_isFloorSigned {x y z q : Std.U128}
    (h : u128.mul_div_floor x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsFloorSigned ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) :=
  let ⟨hz, hf⟩ := u128_mul_div_floor_isFloor h
  ⟨hz, (isFloorSigned_iff_isFloor (by omega : (0 : Int) < (z.val : Int))).mpr hf⟩

theorem u128_mul_div_floor_div_zero (x y : Std.U128) :
    u128.mul_div_floor x y 0#u128 = ok none := by
  unfold u128.mul_div_floor
  simp only [lift]
  cases U128.checked_mul x y with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some r =>
    have hdiv0 : U128.checked_div r 0#u128 = none := by
      have hs := U128.checked_div_bv_spec r 0#u128
      cases hc : U128.checked_div r 0#u128 with
      | none => exact hc
      | some z => rw [hc] at hs; exact absurd rfl hs.1
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, hdiv0]

theorem u128_mul_div_floor_mul_overflow {x y : Std.U128} (z : Std.U128)
    (hov : U128.max < x.val * y.val) :
    u128.mul_div_floor x y z = ok none := by
  have hmul : U128.checked_mul x y = none := by
    have hs := U128.checked_mul_bv_spec x y
    cases hm : U128.checked_mul x y with
    | none => rfl
    | some r => rw [hm] at hs; omega
  simp [u128.mul_div_floor, lift, hmul, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem u128_mul_div_ceil_isCeil {x y z q : Std.U128}
    (h : u128.mul_div_ceil x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsCeil ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) := by
  unfold u128.mul_div_ceil at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  subst ho
  cases cf with
  | Break res => exact absurd h (option_from_residual_ne_some res q)
  | Continue val =>
    have hvo := option_try_branch_some hcf
    obtain ⟨_, hval⟩ := u128_checked_mul_eq_some hvo
    obtain ⟨hz, hc⟩ := u128_div_ceil_isCeil h
    rw [hval] at hc
    exact ⟨hz, by simpa [Nat.cast_mul] using hc⟩

theorem u128_mul_div_ceil_isCeilSigned {x y z q : Std.U128}
    (h : u128.mul_div_ceil x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsCeilSigned ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) :=
  let ⟨hz, hc⟩ := u128_mul_div_ceil_isCeil h
  ⟨hz, (isCeilSigned_iff_isCeil (by omega : (0 : Int) < (z.val : Int))).mpr hc⟩

theorem u128_mul_div_ceil_div_zero (x y : Std.U128) :
    u128.mul_div_ceil x y 0#u128 = ok none := by
  unfold u128.mul_div_ceil
  simp only [lift]
  cases U128.checked_mul x y with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some r =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, u128_div_ceil_div_zero]

theorem u128_mul_div_ceil_mul_overflow {x y : Std.U128} (z : Std.U128)
    (hov : U128.max < x.val * y.val) :
    u128.mul_div_ceil x y z = ok none := by
  have hmul : U128.checked_mul x y = none := by
    have hs := U128.checked_mul_bv_spec x y
    cases hm : U128.checked_mul x y with
    | none => rfl
    | some r => rw [hm] at hs; omega
  simp [u128.mul_div_ceil, lift, hmul, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem u128_fixed_mul_floor_isFloor {x y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor x y d = ok (some q)) :
    d.val ≠ 0 ∧ IsFloor ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u128_mul_div_floor_isFloor h

theorem u128_fixed_mul_floor_isFloorSigned {x y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor x y d = ok (some q)) :
    d.val ≠ 0 ∧ IsFloorSigned ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u128_mul_div_floor_isFloorSigned h

theorem u128_fixed_mul_ceil_isCeil {x y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil x y d = ok (some q)) :
    d.val ≠ 0 ∧ IsCeil ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u128_mul_div_ceil_isCeil h

theorem u128_fixed_mul_ceil_isCeilSigned {x y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil x y d = ok (some q)) :
    d.val ≠ 0 ∧ IsCeilSigned ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u128_mul_div_ceil_isCeilSigned h

theorem u128_fixed_div_floor_isFloor {x y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor x y d = ok (some q)) :
    y.val ≠ 0 ∧ IsFloor ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u128_mul_div_floor_isFloor h

theorem u128_fixed_div_floor_isFloorSigned {x y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor x y d = ok (some q)) :
    y.val ≠ 0 ∧ IsFloorSigned ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u128_mul_div_floor_isFloorSigned h

theorem u128_fixed_div_ceil_isCeil {x y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil x y d = ok (some q)) :
    y.val ≠ 0 ∧ IsCeil ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u128_mul_div_ceil_isCeil h

theorem u128_fixed_div_ceil_isCeilSigned {x y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil x y d = ok (some q)) :
    y.val ≠ 0 ∧ IsCeilSigned ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u128_mul_div_ceil_isCeilSigned h

theorem u128_scaled_mul_div_floor_isFloor
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y z q : Std.U128}
    (h : u128.scaled_mul_div_floor x env y z = ok q) :
    z.val ≠ 0 ∧ IsFloor ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) := by
  unfold u128.scaled_mul_div_floor at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  rw [← ho] at h
  cases hmul : U128.checked_mul x y with
  | none =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨ux, hux, h1⟩ := bind_eq_ok h
    obtain ⟨uy, huy, h2⟩ := bind_eq_ok h1
    obtain ⟨uz, huz, h3⟩ := bind_eq_ok h2
    obtain ⟨res, hres, h4⟩ := bind_eq_ok h3
    obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h4
    have huxv := u256_from_u128_ok hux
    have huyv := u256_from_u128_ok huy
    have huzv := u256_from_u128_ok huz
    rw [huxv, huyv, huzv] at hres
    have ho1s := unwrap_optimized_eq_ok h5
    rw [ho1s] at ho1
    have hqv := u256_to_u128_some ho1
    rw [hqv]
    obtain ⟨hz, _, hf⟩ := u256_mul_div_floor_isFloor hres
    exact ⟨hz, hf⟩
  | some r =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h
    simp only [lift, ok.injEq] at ho1
    have ho1s := unwrap_optimized_eq_ok h5
    rw [← ho1] at ho1s
    obtain ⟨hz, hq⟩ := u128_checked_div_eq_some ho1s
    obtain ⟨_, hr⟩ := u128_checked_mul_eq_some hmul
    refine ⟨hz, ?_⟩
    rw [hq, hr]
    simpa [Nat.cast_mul] using nat_div_isFloor (n := x.val * y.val) (Nat.pos_of_ne_zero hz)

theorem u128_scaled_mul_div_floor_isFloorSigned
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y z q : Std.U128}
    (h : u128.scaled_mul_div_floor x env y z = ok q) :
    z.val ≠ 0 ∧ IsFloorSigned ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) :=
  let ⟨hz, hf⟩ := u128_scaled_mul_div_floor_isFloor h
  ⟨hz, (isFloorSigned_iff_isFloor (by omega : (0 : Int) < (z.val : Int))).mpr hf⟩

theorem u128_scaled_mul_div_ceil_isCeil
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y z q : Std.U128}
    (h : u128.scaled_mul_div_ceil x env y z = ok q) :
    z.val ≠ 0 ∧ IsCeil ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) := by
  unfold u128.scaled_mul_div_ceil at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  rw [← ho] at h
  cases hmul : U128.checked_mul x y with
  | none =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨ux, hux, h1⟩ := bind_eq_ok h
    obtain ⟨uy, huy, h2⟩ := bind_eq_ok h1
    obtain ⟨uz, huz, h3⟩ := bind_eq_ok h2
    obtain ⟨res, hres, h4⟩ := bind_eq_ok h3
    obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h4
    have huxv := u256_from_u128_ok hux
    have huyv := u256_from_u128_ok huy
    have huzv := u256_from_u128_ok huz
    rw [huxv, huyv, huzv] at hres
    have ho1s := unwrap_optimized_eq_ok h5
    rw [ho1s] at ho1
    have hqv := u256_to_u128_some ho1
    rw [hqv]
    obtain ⟨hz, _, hc⟩ := u256_mul_div_ceil_isCeil hres
    exact ⟨hz, hc⟩
  | some r =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h
    have ho1s := unwrap_optimized_eq_ok h5
    rw [ho1s] at ho1
    obtain ⟨_, hr⟩ := u128_checked_mul_eq_some hmul
    obtain ⟨hz, hc⟩ := u128_div_ceil_isCeil ho1
    rw [hr] at hc
    exact ⟨hz, by simpa [Nat.cast_mul] using hc⟩

theorem u128_scaled_mul_div_ceil_isCeilSigned
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y z q : Std.U128}
    (h : u128.scaled_mul_div_ceil x env y z = ok q) :
    z.val ≠ 0 ∧ IsCeilSigned ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) :=
  let ⟨hz, hc⟩ := u128_scaled_mul_div_ceil_isCeil h
  ⟨hz, (isCeilSigned_iff_isCeil (by omega : (0 : Int) < (z.val : Int))).mpr hc⟩

theorem u128_scaled_mul_div_floor_div_zero
    (x : Std.U128) (env : soroban_sdk_aeneas_shim.Env) (y : Std.U128) :
    u128.scaled_mul_div_floor x env y 0#u128 = fail .divisionByZero ∨
    u128.scaled_mul_div_floor x env y 0#u128 = fail .panic := by
  unfold u128.scaled_mul_div_floor
  simp only [lift]
  cases U128.checked_mul x y with
  | none =>
    left
    have hx : soroban_sdk_aeneas_shim.U256.from_u128 env x = ok x.val := rfl
    have hy : soroban_sdk_aeneas_shim.U256.from_u128 env y = ok y.val := rfl
    have hz : soroban_sdk_aeneas_shim.U256.from_u128 env 0#u128 = ok 0 := rfl
    simp only [bind_ok]
    rw [hx, hy, hz]
    simp only [bind_ok]
    rw [u256_mul_div_floor_div_zero (SdkModels.U256.u128_mul_fits_u256 x y)]
    simp
  | some r =>
    right
    have hdiv0 : U128.checked_div r 0#u128 = none := by
      have hs := U128.checked_div_bv_spec r 0#u128
      cases hc : U128.checked_div r 0#u128 with
      | none => exact hc
      | some z => rw [hc] at hs; exact absurd rfl hs.1
    simp [hdiv0, core.option.Option.Insts.Soroban_sdk_aeneas_shimUnwrapUnwrapOptimized.unwrap_optimized]

theorem u128_scaled_mul_div_ceil_div_zero
    (x : Std.U128) (env : soroban_sdk_aeneas_shim.Env) (y : Std.U128) :
    u128.scaled_mul_div_ceil x env y 0#u128 = fail .divisionByZero ∨
    u128.scaled_mul_div_ceil x env y 0#u128 = fail .panic := by
  unfold u128.scaled_mul_div_ceil
  simp only [lift]
  cases U128.checked_mul x y with
  | none =>
    left
    have hx : soroban_sdk_aeneas_shim.U256.from_u128 env x = ok x.val := rfl
    have hy : soroban_sdk_aeneas_shim.U256.from_u128 env y = ok y.val := rfl
    have hz : soroban_sdk_aeneas_shim.U256.from_u128 env 0#u128 = ok 0 := rfl
    simp only [bind_ok]
    rw [hx, hy, hz]
    simp only [bind_ok]
    rw [u256_mul_div_ceil_div_zero (SdkModels.U256.u128_mul_fits_u256 x y)]
    simp
  | some r =>
    right
    simp only [bind_ok]
    rw [u128_div_ceil_div_zero r]
    simp [core.option.Option.Insts.Soroban_sdk_aeneas_shimUnwrapUnwrapOptimized.unwrap_optimized]

theorem u128_soroban_fixed_mul_floor_isFloor
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor x env y d = ok q) :
    d.val ≠ 0 ∧ IsFloor ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u128_scaled_mul_div_floor_isFloor h

theorem u128_soroban_fixed_mul_floor_isFloorSigned
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor x env y d = ok q) :
    d.val ≠ 0 ∧ IsFloorSigned ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u128_scaled_mul_div_floor_isFloorSigned h

theorem u128_soroban_fixed_mul_ceil_isCeil
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil x env y d = ok q) :
    d.val ≠ 0 ∧ IsCeil ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u128_scaled_mul_div_ceil_isCeil h

theorem u128_soroban_fixed_mul_ceil_isCeilSigned
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil x env y d = ok q) :
    d.val ≠ 0 ∧ IsCeilSigned ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u128_scaled_mul_div_ceil_isCeilSigned h

theorem u128_soroban_fixed_div_floor_isFloor
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor x env y d = ok q) :
    y.val ≠ 0 ∧ IsFloor ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u128_scaled_mul_div_floor_isFloor h

theorem u128_soroban_fixed_div_floor_isFloorSigned
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor x env y d = ok q) :
    y.val ≠ 0 ∧ IsFloorSigned ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u128_scaled_mul_div_floor_isFloorSigned h

theorem u128_soroban_fixed_div_ceil_isCeil
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil x env y d = ok q) :
    y.val ≠ 0 ∧ IsCeil ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u128_scaled_mul_div_ceil_isCeil h

theorem u128_soroban_fixed_div_ceil_isCeilSigned
    {x : Std.U128} {env : soroban_sdk_aeneas_shim.Env} {y d q : Std.U128}
    (h : U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil x env y d = ok q) :
    y.val ≠ 0 ∧ IsCeilSigned ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u128_scaled_mul_div_ceil_isCeilSigned h

/-! ## 9. Extracted `u64` `mul_div_floor` / `mul_div_ceil` & `FixedPoint` -/

private theorem u64_checked_rem_euclid_eq_some {r z val : Std.U64}
    (h : core.num.U64.checked_rem_euclid r z = ok (some val)) :
    z.val ≠ 0 ∧ val.val = r.val % z.val := by
  unfold core.num.U64.checked_rem_euclid at h
  split_ifs at h with hz
  · simp at h
  · simp only [ok.injEq] at h
    have hspec := UScalar.tryMkOpt_eq .U64 (r.val % z.val)
    rw [h] at hspec
    exact ⟨hz, hspec.1⟩

private theorem u64_checked_div_eq_some {r z q : Std.U64}
    (h : U64.checked_div r z = some q) :
    z.val ≠ 0 ∧ q.val = r.val / z.val := by
  have hspec := U64.checked_div_bv_spec r z
  rw [h] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

private theorem u64_checked_mul_eq_some {x y r : Std.U64}
    (h : U64.checked_mul x y = some r) :
    x.val * y.val ≤ U64.max ∧ r.val = x.val * y.val := by
  have hspec := U64.checked_mul_bv_spec x y
  rw [h] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

private theorem u64_checked_add_eq_some {a b q : Std.U64}
    (h : U64.checked_add a b = some q) :
    a.val + b.val ≤ U64.max ∧ q.val = a.val + b.val := by
  have hspec := U64.checked_add_bv_spec a b
  rw [h] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

private theorem u64_div_eq_ok {r z q : Std.U64} (hz : z.val ≠ 0) (h : r / z = ok q) :
    q.val = r.val / z.val := by
  obtain ⟨q', hq', hqv, _⟩ := UScalar.div_bv_spec r hz
  rw [hq'] at h
  simp only [ok.injEq] at h
  subst h
  simpa using hqv

private theorem u64_max_val : core.num.U64.MAX.val = 2^64 - 1 := by
  decide

theorem u64_mul_div_floor_isFloor {x y z q : Std.U64}
    (h : u64.mul_div_floor x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsFloor ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) := by
  unfold u64.mul_div_floor at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  rw [← ho] at h
  cases hmul : U64.checked_mul x y with
  | none =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨ux, hux, h1⟩ := bind_eq_ok h
    obtain ⟨uy, huy, h2⟩ := bind_eq_ok h1
    obtain ⟨uz, huz, h3⟩ := bind_eq_ok h2
    obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨cf, hcf, h5⟩ := bind_eq_ok h4
    simp only [lift, ok.injEq] at hux huy huz
    subst hux huy huz
    cases cf with
    | Break res => exact absurd h5 (option_from_residual_ne_some res q)
    | Continue val =>
      have hvo := option_try_branch_some hcf
      subst hvo
      obtain ⟨hz, hf⟩ := u128_mul_div_floor_isFloor ho1
      have huxv : (UScalar.cast .U128 x).val = x.val := U64.cast_U128_val_eq x
      have huyv : (UScalar.cast .U128 y).val = y.val := U64.cast_U128_val_eq y
      have huzv : (UScalar.cast .U128 z).val = z.val := U64.cast_U128_val_eq z
      rw [huzv] at hz
      rw [huxv, huyv, huzv] at hf
      obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
      simp only [lift, ok.injEq] at hi3
      subst hi3
      split_ifs at h6 with hgt
      · simp at h6
      · obtain ⟨i4, hi4, h7⟩ := bind_eq_ok h6
        simp only [lift, ok.injEq] at hi4
        simp only [ok.injEq, Option.some.injEq] at h7
        subst hi4 h7
        have hi3v : (UScalar.cast .U128 core.num.U64.MAX).val = 2^64 - 1 := by
          rw [U64.cast_U128_val_eq, u64_max_val]
        have hval_le : val.val ≤ 2^64 - 1 := by
          have : ¬ val > UScalar.cast .U128 core.num.U64.MAX := hgt
          change ¬ (UScalar.cast .U128 core.num.U64.MAX).val < val.val at this
          omega
        have hi4v : (UScalar.cast .U64 val).val = val.val :=
          UScalar.cast_val_mod_pow_of_inBounds_eq .U64 val (by simp [UScalarTy.numBits]; omega)
        rw [hi4v]
        exact ⟨hz, hf⟩
  | some r =>
    rw [hmul] at h
    simp only [ok.injEq] at h
    obtain ⟨hz, hq⟩ := u64_checked_div_eq_some h
    obtain ⟨_, hr⟩ := u64_checked_mul_eq_some hmul
    refine ⟨hz, ?_⟩
    rw [hq, hr]
    simpa [Nat.cast_mul] using nat_div_isFloor (n := x.val * y.val) (Nat.pos_of_ne_zero hz)

theorem u64_mul_div_floor_isFloorSigned {x y z q : Std.U64}
    (h : u64.mul_div_floor x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsFloorSigned ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) :=
  let ⟨hz, hf⟩ := u64_mul_div_floor_isFloor h
  ⟨hz, (isFloorSigned_iff_isFloor (by omega : (0 : Int) < (z.val : Int))).mpr hf⟩

theorem u64_mul_div_floor_div_zero (x y : Std.U64) :
    u64.mul_div_floor x y 0#u64 = ok none := by
  unfold u64.mul_div_floor
  simp only [lift]
  cases hmul : U64.checked_mul x y with
  | none =>
    have h0 : UScalar.cast .U128 0#u64 = 0#u128 := by decide
    simp only [bind_ok]
    rw [h0, u128_mul_div_floor_div_zero]
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some r =>
    have hdiv0 : U64.checked_div r 0#u64 = none := by
      have hs := U64.checked_div_bv_spec r 0#u64
      cases hc : U64.checked_div r 0#u64 with
      | none => exact hc
      | some z => rw [hc] at hs; exact absurd rfl hs.1
    simp [hdiv0]

theorem u64_mul_div_floor_overflow {x y z : Std.U64} (hz : z.val ≠ 0)
    (hov : U64.max < (x.val * y.val) / z.val) :
    u64.mul_div_floor x y z = ok none := by
  have hmul_none : U64.checked_mul x y = none := by
    have hs := U64.checked_mul_bv_spec x y
    cases hm : U64.checked_mul x y with
    | none => rfl
    | some r =>
      rw [hm] at hs
      have hdiv_le : (x.val * y.val) / z.val ≤ x.val * y.val := Nat.div_le_self _ _
      omega
  have hux : (UScalar.cast .U128 x).val = x.val := U64.cast_U128_val_eq x
  have huy : (UScalar.cast .U128 y).val = y.val := U64.cast_U128_val_eq y
  have huz : (UScalar.cast .U128 z).val = z.val := U64.cast_U128_val_eq z
  have hprod_lt : x.val * y.val ≤ U128.max := by
    have hx := x.hBounds; have hy := y.hBounds
    simp only [UScalarTy.numBits] at hx hy
    have hle : x.val * y.val ≤ (2^64 - 1) * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    simp only [U128.max, U128.numBits, UScalarTy.numBits]; omega
  unfold u64.mul_div_floor
  simp only [lift, hmul_none, bind_ok]
  have h128 : ∃ val : Std.U128,
      u128.mul_div_floor (UScalar.cast .U128 x) (UScalar.cast .U128 y) (UScalar.cast .U128 z) =
        ok (some val) ∧ val.val = (x.val * y.val) / z.val := by
    have hs := U128.checked_mul_bv_spec (UScalar.cast .U128 x) (UScalar.cast .U128 y)
    cases hm128 : U128.checked_mul (UScalar.cast .U128 x) (UScalar.cast .U128 y) with
    | none =>
      rw [hm128] at hs
      rw [hux, huy] at hs
      simp only [U128.max, U128.numBits, UScalarTy.numBits] at hs hprod_lt
      omega
    | some r128 =>
      rw [hm128] at hs
      have hsd := U128.checked_div_bv_spec r128 (UScalar.cast .U128 z)
      cases hd128 : U128.checked_div r128 (UScalar.cast .U128 z) with
      | none => rw [hd128] at hsd; rw [huz] at hsd; exact absurd hsd hz
      | some q128 =>
        rw [hd128] at hsd
        refine ⟨q128, ?_, ?_⟩
        · simp [u128.mul_div_floor, lift, hm128,
            core.option.Option.Insts.CoreOpsTry_traitTry.branch, hd128]
        · rw [hsd.2.1, hs.2.1, hux, huy, huz]
  obtain ⟨val, hval_eq, hval_v⟩ := h128
  rw [hval_eq]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  have hi3v : (UScalar.cast .U128 core.num.U64.MAX).val = 2^64 - 1 := by
    rw [U64.cast_U128_val_eq, u64_max_val]
  have hgt : val > UScalar.cast .U128 core.num.U64.MAX := by
    change (UScalar.cast .U128 core.num.U64.MAX).val < val.val
    simp only [U64.max, U64.numBits, UScalarTy.numBits] at hov
    omega
  simp [hgt]

theorem u64_mul_div_ceil_isCeil {x y z q : Std.U64}
    (h : u64.mul_div_ceil x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsCeil ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) := by
  unfold u64.mul_div_ceil at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  rw [← ho] at h
  cases hmul : U64.checked_mul x y with
  | none =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨ux, hux, h1⟩ := bind_eq_ok h
    obtain ⟨uy, huy, h2⟩ := bind_eq_ok h1
    obtain ⟨uz, huz, h3⟩ := bind_eq_ok h2
    obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨cf, hcf, h5⟩ := bind_eq_ok h4
    simp only [lift, ok.injEq] at hux huy huz
    subst hux huy huz
    cases cf with
    | Break res => exact absurd h5 (option_from_residual_ne_some res q)
    | Continue val =>
      have hvo := option_try_branch_some hcf
      subst hvo
      obtain ⟨hz, hc⟩ := u128_mul_div_ceil_isCeil ho1
      have huxv : (UScalar.cast .U128 x).val = x.val := U64.cast_U128_val_eq x
      have huyv : (UScalar.cast .U128 y).val = y.val := U64.cast_U128_val_eq y
      have huzv : (UScalar.cast .U128 z).val = z.val := U64.cast_U128_val_eq z
      rw [huzv] at hz
      rw [huxv, huyv, huzv] at hc
      obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
      simp only [lift, ok.injEq] at hi3
      subst hi3
      split_ifs at h6 with hgt
      · simp at h6
      · obtain ⟨i4, hi4, h7⟩ := bind_eq_ok h6
        simp only [lift, ok.injEq] at hi4
        simp only [ok.injEq, Option.some.injEq] at h7
        subst hi4 h7
        have hi3v : (UScalar.cast .U128 core.num.U64.MAX).val = 2^64 - 1 := by
          rw [U64.cast_U128_val_eq, u64_max_val]
        have hval_le : val.val ≤ 2^64 - 1 := by
          have : ¬ val > UScalar.cast .U128 core.num.U64.MAX := hgt
          change ¬ (UScalar.cast .U128 core.num.U64.MAX).val < val.val at this
          omega
        have hi4v : (UScalar.cast .U64 val).val = val.val :=
          UScalar.cast_val_mod_pow_of_inBounds_eq .U64 val (by simp [UScalarTy.numBits]; omega)
        rw [hi4v]
        exact ⟨hz, hc⟩
  | some r =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
    cases cf with
    | Break res => exact absurd h2 (option_from_residual_ne_some res q)
    | Continue rem =>
      have hro := option_try_branch_some hcf
      subst hro
      obtain ⟨hz, hrem⟩ := u64_checked_rem_euclid_eq_some ho1
      obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      simp only [ok.injEq] at h4
      obtain ⟨_, hq⟩ := u64_checked_add_eq_some h4
      have hidiv := u64_div_eq_ok hz hi
      obtain ⟨_, hr⟩ := u64_checked_mul_eq_some hmul
      have hi1v : i1.val = if 0 < r.val % z.val then 1 else 0 := by
        split_ifs at hi1 with hpos
        · simp only [ok.injEq] at hi1; subst hi1; have : 0 < rem.val := hpos; rw [hrem] at this; simp [this]
        · simp only [ok.injEq] at hi1; subst hi1; have : ¬ 0 < rem.val := hpos; rw [hrem] at this; simp [this]
      have hqv : q.val = (x.val * y.val) / z.val + if 0 < (x.val * y.val) % z.val then 1 else 0 := by
        rw [hq, hidiv, hi1v, hr]
      refine ⟨hz, ?_⟩
      rw [hqv]
      simpa [Nat.cast_mul] using nat_ceil_adjust_isCeil (n := x.val * y.val) (Nat.pos_of_ne_zero hz)

theorem u64_mul_div_ceil_isCeilSigned {x y z q : Std.U64}
    (h : u64.mul_div_ceil x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsCeilSigned ((x.val : Int) * (y.val : Int)) (z.val : Int) (q.val : Int) :=
  let ⟨hz, hc⟩ := u64_mul_div_ceil_isCeil h
  ⟨hz, (isCeilSigned_iff_isCeil (by omega : (0 : Int) < (z.val : Int))).mpr hc⟩

theorem u64_mul_div_ceil_div_zero (x y : Std.U64) :
    u64.mul_div_ceil x y 0#u64 = ok none := by
  unfold u64.mul_div_ceil
  simp only [lift]
  cases hmul : U64.checked_mul x y with
  | none =>
    have h0 : UScalar.cast .U128 0#u64 = 0#u128 := by decide
    simp only [bind_ok]
    rw [h0, u128_mul_div_ceil_div_zero]
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some r =>
    simp [core.num.U64.checked_rem_euclid,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem u64_fixed_mul_floor_isFloor {x y d q : Std.U64}
    (h : U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor x y d = ok (some q)) :
    d.val ≠ 0 ∧ IsFloor ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u64_mul_div_floor_isFloor h

theorem u64_fixed_mul_floor_isFloorSigned {x y d q : Std.U64}
    (h : U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor x y d = ok (some q)) :
    d.val ≠ 0 ∧ IsFloorSigned ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u64_mul_div_floor_isFloorSigned h

theorem u64_fixed_mul_ceil_isCeil {x y d q : Std.U64}
    (h : U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil x y d = ok (some q)) :
    d.val ≠ 0 ∧ IsCeil ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u64_mul_div_ceil_isCeil h

theorem u64_fixed_mul_ceil_isCeilSigned {x y d q : Std.U64}
    (h : U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil x y d = ok (some q)) :
    d.val ≠ 0 ∧ IsCeilSigned ((x.val : Int) * (y.val : Int)) (d.val : Int) (q.val : Int) :=
  u64_mul_div_ceil_isCeilSigned h

theorem u64_fixed_div_floor_isFloor {x y d q : Std.U64}
    (h : U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor x y d = ok (some q)) :
    y.val ≠ 0 ∧ IsFloor ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u64_mul_div_floor_isFloor h

theorem u64_fixed_div_floor_isFloorSigned {x y d q : Std.U64}
    (h : U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor x y d = ok (some q)) :
    y.val ≠ 0 ∧ IsFloorSigned ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u64_mul_div_floor_isFloorSigned h

theorem u64_fixed_div_ceil_isCeil {x y d q : Std.U64}
    (h : U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil x y d = ok (some q)) :
    y.val ≠ 0 ∧ IsCeil ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u64_mul_div_ceil_isCeil h

theorem u64_fixed_div_ceil_isCeilSigned {x y d q : Std.U64}
    (h : U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil x y d = ok (some q)) :
    y.val ≠ 0 ∧ IsCeilSigned ((x.val : Int) * (d.val : Int)) (y.val : Int) (q.val : Int) :=
  u64_mul_div_ceil_isCeilSigned h

/-! ## 10. Extracted `i64` `mul_div_floor` / `mul_div_ceil` & `FixedPoint` -/

private theorem i64_checked_rem_euclid_eq_some {r z val : Std.I64}
    (h : core.num.I64.checked_rem_euclid r z = ok (some val)) :
    z.val ≠ 0 ∧ ¬ (r.val = -2^63 ∧ z.val = -1) ∧ val.val = Int.emod r.val z.val := by
  unfold core.num.I64.checked_rem_euclid at h
  split_ifs at h with hz
  · simp at h
  · simp only [ok.injEq] at h
    have hspec := IScalar.tryMkOpt_eq .I64 (Int.emod r.val z.val)
    rw [h] at hspec
    refine ⟨?_, ?_, hspec.1⟩ <;> omega

private theorem i64_checked_div_eq_some {r z q : Std.I64}
    (h : I64.checked_div r z = some q) :
    z.val ≠ 0 ∧ ¬ (r.val = -2^63 ∧ z.val = -1) ∧ q.val = Int.tdiv r.val z.val := by
  have hspec := I64.checked_div_bv_spec r z
  rw [show I64.checked_div r z = core.num.checked_div_IScalar r z from rfl] at h
  rw [h] at hspec
  dsimp only [] at hspec
  obtain ⟨hne, hnov, hval, _⟩ := hspec
  refine ⟨by omega, ?_, by simpa using hval⟩
  intro ⟨hr, hz⟩
  exact hnov ⟨by simpa [I64.min, I64.numBits] using hr, hz⟩

private theorem i64_checked_mul_eq_some {x y r : Std.I64}
    (h : I64.checked_mul x y = some r) :
    r.val = x.val * y.val := by
  have hspec := I64.checked_mul_bv_spec x y
  rw [show I64.checked_mul x y = core.num.checked_mul_IScalar x y from rfl] at h
  rw [h] at hspec
  simpa using hspec.2.2.1

private theorem i64_checked_add_eq_some {a b q : Std.I64}
    (h : I64.checked_add a b = some q) :
    q.val = a.val + b.val := by
  have hspec := I64.checked_add_bv_spec a b
  rw [show I64.checked_add a b = core.num.checked_add_IScalar a b from rfl] at h
  rw [h] at hspec
  simpa using hspec.2.2.1

private theorem i64_checked_sub_eq_some {a b q : Std.I64}
    (h : I64.checked_sub a b = some q) :
    q.val = a.val - b.val := by
  have hspec := I64.checked_sub_bv_spec a b
  rw [show I64.checked_sub a b = core.num.checked_sub_IScalar a b from rfl] at h
  rw [h] at hspec
  simpa using hspec.2.2.1

private theorem i64_div_eq_ok {r z q : Std.I64} (hz : z.val ≠ 0)
    (hnov : ¬ (r.val = -2^63 ∧ z.val = -1)) (h : r / z = ok q) :
    q.val = Int.tdiv r.val z.val := by
  obtain ⟨q', hq', hqv, _⟩ := IScalar.div_bv_spec (x := r) (y := z) hz (by
    intro hmin
    apply hnov
    refine ⟨?_, ?_⟩
    · have := hmin.1; simpa [I64.min, I64.numBits] using this
    · omega)
  rw [hq'] at h
  simp only [ok.injEq] at h
  subst h
  simpa using hqv

private theorem i64_max_val : core.num.I64.MAX.val = 2^63 - 1 := by
  decide

private theorem i64_cast_i128_val (x : Std.I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

theorem i64_mul_div_floor_isFloorSigned {x y z q : Std.I64}
    (hnn : ¬ (x.val * y.val < 0 ∧ z.val < 0))
    (hmin : -(2^63 : Int) ≤ floorDivSigned (x.val * y.val) z.val)
    (h : i64.mul_div_floor x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsFloorSigned (x.val * y.val) z.val q.val := by
  unfold i64.mul_div_floor at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  rw [← ho] at h
  cases hmul : I64.checked_mul x y with
  | none =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨ix, hix, h1⟩ := bind_eq_ok h
    obtain ⟨iy, hiy, h2⟩ := bind_eq_ok h1
    obtain ⟨iz, hiz, h3⟩ := bind_eq_ok h2
    obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨cf, hcf, h5⟩ := bind_eq_ok h4
    simp only [lift, ok.injEq] at hix hiy hiz
    subst hix hiy hiz
    cases cf with
    | Break res => exact absurd h5 (option_from_residual_ne_some res q)
    | Continue val =>
      have hvo := option_try_branch_some hcf
      subst hvo
      obtain ⟨hz, hf⟩ := i128_mul_div_floor_isFloorSigned
        (by rw [i64_cast_i128_val, i64_cast_i128_val, i64_cast_i128_val]; exact hnn) ho1
      rw [i64_cast_i128_val] at hz
      rw [i64_cast_i128_val, i64_cast_i128_val, i64_cast_i128_val] at hf
      obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
      simp only [lift, ok.injEq] at hi3
      subst hi3
      split_ifs at h6 with hgt
      · simp at h6
      · obtain ⟨i4, hi4, h7⟩ := bind_eq_ok h6
        simp only [lift, ok.injEq] at hi4
        simp only [ok.injEq, Option.some.injEq] at h7
        subst hi4 h7
        have hi3v : (IScalar.cast .I128 core.num.I64.MAX).val = 2^63 - 1 := by
          rw [i64_cast_i128_val, i64_max_val]
        have hval_le : val.val < 2^63 := by
          have : ¬ val > IScalar.cast .I128 core.num.I64.MAX := hgt
          change ¬ (IScalar.cast .I128 core.num.I64.MAX).val < val.val at this
          omega
        have hval_eq : val.val = floorDivSigned (x.val * y.val) z.val :=
          IsFloorSigned.unique hz hf (floorDivSigned_isFloorSigned _ hz)
        have hval_ge : -2^(IScalarTy.I64.numBits - 1) ≤ val.val := by
          simp only [IScalarTy.numBits]
          omega
        have hi4v : (IScalar.cast .I64 val).val = val.val :=
          IScalar.val_mod_pow_inBounds .I64 val hval_ge (by simp only [IScalarTy.numBits]; exact hval_le)
        rw [hi4v]
        exact ⟨hz, hf⟩
  | some r =>
    rw [hmul] at h
    dsimp only [] at h
    have hr := i64_checked_mul_eq_some hmul
    rw [← hr] at hnn ⊢
    by_cases hneg : r < 0#i64
    · rw [ite_eq_left hneg] at h
      obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
      obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
      cases cf with
      | Break res => exact absurd h2 (option_from_residual_ne_some res q)
      | Continue rem =>
        have hro := option_try_branch_some hcf
        subst hro
        obtain ⟨hz, hnov, hrem⟩ := i64_checked_rem_euclid_eq_some ho1
        obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        simp only [ok.injEq] at h4
        have hq := i64_checked_sub_eq_some h4
        have hidiv := i64_div_eq_ok hz hnov hi
        have hrneg : r.val < 0 := hneg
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
    · rw [ite_eq_right hneg] at h
      have hrge : 0 ≤ r.val := Int.not_lt.mp hneg
      by_cases hrpos : r > 0#i64
      · rw [ite_eq_left hrpos] at h
        by_cases hzneg : z < 0#i64
        · rw [ite_eq_left hzneg] at h
          obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
          obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
          cases cf with
          | Break res => exact absurd h2 (option_from_residual_ne_some res q)
          | Continue rem =>
            have hro := option_try_branch_some hcf
            subst hro
            obtain ⟨hz, hnov, hrem⟩ := i64_checked_rem_euclid_eq_some ho1
            obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
            obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
            simp only [ok.injEq] at h4
            have hq := i64_checked_sub_eq_some h4
            have hidiv := i64_div_eq_ok hz hnov hi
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
        · rw [ite_eq_right hzneg] at h
          simp only [ok.injEq] at h
          obtain ⟨hz, _, hq⟩ := i64_checked_div_eq_some h
          have hzpos : 0 < z.val := by have : ¬ z.val < 0 := hzneg; omega
          exact ⟨hz, hq ▸ truncFloor_of_nonneg_pos hrge hzpos⟩
      · rw [ite_eq_right hrpos] at h
        simp only [ok.injEq] at h
        obtain ⟨hz, _, hq⟩ := i64_checked_div_eq_some h
        have hr0 : r.val = 0 := by have : ¬ 0 < r.val := hrpos; omega
        rw [hr0] at hq ⊢
        exact ⟨hz, hq ▸ truncFloor_zero hz⟩

theorem i64_mul_div_floor_isFloorSigned_of_nonneg {x y z q : Std.I64}
    (hxy : 0 ≤ x.val * y.val) (hz : 0 < z.val)
    (h : i64.mul_div_floor x y z = ok (some q)) :
    IsFloorSigned (x.val * y.val) z.val q.val := by
  have hmin : -(2^63 : Int) ≤ floorDivSigned (x.val * y.val) z.val := by
    simp only [floorDivSigned, hz, ↓reduceIte]
    have hnn : 0 ≤ (x.val * y.val) / z.val := Int.ediv_nonneg hxy (Int.le_of_lt hz)
    omega
  exact (i64_mul_div_floor_isFloorSigned (by omega) hmin h).2

theorem i64_mul_div_ceil_isCeilSigned {x y z q : Std.I64}
    (hnn : ¬ (x.val * y.val < 0 ∧ z.val < 0))
    (hmin : -(2^63 : Int) ≤ ceilDivSigned (x.val * y.val) z.val)
    (h : i64.mul_div_ceil x y z = ok (some q)) :
    z.val ≠ 0 ∧ IsCeilSigned (x.val * y.val) z.val q.val := by
  unfold i64.mul_div_ceil at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  simp only [lift, ok.injEq] at ho
  rw [← ho] at h
  cases hmul : I64.checked_mul x y with
  | none =>
    rw [hmul] at h
    dsimp only [] at h
    obtain ⟨ix, hix, h1⟩ := bind_eq_ok h
    obtain ⟨iy, hiy, h2⟩ := bind_eq_ok h1
    obtain ⟨iz, hiz, h3⟩ := bind_eq_ok h2
    obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨cf, hcf, h5⟩ := bind_eq_ok h4
    simp only [lift, ok.injEq] at hix hiy hiz
    subst hix hiy hiz
    cases cf with
    | Break res => exact absurd h5 (option_from_residual_ne_some res q)
    | Continue val =>
      have hvo := option_try_branch_some hcf
      subst hvo
      obtain ⟨hz, hc⟩ := i128_mul_div_ceil_isCeilSigned
        (by rw [i64_cast_i128_val, i64_cast_i128_val, i64_cast_i128_val]; exact hnn) ho1
      rw [i64_cast_i128_val] at hz
      rw [i64_cast_i128_val, i64_cast_i128_val, i64_cast_i128_val] at hc
      obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
      simp only [lift, ok.injEq] at hi3
      subst hi3
      split_ifs at h6 with hgt
      · simp at h6
      · obtain ⟨i4, hi4, h7⟩ := bind_eq_ok h6
        simp only [lift, ok.injEq] at hi4
        simp only [ok.injEq, Option.some.injEq] at h7
        subst hi4 h7
        have hi3v : (IScalar.cast .I128 core.num.I64.MAX).val = 2^63 - 1 := by
          rw [i64_cast_i128_val, i64_max_val]
        have hval_le : val.val < 2^63 := by
          have : ¬ val > IScalar.cast .I128 core.num.I64.MAX := hgt
          change ¬ (IScalar.cast .I128 core.num.I64.MAX).val < val.val at this
          omega
        have hval_eq : val.val = ceilDivSigned (x.val * y.val) z.val :=
          IsCeilSigned.unique hz hc (ceilDivSigned_isCeilSigned _ hz)
        have hval_ge : -2^(IScalarTy.I64.numBits - 1) ≤ val.val := by
          simp only [IScalarTy.numBits]
          omega
        have hi4v : (IScalar.cast .I64 val).val = val.val :=
          IScalar.val_mod_pow_inBounds .I64 val hval_ge (by simp only [IScalarTy.numBits]; exact hval_le)
        rw [hi4v]
        exact ⟨hz, hc⟩
  | some r =>
    rw [hmul] at h
    dsimp only [] at h
    have hr := i64_checked_mul_eq_some hmul
    rw [← hr] at hnn ⊢
    by_cases hrle : r ≤ 0#i64
    · rw [ite_eq_left hrle] at h
      simp only [ok.injEq] at h
      obtain ⟨hz, _, hq⟩ := i64_checked_div_eq_some h
      have hr0 : r.val ≤ 0 := hrle
      by_cases hzpos : 0 < z.val
      · exact ⟨hz, hq ▸ truncCeil_of_opp_sign (Or.inl ⟨hr0, hzpos⟩)⟩
      · have hrzero : r.val = 0 := by omega
        rw [hrzero] at hq ⊢
        exact ⟨hz, hq ▸ truncCeil_zero hz⟩
    · rw [ite_eq_right hrle] at h
      have hrpos : 0 < r.val := Int.lt_of_not_ge hrle
      have hrgt : r > 0#i64 := hrpos
      rw [ite_eq_left hrgt] at h
      by_cases hzneg : z < 0#i64
      · rw [ite_eq_left hzneg] at h
        simp only [ok.injEq] at h
        obtain ⟨hz, _, hq⟩ := i64_checked_div_eq_some h
        have hz0 : z.val < 0 := hzneg
        exact ⟨hz, hq ▸ truncCeil_of_opp_sign (Or.inr ⟨hrpos, hz0⟩)⟩
      · rw [ite_eq_right hzneg] at h
        obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h
        obtain ⟨cf, hcf, h2⟩ := bind_eq_ok h1
        cases cf with
        | Break res => exact absurd h2 (option_from_residual_ne_some res q)
        | Continue rem =>
          have hro := option_try_branch_some hcf
          subst hro
          obtain ⟨hz, hnov, hrem⟩ := i64_checked_rem_euclid_eq_some ho1
          obtain ⟨i, hi, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          simp only [ok.injEq] at h4
          have hq := i64_checked_add_eq_some h4
          have hidiv := i64_div_eq_ok hz hnov hi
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

theorem i64_mul_div_ceil_isCeilSigned_of_nonneg {x y z q : Std.I64}
    (hxy : 0 ≤ x.val * y.val) (hz : 0 < z.val)
    (h : i64.mul_div_ceil x y z = ok (some q)) :
    IsCeilSigned (x.val * y.val) z.val q.val := by
  have hc := ceilDivSigned_isCeilSigned (x.val * y.val) (Int.ne_of_gt hz)
  have hge0 : 0 ≤ ceilDivSigned (x.val * y.val) z.val := by
    unfold IsCeilSigned at hc
    simp only [hz, ↓reduceIte] at hc
    by_contra hlt
    have hmul : ceilDivSigned (x.val * y.val) z.val * z.val < 0 :=
      Int.mul_neg_of_neg_of_pos (by omega) hz
    omega
  exact (i64_mul_div_ceil_isCeilSigned (by omega) (by omega) h).2

theorem i64_mul_div_floor_div_zero (x y : Std.I64) :
    i64.mul_div_floor x y 0#i64 = ok none := by
  unfold i64.mul_div_floor
  simp only [lift]
  cases hmul : I64.checked_mul x y with
  | none =>
    have h0 : IScalar.cast .I128 0#i64 = 0#i128 := by decide
    simp only [bind_ok]
    rw [h0, i128_mul_div_floor_div_zero]
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some r =>
    have hrem0 : core.num.I64.checked_rem_euclid r 0#i64 = ok none := by
      simp [core.num.I64.checked_rem_euclid]
    have hdiv0 : I64.checked_div r 0#i64 = none := by
      have hs := I64.checked_div_bv_spec r 0#i64
      cases hc : core.num.checked_div_IScalar r 0#i64 with
      | none => exact hc
      | some z => rw [hc] at hs; exact absurd rfl hs.1
    simp only [bind_ok]
    split_ifs
    · simp [hrem0, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    · simp [hrem0, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    · simp [hdiv0]
    · simp [hdiv0]

theorem i64_mul_div_ceil_div_zero (x y : Std.I64) :
    i64.mul_div_ceil x y 0#i64 = ok none := by
  unfold i64.mul_div_ceil
  simp only [lift]
  cases hmul : I64.checked_mul x y with
  | none =>
    have h0 : IScalar.cast .I128 0#i64 = 0#i128 := by decide
    simp only [bind_ok]
    rw [h0, i128_mul_div_ceil_div_zero]
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some r =>
    have hrem0 : core.num.I64.checked_rem_euclid r 0#i64 = ok none := by
      simp [core.num.I64.checked_rem_euclid]
    have hdiv0 : I64.checked_div r 0#i64 = none := by
      have hs := I64.checked_div_bv_spec r 0#i64
      cases hc : core.num.checked_div_IScalar r 0#i64 with
      | none => exact hc
      | some z => rw [hc] at hs; exact absurd rfl hs.1
    simp only [bind_ok]
    split_ifs
    · simp [hdiv0]
    · simp [hdiv0]
    · simp [hrem0, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    · simp [hrem0, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem i64_fixed_mul_floor_isFloorSigned {x y d q : Std.I64}
    (hd : 0 < d.val) (hmin : -(2^63 : Int) ≤ (x.val * y.val) / d.val)
    (h : I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor x y d = ok (some q)) :
    IsFloorSigned (x.val * y.val) d.val q.val :=
  (i64_mul_div_floor_isFloorSigned (by omega) (by simpa [floorDivSigned, hd] using hmin) h).2

theorem i64_fixed_mul_floor_isFloorSigned_of_nonneg {x y d q : Std.I64}
    (hxy : 0 ≤ x.val * y.val) (hd : 0 < d.val)
    (h : I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor x y d = ok (some q)) :
    IsFloorSigned (x.val * y.val) d.val q.val :=
  i64_mul_div_floor_isFloorSigned_of_nonneg hxy hd h

theorem i64_fixed_mul_ceil_isCeilSigned {x y d q : Std.I64}
    (hd : 0 < d.val) (hmin : -(2^63 : Int) ≤ ceilDivSigned (x.val * y.val) d.val)
    (h : I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil x y d = ok (some q)) :
    IsCeilSigned (x.val * y.val) d.val q.val :=
  (i64_mul_div_ceil_isCeilSigned (by omega) hmin h).2

theorem i64_fixed_mul_ceil_isCeilSigned_of_nonneg {x y d q : Std.I64}
    (hxy : 0 ≤ x.val * y.val) (hd : 0 < d.val)
    (h : I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil x y d = ok (some q)) :
    IsCeilSigned (x.val * y.val) d.val q.val :=
  i64_mul_div_ceil_isCeilSigned_of_nonneg hxy hd h

theorem i64_fixed_div_floor_isFloorSigned {x y d q : Std.I64}
    (hy : 0 < y.val) (hmin : -(2^63 : Int) ≤ (x.val * d.val) / y.val)
    (h : I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor x y d = ok (some q)) :
    IsFloorSigned (x.val * d.val) y.val q.val :=
  (i64_mul_div_floor_isFloorSigned (by omega) (by simpa [floorDivSigned, hy] using hmin) h).2

theorem i64_fixed_div_floor_isFloorSigned_of_nonneg {x y d q : Std.I64}
    (hxd : 0 ≤ x.val * d.val) (hy : 0 < y.val)
    (h : I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor x y d = ok (some q)) :
    IsFloorSigned (x.val * d.val) y.val q.val :=
  i64_mul_div_floor_isFloorSigned_of_nonneg hxd hy h

theorem i64_fixed_div_ceil_isCeilSigned {x y d q : Std.I64}
    (hy : 0 < y.val) (hmin : -(2^63 : Int) ≤ ceilDivSigned (x.val * d.val) y.val)
    (h : I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil x y d = ok (some q)) :
    IsCeilSigned (x.val * d.val) y.val q.val :=
  (i64_mul_div_ceil_isCeilSigned (by omega) hmin h).2

theorem i64_fixed_div_ceil_isCeilSigned_of_nonneg {x y d q : Std.I64}
    (hxd : 0 ≤ x.val * d.val) (hy : 0 < y.val)
    (h : I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil x y d = ok (some q)) :
    IsCeilSigned (x.val * d.val) y.val q.val :=
  i64_mul_div_ceil_isCeilSigned_of_nonneg hxd hy h

end SorobanLeanAeneas.FixedPointMathSpecs
#assert_module_standard_axioms
