import SorobanLeanAeneas.SdkModels
import SorobanLeanAeneas.HostBridge

/-! # `I256` / `U256`: fail-closed lemmas and `@[step]` specifications

Two families of 256-bit models exist: `SdkModels.I256` / `.U256` (bound as Aeneas externals for
`soroban_sdk::I256` / `U256`) and `HostBridge.I256` / `.U256` (checked against the host's
`i256_*` / `u256_*` functions). This module states, for both,

* fail-closed lemmas: overflow, division by zero and `MIN / -1` trap, and out-of-range
  narrowing (`to_i128`, `to_u128`) returns `none`;
* `@[step]` specifications in the Hoare-triple form used by Aeneas' `step` tactic, so extracted
  code calling these operations can be stepped through like machine-integer arithmetic.
-/

namespace SorobanLeanAeneas.Int256Specs

open Aeneas Aeneas.Std Result

/-! ## `SdkModels.I256` -/

namespace SdkI256
open SorobanLeanAeneas.SdkModels.I256

private theorem checked_fail {v : Int} (h : ¬ InRange v) : checked v = fail .integerOverflow := by
  unfold checked; exact ite_eq_right_iff.mpr (fun h' => absurd h' h)

private theorem checked_spec {v : Int} (h : InRange v) : checked v ⦃ r => r = v ⦄ := by
  have h' : MIN ≤ v ∧ v ≤ MAX := h
  unfold checked; simp only [h', and_self, ↓reduceIte]; simp

theorem add_overflow {a b : T} (h : ¬ InRange (a + b)) : add a b = fail .integerOverflow :=
  checked_fail h
theorem sub_overflow {a b : T} (h : ¬ InRange (a - b)) : sub a b = fail .integerOverflow :=
  checked_fail h
theorem mul_overflow {a b : T} (h : ¬ InRange (a * b)) : mul a b = fail .integerOverflow :=
  checked_fail h
theorem pow_overflow {a : T} {e : Std.U32} (h : ¬ InRange (a ^ e.val)) :
    pow a e = fail .integerOverflow :=
  checked_fail h

theorem div_by_zero (a : T) : SdkModels.I256.div a 0 = fail .divisionByZero := by
  simp [SdkModels.I256.div]

/-- `MIN / -1 = 2^255` does not fit: the division traps. -/
theorem div_min_neg_one : SdkModels.I256.div MIN (-1) = fail .integerOverflow := by
  unfold SdkModels.I256.div; simp only [show (-1 : Int) ≠ 0 by decide, ↓reduceIte]
  apply checked_fail
  unfold InRange MIN MAX; decide

theorem rem_euclid_by_zero (a : T) : rem_euclid a 0 = fail .divisionByZero := by
  simp [rem_euclid]

theorem rem_euclid_min_neg_one : rem_euclid MIN (-1) = fail .integerOverflow := by
  simp [rem_euclid]

theorem to_i128_none {v : T} (h : ¬ (-2^127 ≤ v ∧ v < 2^127)) : to_i128 v = ok none :=
  (to_i128_none_iff v).mpr h

@[step] theorem add_spec {a b : T} (h : InRange (a + b)) : add a b ⦃ r => r = a + b ⦄ :=
  checked_spec h
@[step] theorem sub_spec {a b : T} (h : InRange (a - b)) : sub a b ⦃ r => r = a - b ⦄ :=
  checked_spec h
@[step] theorem mul_spec {a b : T} (h : InRange (a * b)) : mul a b ⦃ r => r = a * b ⦄ :=
  checked_spec h
@[step] theorem pow_spec {a : T} {e : Std.U32} (h : InRange (a ^ e.val)) :
    pow a e ⦃ r => r = a ^ e.val ⦄ :=
  checked_spec h

@[step] theorem div_spec {a b : T} (hb : b ≠ 0) (h : InRange (Int.tdiv a b)) :
    SdkModels.I256.div a b ⦃ r => r = Int.tdiv a b ⦄ := by
  unfold SdkModels.I256.div; simp only [hb, ↓reduceIte]; exact checked_spec h

@[step] theorem rem_euclid_spec {a b : T} (hb : b ≠ 0) (h : ¬ (a = MIN ∧ b = -1)) :
    rem_euclid a b ⦃ r => r = Int.emod a b ⦄ := by
  unfold rem_euclid; simp [hb, h]

@[step] theorem from_i128_spec {Env : Type _} (env : Env) (i : Std.I128) :
    from_i128 env i ⦃ r => r = i.val ∧ InRange r ⦄ := by
  simp [from_i128, from_i128_inRange]

@[step] theorem to_i128_spec {v : T} (h : -2^127 ≤ v ∧ v < 2^127) :
    to_i128 v ⦃ o => ∃ r : Std.I128, o = some r ∧ r.val = v ⦄ := by
  have hspec := IScalar.tryMkOpt_eq .I128 v
  unfold to_i128
  cases hopt : IScalar.tryMkOpt .I128 v with
  | none =>
    rw [hopt] at hspec
    exfalso; apply hspec
    simp only [IScalar.inBounds, IScalarTy.numBits]; omega
  | some z => rw [hopt] at hspec; simpa using hspec.1

@[step] theorem checked_add_spec (a b : T) :
    checked_add a b ⦃ o => o = if MIN ≤ a + b ∧ a + b ≤ MAX then some (a + b) else none ⦄ := by
  simp [checked_add]
@[step] theorem checked_sub_spec (a b : T) :
    checked_sub a b ⦃ o => o = if MIN ≤ a - b ∧ a - b ≤ MAX then some (a - b) else none ⦄ := by
  simp [checked_sub]
@[step] theorem checked_mul_spec (a b : T) :
    checked_mul a b ⦃ o => o = if MIN ≤ a * b ∧ a * b ≤ MAX then some (a * b) else none ⦄ := by
  simp [checked_mul]

@[step] theorem eq_spec (a b : T) : eq a b ⦃ r => r = decide (a = b) ⦄ := by simp [eq]
@[step] theorem cmp_spec (a b : T) : SdkModels.I256.cmp a b ⦃ r => r = compare a b ⦄ := by
  simp [SdkModels.I256.cmp]

/-- The specs drive Aeneas' `step` tactic through extracted-style code. -/
example (a b : T) (h1 : InRange (a + b)) (h2 : InRange (a + b - b)) :
    (do let s ← SdkModels.I256.add a b; SdkModels.I256.sub s b) ⦃ r => r = a ⦄ := by
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  simp_all

end SdkI256

/-! ## `SdkModels.U256` -/

namespace SdkU256
open SorobanLeanAeneas.SdkModels.U256

private theorem checked_fail {v : Nat} (h : ¬ InRange v) : checked v = fail .integerOverflow := by
  unfold checked; exact ite_eq_right_iff.mpr (fun h' => absurd h' h)

private theorem checked_spec {v : Nat} (h : InRange v) : checked v ⦃ r => r = v ⦄ := by
  have h' : v < 2^256 := h
  unfold checked; simp only [h', ↓reduceIte]; simp

theorem add_overflow {a b : T} (h : ¬ InRange (a + b)) : add a b = fail .integerOverflow :=
  checked_fail h
theorem mul_overflow {a b : T} (h : ¬ InRange (a * b)) : mul a b = fail .integerOverflow :=
  checked_fail h
theorem pow_overflow {a : T} {e : Std.U32} (h : ¬ InRange (a ^ e.val)) :
    pow a e = fail .integerOverflow :=
  checked_fail h
theorem sub_underflow {a b : T} (h : a < b) : sub a b = fail .integerOverflow := by
  simp [sub, Nat.not_le.mpr h]
theorem div_by_zero (a : T) : SdkModels.U256.div a 0 = fail .divisionByZero := by
  simp [SdkModels.U256.div]
theorem rem_euclid_by_zero (a : T) : rem_euclid a 0 = fail .divisionByZero := by
  simp [rem_euclid]

@[step] theorem add_spec {a b : T} (h : InRange (a + b)) : add a b ⦃ r => r = a + b ⦄ :=
  checked_spec h
@[step] theorem mul_spec {a b : T} (h : InRange (a * b)) : mul a b ⦃ r => r = a * b ⦄ :=
  checked_spec h
@[step] theorem pow_spec {a : T} {e : Std.U32} (h : InRange (a ^ e.val)) :
    pow a e ⦃ r => r = a ^ e.val ⦄ :=
  checked_spec h
@[step] theorem sub_spec {a b : T} (h : b ≤ a) : sub a b ⦃ r => r = a - b ⦄ := by
  simp [sub, h]
@[step] theorem div_spec {a b : T} (hb : b ≠ 0) : SdkModels.U256.div a b ⦃ r => r = a / b ⦄ := by
  simp [SdkModels.U256.div, hb]
@[step] theorem rem_euclid_spec {a b : T} (hb : b ≠ 0) : rem_euclid a b ⦃ r => r = a % b ⦄ := by
  simp [rem_euclid, hb]
@[step] theorem from_u128_spec {Env : Type _} (env : Env) (u : Std.U128) :
    from_u128 env u ⦃ r => r = u.val ⦄ := by
  simp [from_u128]
@[step] theorem eq_spec (a b : T) : eq a b ⦃ r => r = decide (a = b) ⦄ := by simp [eq]

end SdkU256

/-! ## `HostBridge.I256` (fail-closed) -/

namespace HostI256
open SorobanLeanAeneas.HostBridge.I256

private theorem checked_fail {v : Int} (h : ¬ (MIN ≤ v ∧ v ≤ MAX)) :
    checked v = fail .integerOverflow := by
  unfold checked; simp [h]

theorem add_overflow {a b : SorobanLeanAeneas.I256} (h : ¬ (MIN ≤ a + b ∧ a + b ≤ MAX)) :
    add a b = fail .integerOverflow := checked_fail h
theorem sub_overflow {a b : SorobanLeanAeneas.I256} (h : ¬ (MIN ≤ a - b ∧ a - b ≤ MAX)) :
    sub a b = fail .integerOverflow := checked_fail h
theorem mul_overflow {a b : SorobanLeanAeneas.I256} (h : ¬ (MIN ≤ a * b ∧ a * b ≤ MAX)) :
    mul a b = fail .integerOverflow := checked_fail h

theorem div_by_zero (a : SorobanLeanAeneas.I256) :
    HostBridge.I256.div a 0 = fail .divisionByZero := by
  simp [HostBridge.I256.div]

theorem div_min_neg_one : HostBridge.I256.div MIN (-1) = fail .integerOverflow := by
  unfold HostBridge.I256.div; simp only [show (-1 : Int) ≠ 0 by decide, ↓reduceIte]
  apply checked_fail
  simp only [MIN, MAX, SorobanLeanAeneas.I256.MIN, SorobanLeanAeneas.I256.MAX,
    SorobanLean.Host.Math.minI256, SorobanLean.Host.Math.maxI256Exclusive]
  decide

theorem rem_euclid_by_zero (a : SorobanLeanAeneas.I256) :
    rem_euclid a 0 = fail .divisionByZero := by
  simp [rem_euclid]

theorem rem_euclid_min_neg_one : rem_euclid MIN (-1) = fail .integerOverflow := by
  simp [rem_euclid]

theorem to_i128_none {v : SorobanLeanAeneas.I256} (h : ¬ (-2^127 ≤ v ∧ v < 2^127)) :
    to_i128 v = ok none := by
  have hspec := IScalar.tryMkOpt_eq .I128 v
  unfold to_i128
  cases hopt : IScalar.tryMkOpt .I128 v with
  | none => rfl
  | some z =>
    rw [hopt] at hspec
    exfalso; apply h
    have := hspec.2
    simp only [IScalar.inBounds, IScalarTy.numBits] at this
    omega

end HostI256

end SorobanLeanAeneas.Int256Specs
