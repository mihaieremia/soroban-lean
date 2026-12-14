module
public import Aeneas
public import SorobanLeanAeneas.CoreModels
@[expose] public section

/-! # Canonical `soroban_sdk` & Common `core` External Models for Aeneas (`module`)

Provides Lean 4.28 `module`-compatible external models for `soroban_sdk` host types
(`I256`, `U256`, `Timepoint`, `Duration`, `Bytes`, `BytesN`, `Vec`, `Map`), common
`core` iterator/nonzero/saturating helpers (`CoreExtras`), and trace-indexed stateful
audit hooks (`TraceHook`).

All declarations live strictly under `namespace SorobanLeanAeneas.SdkModels` so any
Aeneas-extracted crate's `FunsExternal.lean` can `public import SorobanLeanAeneas.SdkModels`
with zero root-namespace collisions, while `I256` and `U256` operations align
definitionally (`rfl`) with `SorobanLeanAeneas.HostBridge`.
-/

namespace SorobanLeanAeneas.SdkModels

open Aeneas Aeneas.Std Result ControlFlow

/-! ## 1. Signed 256-Bit Host Integer (`soroban_sdk::I256`) -/

namespace I256

/-- Mathematical integer representation of `soroban_sdk::I256`. -/
abbrev T : Type := Int

/-- Smallest representable signed 256-bit integer (`-2^255`). -/
def MIN : Int := -2^255

/-- Largest representable signed 256-bit integer (`2^255 - 1`). -/
def MAX : Int := 2^255 - 1

/-- Predicate stating that `v` fits in signed 256-bit two's-complement range. -/
def InRange (v : Int) : Prop :=
  MIN ≤ v ∧ v ≤ MAX

/-- Host range check returning `v` when `MIN ≤ v ≤ MAX`, else trapping with `.integerOverflow`. -/
def checked (v : Int) : Result T :=
  if MIN ≤ v ∧ v ≤ MAX then ok v else fail .integerOverflow

def clone (a : T) : Result T := ok a

def min_value {Env : Type _} (_ : Env) : Result T := ok MIN

def max_value {Env : Type _} (_ : Env) : Result T := ok MAX

def from_i32 {Env : Type _} (_ : Env) (i : Std.I32) : Result T :=
  ok (i.val : Int)

def from_i128 {Env : Type _} (_ : Env) (i : Std.I128) : Result T :=
  ok (i.val : Int)

def from_u128 {Env : Type _} (_ : Env) (u : Std.U128) : Result T :=
  ok (u.val : Int)

def to_i128 (v : T) : Result (Option Std.I128) :=
  ok (IScalar.tryMkOpt .I128 v)

def to_u128 (v : T) : Result (Option Std.U128) :=
  ok (if 0 ≤ v then UScalar.tryMkOpt .U128 v.toNat else none)

def add (a b : T) : Result T := checked (a + b)

def sub (a b : T) : Result T := checked (a - b)

def mul (a b : T) : Result T := checked (a * b)

def div (a b : T) : Result T :=
  if b = 0 then fail .divisionByZero else checked (Int.tdiv a b)

def rem_euclid (a b : T) : Result T :=
  if b = 0 then fail .divisionByZero
  else if a = MIN ∧ b = -1 then fail .integerOverflow
  else ok (Int.emod a b)

def pow (a : T) (e : Std.U32) : Result T :=
  checked (a ^ e.val)

def checked_add (a b : T) : Result (Option T) :=
  ok (if MIN ≤ a + b ∧ a + b ≤ MAX then some (a + b) else none)

def checked_sub (a b : T) : Result (Option T) :=
  ok (if MIN ≤ a - b ∧ a - b ≤ MAX then some (a - b) else none)

def checked_mul (a b : T) : Result (Option T) :=
  ok (if MIN ≤ a * b ∧ a * b ≤ MAX then some (a * b) else none)

def checked_div (a b : T) : Result (Option T) :=
  ok (if b = 0 then none else
    let q := Int.tdiv a b
    if MIN ≤ q ∧ q ≤ MAX then some q else none)

def checked_rem_euclid (a b : T) : Result (Option T) :=
  ok (if b = 0 then none
    else if a = MIN ∧ b = -1 then none
    else some (Int.emod a b))

def checked_pow (a : T) (e : Std.U32) : Result (Option T) :=
  ok (let p := a ^ e.val
    if MIN ≤ p ∧ p ≤ MAX then some p else none)

def eq (a b : T) : Result Bool :=
  ok (decide (a = b))

def partial_cmp (a b : T) : Result (Option Ordering) :=
  ok (some (compare a b))

def cmp (a b : T) : Result Ordering :=
  ok (compare a b)

/-! ### `I256` Specification Lemmas -/

theorem checked_ok_iff (v r : Int) :
    checked v = ok r ↔ InRange v ∧ r = v := by
  unfold checked InRange
  by_cases h : MIN ≤ v ∧ v ≤ MAX
  · simp [h, eq_comm]
  · simp [h]

theorem from_i128_val {Env : Type _} (env : Env) (i : Std.I128) :
    from_i128 env i = ok (i.val : Int) := rfl

theorem from_i128_inRange (i : Std.I128) : InRange i.val := by
  have hb := i.hBounds
  simp only [IScalarTy.numBits] at hb
  unfold InRange MIN MAX
  omega

theorem to_i128_some_iff (v : T) (r : Std.I128) :
    to_i128 v = ok (some r) ↔ r.val = v := by
  unfold to_i128
  simp only [ok.injEq]
  have hspec := IScalar.tryMkOpt_eq .I128 v
  constructor
  · intro h
    rw [h] at hspec
    exact hspec.1
  · intro hv
    have hr := r.hBounds
    simp only [IScalarTy.numBits] at hr
    cases hopt : IScalar.tryMkOpt .I128 v with
    | none =>
      rw [hopt] at hspec
      exfalso
      apply hspec
      simp only [IScalar.inBounds, IScalarTy.numBits]
      omega
    | some z =>
      rw [hopt] at hspec
      congr 1
      exact IScalar.eq_of_val_eq (by omega)

theorem to_i128_none_iff (v : T) :
    to_i128 v = ok none ↔ ¬ (-2^127 ≤ v ∧ v < 2^127) := by
  unfold to_i128
  simp only [ok.injEq]
  have hspec := IScalar.tryMkOpt_eq .I128 v
  cases hopt : IScalar.tryMkOpt .I128 v with
  | none =>
    rw [hopt] at hspec
    simp only [true_iff]
    exact hspec
  | some z =>
    rw [hopt] at hspec
    simp only [reduceCtorEq, false_iff, Classical.not_not]
    exact hspec.2

theorem add_ok_iff (a b r : T) :
    add a b = ok r ↔ InRange (a + b) ∧ r = a + b :=
  checked_ok_iff (a + b) r

theorem sub_ok_iff (a b r : T) :
    sub a b = ok r ↔ InRange (a - b) ∧ r = a - b :=
  checked_ok_iff (a - b) r

theorem mul_ok_iff (a b r : T) :
    mul a b = ok r ↔ InRange (a * b) ∧ r = a * b :=
  checked_ok_iff (a * b) r

theorem div_ok_iff (a b r : T) :
    div a b = ok r ↔ b ≠ 0 ∧ InRange (Int.tdiv a b) ∧ r = Int.tdiv a b := by
  unfold div
  by_cases hb : b = 0
  · simp [hb]
  · simp [hb, checked_ok_iff]

theorem div_ok_of_nonneg_pos {a b : T}
    (ha : 0 ≤ a) (haMax : a ≤ MAX) (hb : 0 < b) :
    div a b = ok (a / b) := by
  rw [div_ok_iff]
  have ht : Int.tdiv a b = a / b := Int.tdiv_eq_ediv_of_nonneg ha
  rw [ht]
  have hqNonneg : 0 ≤ (a : Int) / (b : Int) := Int.ediv_nonneg ha (Int.le_of_lt hb)
  have hqLe : (a : Int) / (b : Int) ≤ (a : Int) := Int.ediv_le_self b ha
  have hMin : MIN ≤ 0 := by unfold MIN; decide
  exact ⟨Int.ne_of_gt hb, ⟨Int.le_trans hMin hqNonneg, Int.le_trans hqLe haMax⟩, rfl⟩

theorem rem_euclid_ok_iff (a b r : T) :
    rem_euclid a b = ok r ↔ b ≠ 0 ∧ ¬ (a = MIN ∧ b = -1) ∧ r = Int.emod a b := by
  unfold rem_euclid
  by_cases hb : b = 0
  · simp [hb]
  · by_cases hov : a = MIN ∧ b = -1
    · simp [hov]
    · simp [hb, hov, eq_comm]

theorem checked_add_eq_some_iff (a b r : T) :
    checked_add a b = ok (some r) ↔ InRange (a + b) ∧ r = a + b := by
  unfold checked_add InRange
  by_cases h : MIN ≤ a + b ∧ a + b ≤ MAX <;> simp [h, eq_comm]

theorem checked_sub_eq_some_iff (a b r : T) :
    checked_sub a b = ok (some r) ↔ InRange (a - b) ∧ r = a - b := by
  unfold checked_sub InRange
  by_cases h : MIN ≤ a - b ∧ a - b ≤ MAX <;> simp [h, eq_comm]

theorem checked_mul_eq_some_iff (a b r : T) :
    checked_mul a b = ok (some r) ↔ InRange (a * b) ∧ r = a * b := by
  unfold checked_mul InRange
  by_cases h : MIN ≤ a * b ∧ a * b ≤ MAX <;> simp [h, eq_comm]

theorem checked_mul_eq_none_iff (a b : T) :
    checked_mul a b = ok none ↔ ¬ InRange (a * b) := by
  unfold checked_mul InRange
  by_cases h : MIN ≤ a * b ∧ a * b ≤ MAX <;> simp [h]

theorem checked_div_eq_some_iff (a b r : T) :
    checked_div a b = ok (some r) ↔ b ≠ 0 ∧ InRange (Int.tdiv a b) ∧ r = Int.tdiv a b := by
  unfold checked_div InRange
  by_cases hb : b = 0
  · simp [hb]
  · by_cases hq : MIN ≤ Int.tdiv a b ∧ Int.tdiv a b ≤ MAX <;> simp [hb, hq, eq_comm]

theorem checked_rem_euclid_eq_some_iff (a b r : T) :
    checked_rem_euclid a b = ok (some r) ↔
      b ≠ 0 ∧ ¬ (a = MIN ∧ b = -1) ∧ r = Int.emod a b := by
  unfold checked_rem_euclid
  by_cases hb : b = 0
  · simp [hb]
  · by_cases hov : a = MIN ∧ b = -1 <;> simp [hb, hov, eq_comm]

private theorem abs_mul_bound {u v M : Int}
    (hM : 0 ≤ M) (hu : -M ≤ u ∧ u ≤ M) (hv : -M ≤ v ∧ v ≤ M) :
    -(M * M) ≤ u * v ∧ u * v ≤ M * M := by
  by_cases hu0 : 0 ≤ u
  · by_cases hv0 : 0 ≤ v
    · constructor
      · have h1 : 0 ≤ u * v := Int.mul_nonneg hu0 hv0
        have h2 : 0 ≤ M * M := Int.mul_nonneg hM hM
        omega
      · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hu.2 hv0)
          (Int.mul_le_mul_of_nonneg_left hv.2 hM)
    · have hnv : 0 ≤ -v := by omega
      have hprod : (-v) * u ≤ M * M :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : -v ≤ M) hu0)
          (Int.mul_le_mul_of_nonneg_left hu.2 hM)
      have heq : (-v) * u = -(u * v) := by
        rw [Int.neg_mul, Int.mul_comm]
      constructor
      · omega
      · have : u * v ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hu0 (by omega)
        have : 0 ≤ M * M := Int.mul_nonneg hM hM
        omega
  · have hnu : 0 ≤ -u := by omega
    by_cases hv0 : 0 ≤ v
    · have hprod : (-u) * v ≤ M * M :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : -u ≤ M) hv0)
          (Int.mul_le_mul_of_nonneg_left hv.2 hM)
      have heq : (-u) * v = -(u * v) := Int.neg_mul u v
      constructor
      · omega
      · have : u * v ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hv0
        have : 0 ≤ M * M := Int.mul_nonneg hM hM
        omega
    · have hnv : 0 ≤ -v := by omega
      have hprod : (-u) * (-v) ≤ M * M :=
        Int.le_trans (Int.mul_le_mul_of_nonneg_right (by omega : -u ≤ M) hnv)
          (Int.mul_le_mul_of_nonneg_left (by omega : -v ≤ M) hM)
      have heq : (-u) * (-v) = u * v := Int.neg_mul_neg u v
      have hpos : 0 ≤ u * v := by rw [← heq]; exact Int.mul_nonneg hnu hnv
      have hM2 : 0 ≤ M * M := Int.mul_nonneg hM hM
      omega

theorem i128_mul_bound (x y : Std.I128) :
    -(2^254 : Int) ≤ x.val * y.val ∧ x.val * y.val ≤ 2^254 := by
  have hx := x.hBounds
  have hy := y.hBounds
  dsimp only [IScalarTy.numBits] at hx hy
  have h := abs_mul_bound (u := x.val) (v := y.val) (M := (2^127 : Int)) (by decide)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hpow : (2^127 : Int) * 2^127 = 2^254 := by decide
  rw [hpow] at h
  exact h

theorem i128_mul_fits_i256 (x y : Std.I128) : InRange (x.val * y.val) := by
  have h := i128_mul_bound x y
  unfold InRange MIN MAX
  omega

theorem i128_mul_add_fits_i256 (x y z : Std.I128) : InRange (x.val * y.val + z.val) := by
  have hxy := i128_mul_bound x y
  have hz := z.hBounds
  simp only [IScalarTy.numBits] at hz
  unfold InRange MIN MAX
  omega

end I256

/-! ## 2. Unsigned 256-Bit Host Integer (`soroban_sdk::U256`) -/

namespace U256

/-- Mathematical natural-number representation of `soroban_sdk::U256`. -/
abbrev T : Type := Nat

/-- Largest representable unsigned 256-bit integer (`2^256 - 1`). -/
def MAX : Nat := 2^256 - 1

/-- Predicate stating that `v` fits in unsigned 256-bit range (`v < 2^256`). -/
def InRange (v : Nat) : Prop := v < 2^256

/-- Host range check matching `HostBridge.U256.checked` definitionally (`rfl`). -/
def checked (v : Nat) : Result T :=
  if v < 2^256 then ok v else fail .integerOverflow

def clone (a : T) : Result T := ok a

def min_value {Env : Type _} (_ : Env) : Result T := ok 0

def max_value {Env : Type _} (_ : Env) : Result T := ok MAX

def from_u32 {Env : Type _} (_ : Env) (u : Std.U32) : Result T :=
  ok u.val

def from_u128 {Env : Type _} (_ : Env) (u : Std.U128) : Result T :=
  ok u.val

def to_u128 (v : T) : Result (Option Std.U128) :=
  ok (UScalar.tryMkOpt .U128 v)

def add (a b : T) : Result T := checked (a + b)

def sub (a b : T) : Result T :=
  if b ≤ a then ok (a - b) else fail .integerOverflow

def mul (a b : T) : Result T := checked (a * b)

def div (a b : T) : Result T :=
  if b = 0 then fail .divisionByZero else ok (a / b)

def rem_euclid (a b : T) : Result T :=
  if b = 0 then fail .divisionByZero else ok (a % b)

def pow (a : T) (e : Std.U32) : Result T :=
  checked (a ^ e.val)

def checked_add (a b : T) : Result (Option T) :=
  ok (if a + b < 2^256 then some (a + b) else none)

def checked_sub (a b : T) : Result (Option T) :=
  ok (if b ≤ a then some (a - b) else none)

def checked_mul (a b : T) : Result (Option T) :=
  ok (if a * b < 2^256 then some (a * b) else none)

def checked_div (a b : T) : Result (Option T) :=
  ok (if b = 0 then none else some (a / b))

def checked_rem_euclid (a b : T) : Result (Option T) :=
  ok (if b = 0 then none else some (a % b))

def checked_pow (a : T) (e : Std.U32) : Result (Option T) :=
  ok (let p := a ^ e.val
    if p < 2^256 then some p else none)

def eq (a b : T) : Result Bool :=
  ok (decide (a = b))

def partial_cmp (a b : T) : Result (Option Ordering) :=
  ok (some (compare a b))

def cmp (a b : T) : Result Ordering :=
  ok (compare a b)

/-! ### `U256` Specification Lemmas -/

theorem inRange_iff_le_max (v : Nat) : InRange v ↔ v ≤ MAX := by
  unfold InRange MAX
  omega

theorem checked_ok_iff (v r : Nat) :
    checked v = ok r ↔ InRange v ∧ r = v := by
  unfold checked InRange
  by_cases h : v < 2^256
  · rw [ite_eq_left h]
    exact ⟨fun hr => ⟨h, (by simpa using hr.symm)⟩, fun ⟨_, hr⟩ => hr ▸ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun hr => (by simp at hr), fun ⟨hv, _⟩ => absurd hv h⟩

theorem u128_mul_fits_u256 (x y : Std.U128) : InRange (x.val * y.val) := by
  have hx := x.hBounds
  have hy := y.hBounds
  simp only [UScalarTy.numBits] at hx hy
  have hle : x.val * y.val ≤ (2^128 - 1) * (2^128 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold InRange
  omega

theorem add_ok_iff (a b r : T) :
    add a b = ok r ↔ InRange (a + b) ∧ r = a + b :=
  checked_ok_iff (a + b) r

theorem sub_ok_iff (a b r : T) :
    sub a b = ok r ↔ b ≤ a ∧ r = a - b := by
  unfold sub
  by_cases h : b ≤ a <;> simp [h, eq_comm]

theorem mul_ok_iff (a b r : T) :
    mul a b = ok r ↔ InRange (a * b) ∧ r = a * b :=
  checked_ok_iff (a * b) r

theorem div_ok_iff (a b r : T) :
    div a b = ok r ↔ b ≠ 0 ∧ r = a / b := by
  unfold div
  by_cases h : b = 0 <;> simp [h, eq_comm]

theorem rem_euclid_ok_iff (a b r : T) :
    rem_euclid a b = ok r ↔ b ≠ 0 ∧ r = a % b := by
  unfold rem_euclid
  by_cases h : b = 0 <;> simp [h, eq_comm]

theorem checked_add_eq_some_iff (a b r : T) :
    checked_add a b = ok (some r) ↔ InRange (a + b) ∧ r = a + b := by
  unfold checked_add InRange
  by_cases h : a + b < 2^256
  · rw [ite_eq_left h]
    exact ⟨fun hr => ⟨h, (by simpa using hr.symm)⟩, fun ⟨_, hr⟩ => hr ▸ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun hr => (by simp at hr), fun ⟨hv, _⟩ => absurd hv h⟩

theorem checked_sub_eq_some_iff (a b r : T) :
    checked_sub a b = ok (some r) ↔ b ≤ a ∧ r = a - b := by
  unfold checked_sub
  by_cases h : b ≤ a
  · rw [ite_eq_left h]
    exact ⟨fun hr => ⟨h, (by simpa using hr.symm)⟩, fun ⟨_, hr⟩ => hr ▸ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun hr => (by simp at hr), fun ⟨hv, _⟩ => absurd hv h⟩

theorem checked_mul_eq_some_iff (a b r : T) :
    checked_mul a b = ok (some r) ↔ InRange (a * b) ∧ r = a * b := by
  unfold checked_mul InRange
  by_cases h : a * b < 2^256
  · rw [ite_eq_left h]
    exact ⟨fun hr => ⟨h, (by simpa using hr.symm)⟩, fun ⟨_, hr⟩ => hr ▸ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun hr => (by simp at hr), fun ⟨hv, _⟩ => absurd hv h⟩

theorem checked_div_eq_some_iff (a b r : T) :
    checked_div a b = ok (some r) ↔ b ≠ 0 ∧ r = a / b := by
  unfold checked_div
  by_cases h : b = 0 <;> simp [h, eq_comm]

theorem checked_rem_euclid_eq_some_iff (a b r : T) :
    checked_rem_euclid a b = ok (some r) ↔ b ≠ 0 ∧ r = a % b := by
  unfold checked_rem_euclid
  by_cases h : b = 0 <;> simp [h, eq_comm]

end U256

/-! ## 3. Timepoint & Duration (`soroban_sdk::{Timepoint, Duration}`) -/

namespace Timepoint

abbrev T : Type := Std.U64

def from_unix {Env : Type _} (_ : Env) (seconds : Std.U64) : Result T :=
  ok seconds

def to_unix (tp : T) : Result Std.U64 :=
  ok tp

theorem to_unix_from_unix {Env : Type _} (env : Env) (seconds : Std.U64) :
    (do let tp ← from_unix env seconds; to_unix tp) = ok seconds := by
  simp [from_unix, to_unix]

end Timepoint

namespace Duration

abbrev T : Type := Std.U64

def from_seconds {Env : Type _} (_ : Env) (seconds : Std.U64) : Result T :=
  ok seconds

def to_seconds (d : T) : Result Std.U64 :=
  ok d

theorem to_seconds_from_seconds {Env : Type _} (env : Env) (seconds : Std.U64) :
    (do let d ← from_seconds env seconds; to_seconds d) = ok seconds := by
  simp [from_seconds, to_seconds]

end Duration

/-! ## 4. Byte Buffers (`soroban_sdk::{Bytes, BytesN}`) -/

namespace Bytes

abbrev T : Type := List Std.U8

def new {Env : Type _} (_ : Env) : Result T :=
  ok []

def from_slice {Env : Type _} (_ : Env) (s : Slice Std.U8) : Result T :=
  ok s.val

def len (b : T) : Result Std.U32 :=
  UScalar.tryMk .U32 b.length

def is_empty (b : T) : Result Bool :=
  ok b.isEmpty

def get (b : T) (i : Std.U32) : Result (Option Std.U8) :=
  ok (b[i.val]?)

def set (b : T) (i : Std.U32) (v : Std.U8) : Result T :=
  if i.val < b.length then ok (b.set i.val v) else fail .panic

def push_back (b : T) (x : Std.U8) : Result T :=
  ok (b ++ [x])

def append (b other : T) : Result T :=
  ok (b ++ other)

theorem is_empty_new {Env : Type _} (env : Env) :
    (do let b ← new env; is_empty b) = ok true := by
  simp [new, is_empty]

theorem get_set_same (b : T) (i : Std.U32) (v : Std.U8) (h : i.val < b.length) :
    (do let b' ← set b i v; get b' i) = ok (some v) := by
  simp [set, get, h]

/-- `Bytes::copy_into_slice`: the slice's contents become the bytes; traps unless the lengths
agree. Aeneas returns the updated `&mut [u8]` argument. -/
def copy_into_slice (b : T) (s : Slice Std.U8) : Result (Slice Std.U8) :=
  if h : b.length = s.val.length then ok (Slice.from b (h ▸ s.property)) else fail .panic

theorem copy_into_slice_ok_iff (b : T) (s s' : Slice Std.U8) :
    copy_into_slice b s = ok s' ↔ b.length = s.val.length ∧ s'.val = b := by
  unfold copy_into_slice
  by_cases h : b.length = s.val.length
  · rw [dif_pos h]
    simp only [ok.injEq, h, true_and]
    constructor
    · rintro rfl; exact Slice.from_val _ _
    · intro hv; rw [Slice.eq_iff, Slice.from_val, hv]
  · simp [h, Result.fail_eq_vis]

theorem copy_into_slice_len_mismatch (b : T) (s : Slice Std.U8) (h : b.length ≠ s.val.length) :
    copy_into_slice b s = fail .panic := by
  simp [copy_into_slice, h]

end Bytes

namespace BytesN

abbrev T (N : Std.Usize) : Type := Aeneas.Std.Array Std.U8 N

def from_array {Env : Type _} {N : Std.Usize} (_ : Env)
    (arr : Aeneas.Std.Array Std.U8 N) : Result (T N) :=
  ok arr

def to_array {N : Std.Usize} (b : T N) : Result (Aeneas.Std.Array Std.U8 N) :=
  ok b

def eq {N : Std.Usize} (a b : T N) : Result Bool :=
  ok (decide (a = b))

theorem to_array_from_array {Env : Type _} {N : Std.Usize} (env : Env)
    (arr : Aeneas.Std.Array Std.U8 N) :
    (do let b ← from_array env arr; to_array b) = ok arr := by
  simp [from_array, to_array]

theorem eq_true_iff {N : Std.Usize} (a b : T N) :
    eq a b = ok true ↔ a = b := by
  simp [eq]

end BytesN

/-! ## 5. Host Collections (`soroban_sdk::{Vec, Map}`) -/

namespace Vec

def clone {T : Type _} (v : List T) : Result (List T) :=
  ok v

def new (T : Type _) {Env : Type _} (_ : Env) : Result (List T) :=
  ok []

def len {T : Type _} (v : List T) : Result Std.U32 :=
  UScalar.tryMk .U32 v.length

def is_empty {T : Type _} (v : List T) : Result Bool :=
  ok v.isEmpty

def get {T : Type _} (v : List T) (i : Std.U32) : Result (Option T) :=
  ok (v[i.val]?)

def set {T : Type _} (v : List T) (i : Std.U32) (x : T) : Result (List T) :=
  if i.val < v.length then ok (v.set i.val x) else fail .panic

def remove {T : Type _} (v : List T) (i : Std.U32) : Result (Option Unit × List T) :=
  if i.val < v.length then ok (some (), v.eraseIdx i.val) else ok (none, v)

def push_back {T : Type _} (v : List T) (x : T) : Result (List T) :=
  ok (v ++ [x])

def append {T : Type _} (v other : List T) : Result (List T) :=
  ok (v ++ other)

open Classical in
noncomputable def contains {T : Type _} (v : List T) (x : T) : Result Bool :=
  ok (v.any (fun e => decide (e = x)))

def iter {T : Type _} (v : List T) : Result (List T) :=
  ok v

def iter_next {T : Type _} (it : List T) : Result (Option T × List T) :=
  match it with
  | [] => ok (none, [])
  | x :: xs => ok (some x, xs)

theorem contains_true_iff {T : Type _} (v : List T) (x : T) :
    contains v x = ok true ↔ x ∈ v := by
  classical
  unfold contains
  simp only [ok.injEq, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, rfl⟩; exact he
  · intro hx; exact ⟨x, hx, rfl⟩

theorem iter_next_cons {T : Type _} (x : T) (xs : List T) :
    iter_next (x :: xs) = ok (some x, xs) := rfl

theorem iter_next_nil {T : Type _} :
    iter_next ([] : List T) = ok (none, []) := rfl

end Vec

namespace Map

def clone {K V : Type _} (m : List (K × V)) : Result (List (K × V)) :=
  ok m

def new (K V : Type _) {Env : Type _} (_ : Env) : Result (List (K × V)) :=
  ok []

def len {K V : Type _} (m : List (K × V)) : Result Std.U32 :=
  UScalar.tryMk .U32 m.length

def is_empty {K V : Type _} (m : List (K × V)) : Result Bool :=
  ok m.isEmpty

open Classical in
noncomputable def get {K V : Type _} (m : List (K × V)) (k : K) : Result (Option V) :=
  ok ((m.find? (fun e => decide (e.1 = k))).map Prod.snd)

open Classical in
noncomputable def setAux {K V : Type _} (k : K) (v : V) : List (K × V) → List (K × V)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' = k then (k, v) :: rest else (k', v') :: setAux k v rest

noncomputable def set {K V : Type _} (m : List (K × V)) (k : K) (v : V) :
    Result (List (K × V)) :=
  ok (setAux k v m)

open Classical in
noncomputable def contains_key {K V : Type _} (m : List (K × V)) (k : K) : Result Bool :=
  ok (m.any (fun e => decide (e.1 = k)))

open Classical in
noncomputable def remove {K V : Type _} (m : List (K × V)) (k : K) :
    Result (Option Unit × List (K × V)) :=
  if m.any (fun e => decide (e.1 = k)) then
    ok (some (), m.filter (fun e => !decide (e.1 = k)))
  else
    ok (none, m)

def keys {K V : Type _} (m : List (K × V)) : Result (List K) :=
  ok (m.map Prod.fst)

def iter {K V : Type _} (m : List (K × V)) : Result (List (K × V)) :=
  ok m

theorem get_new (K V : Type _) {Env : Type _} (env : Env) (k : K) :
    (do let m ← new K V env; get m k) = ok none := by
  simp [new, get]

private theorem find_setAux_same {K V : Type _} (m : List (K × V)) (k : K) (v : V) :
    open Classical in
    ((setAux k v m).find? (fun e => decide (e.1 = k))).map Prod.snd = some v := by
  classical
  induction m with
  | nil => simp [setAux]
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases h : k' = k
    · simp [setAux, h]
    · simp [setAux, h, ih]

private theorem find_setAux_ne {K V : Type _} (m : List (K × V)) (k k2 : K) (v : V)
    (hne : k2 ≠ k) :
    open Classical in
    ((setAux k v m).find? (fun e => decide (e.1 = k2))).map Prod.snd =
      (m.find? (fun e => decide (e.1 = k2))).map Prod.snd := by
  classical
  induction m with
  | nil =>
    have hne' : k ≠ k2 := Ne.symm hne
    simp [setAux, hne']
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases hk : k' = k
    · subst hk
      have hne' : k' ≠ k2 := Ne.symm hne
      simp [setAux, hne']
    · by_cases hk2 : k' = k2
      · subst hk2
        simp [setAux, hne]
      · simp [setAux, hk, hk2, ih]

theorem get_set_same {K V : Type _} (m : List (K × V)) (k : K) (v : V) :
    (do let m' ← set m k v; get m' k) = ok (some v) := by
  simp [set, get, find_setAux_same]

theorem get_set_ne {K V : Type _} (m : List (K × V)) (k k2 : K) (v : V) (hne : k2 ≠ k) :
    (do let m' ← set m k v; get m' k2) = get m k2 := by
  simp [set, get, find_setAux_ne m k k2 v hne]

/-- `Map::env`: the map's environment. Models use a stateless `Unit` environment. -/
def env {K V : Type _} (_ : List (K × V)) : Result Unit :=
  ok ()

theorem env_ok {K V : Type _} (m : List (K × V)) : env m = ok () := rfl

/-- `Map::get_unchecked`: the value at `k`, trapping when `k` is absent. -/
noncomputable def get_unchecked {K V : Type _} (m : List (K × V)) (k : K) : Result V := do
  let o ← get m k
  match o with
  | some v => ok v
  | none => fail .panic

theorem get_unchecked_eq_ok_iff {K V : Type _} (m : List (K × V)) (k : K) (v : V) :
    get_unchecked m k = ok v ↔ get m k = ok (some v) := by
  classical
  unfold get_unchecked get
  cases (m.find? (fun e => decide (e.1 = k))).map Prod.snd <;> simp [Result.fail_eq_vis]

theorem get_unchecked_fail_of_get_none {K V : Type _} (m : List (K × V)) (k : K)
    (h : get m k = ok none) : get_unchecked m k = fail .panic := by
  simp [get_unchecked, h]

theorem get_unchecked_set_same {K V : Type _} (m : List (K × V)) (k : K) (v : V) :
    (do let m' ← set m k v; get_unchecked m' k) = ok v := by
  have h := get_set_same m k v
  simp only [set, bind_ok] at h ⊢
  exact (get_unchecked_eq_ok_iff _ _ _).mpr h

end Map

/-! ## 6. Common `core` Helpers Left External by Aeneas (`CoreExtras`) -/

namespace CoreExtras

/-- `<[T; N] as IntoIterator>::into_iter`: yields array elements front to back. -/
def array_into_iter {T : Type _} {N : Std.Usize} (a : Aeneas.Std.Array T N) :
    Result (List T) :=
  ok a.val

/-- `<core::array::IntoIter<T, N> as Iterator>::next`: pops the next element or `None`. -/
def array_iter_next {T : Type _} (it : List T) : Result (Option T × List T) :=
  match it with
  | [] => ok (none, [])
  | x :: xs => ok (some x, xs)

/-- `NonZeroU64::new`: returns `Some(x)` iff `x != 0`, else `None` (accepting any
crate-local `ZeroablePrimitive` trait dictionary). -/
def nonZeroU64_new {Inst : Type _} (_ : Inst) (x : Std.U64) : Result (Option Std.U64) :=
  ok (if x.val = 0 then none else some x)

/-- `NonZeroU64::get`: unwraps the underlying `u64`. -/
def nonZeroU64_get {Inst : Type _} (_ : Inst) (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `i128::saturating_add`: exact sum clamped to `[i128::MIN, i128::MAX]`. -/
def i128_saturating_add (a b : Std.I128) : Result Std.I128 :=
  IScalar.tryMk .I128 (max (-2^127) (min (2^127 - 1) (a.val + b.val)))

/-- `i128::saturating_sub`: exact difference clamped to `[i128::MIN, i128::MAX]`. -/
def i128_saturating_sub (a b : Std.I128) : Result Std.I128 :=
  IScalar.tryMk .I128 (max (-2^127) (min (2^127 - 1) (a.val - b.val)))

/-- `u32::saturating_add`: exact sum clamped to `u32::MAX`. -/
def u32_saturating_add (a b : Std.U32) : Result Std.U32 :=
  UScalar.tryMk .U32 (min (2^32 - 1) (a.val + b.val))

/-- `u64::saturating_add`: exact sum clamped to `u64::MAX`. -/
def u64_saturating_add (a b : Std.U64) : Result Std.U64 :=
  UScalar.tryMk .U64 (min (2^64 - 1) (a.val + b.val))

theorem nonZeroU64_new_some_iff {Inst : Type _} (inst : Inst) (x r : Std.U64) :
    nonZeroU64_new inst x = ok (some r) ↔ x.val ≠ 0 ∧ r = x := by
  unfold nonZeroU64_new
  by_cases h : x.val = 0
  · rw [ite_eq_left h]
    exact ⟨fun hr => (by simp at hr), fun ⟨hne, _⟩ => absurd h hne⟩
  · rw [ite_eq_right h]
    exact ⟨fun hr => ⟨h, (by simpa using hr.symm)⟩, fun ⟨_, hr⟩ => hr ▸ rfl⟩

theorem i128_saturating_add_spec (a b : Std.I128) :
    ∃ r : Std.I128, i128_saturating_add a b = ok r ∧
      r.val = max (-2^127) (min (2^127 - 1) (a.val + b.val)) := by
  let v : Int := max (-2^127) (min (2^127 - 1) (a.val + b.val))
  have hspec := IScalar.tryMkOpt_eq .I128 v
  unfold i128_saturating_add IScalar.tryMk
  change ∃ r, Result.ofOption (IScalar.tryMkOpt .I128 v) .integerOverflow = ok r ∧ r.val = v
  cases hopt : IScalar.tryMkOpt .I128 v with
  | none =>
    rw [hopt] at hspec
    exfalso
    apply hspec
    dsimp only [IScalar.inBounds, IScalarTy.numBits, v]
    omega
  | some r =>
    rw [hopt] at hspec
    exact ⟨r, rfl, hspec.1⟩

theorem i128_saturating_sub_spec (a b : Std.I128) :
    ∃ r : Std.I128, i128_saturating_sub a b = ok r ∧
      r.val = max (-2^127) (min (2^127 - 1) (a.val - b.val)) := by
  let v : Int := max (-2^127) (min (2^127 - 1) (a.val - b.val))
  have hspec := IScalar.tryMkOpt_eq .I128 v
  unfold i128_saturating_sub IScalar.tryMk
  change ∃ r, Result.ofOption (IScalar.tryMkOpt .I128 v) .integerOverflow = ok r ∧ r.val = v
  cases hopt : IScalar.tryMkOpt .I128 v with
  | none =>
    rw [hopt] at hspec
    exfalso
    apply hspec
    dsimp only [IScalar.inBounds, IScalarTy.numBits, v]
    omega
  | some r =>
    rw [hopt] at hspec
    exact ⟨r, rfl, hspec.1⟩

theorem u32_saturating_add_spec (a b : Std.U32) :
    ∃ r : Std.U32, u32_saturating_add a b = ok r ∧
      r.val = min (2^32 - 1) (a.val + b.val) := by
  let v : Nat := min (2^32 - 1) (a.val + b.val)
  have hspec := UScalar.tryMkOpt_eq .U32 v
  unfold u32_saturating_add UScalar.tryMk
  change ∃ r, Result.ofOption (UScalar.tryMkOpt .U32 v) .integerOverflow = ok r ∧ r.val = v
  cases hopt : UScalar.tryMkOpt .U32 v with
  | none =>
    rw [hopt] at hspec
    exfalso
    apply hspec
    dsimp only [UScalar.inBounds, UScalarTy.numBits, v]
    omega
  | some r =>
    rw [hopt] at hspec
    exact ⟨r, rfl, hspec.1⟩

theorem u64_saturating_add_spec (a b : Std.U64) :
    ∃ r : Std.U64, u64_saturating_add a b = ok r ∧
      r.val = min (2^64 - 1) (a.val + b.val) := by
  let v : Nat := min (2^64 - 1) (a.val + b.val)
  have hspec := UScalar.tryMkOpt_eq .U64 v
  unfold u64_saturating_add UScalar.tryMk
  change ∃ r, Result.ofOption (UScalar.tryMkOpt .U64 v) .integerOverflow = ok r ∧ r.val = v
  cases hopt : UScalar.tryMkOpt .U64 v with
  | none =>
    rw [hopt] at hspec
    exfalso
    apply hspec
    dsimp only [UScalar.inBounds, UScalarTy.numBits, v]
    omega
  | some r =>
    rw [hopt] at hspec
    exact ⟨r, rfl, hspec.1⟩

end CoreExtras

/-! ## 7. Trace-Indexed Stateful Audit Hook Primitives (`TraceHook`)

Purely functional `&Env` functions in Aeneas cannot collapse two consecutive host reads
(such as pre/post token balances around an external transfer or swap callback) into a
single uninterpreted function of `Address`, which would falsely force `before = after`.
Threading a trace-indexed `ReadTape` / `BalanceDeltaTape` or `TempLockState` models
sequential external observations and temporary reentrancy locks cleanly without axioms.
-/

namespace TraceHook

/-- Sequential read tape yielding one external observation per host read call. -/
abbrev ReadTape (α : Type) : Type := List α

/-- Pops the next scheduled observation from a `ReadTape`, trapping when exhausted. -/
def popRead {α : Type} (tape : ReadTape α) : Result (α × ReadTape α) :=
  match tape with
  | [] => fail .panic
  | x :: xs => ok (x, xs)

theorem popRead_cons {α : Type} (x : α) (xs : ReadTape α) :
    popRead (x :: xs) = ok (x, xs) := rfl

theorem popRead_nil {α : Type} :
    popRead ([] : ReadTape α) = fail .panic := rfl

/-- Sequential token-balance tape (`before :: after :: rest`) for balance-delta accounting. -/
abbrev BalanceDeltaTape : Type := ReadTape Int

/-- Reads one token-balance observation from `BalanceDeltaTape`. -/
def readBalance (tape : BalanceDeltaTape) : Result (Int × BalanceDeltaTape) :=
  popRead tape

/-- Reads two consecutive token-balance observations (`before` then `after`). -/
def readBeforeAfter (tape : BalanceDeltaTape) : Result (Int × Int × BalanceDeltaTape) := do
  let (before, t1) ← readBalance tape
  let (after, t2) ← readBalance t1
  ok (before, after, t2)

theorem readBeforeAfter_cons (before after : Int) (rest : BalanceDeltaTape) :
    readBeforeAfter (before :: after :: rest) = ok (before, after, rest) := by
  simp [readBeforeAfter, readBalance, popRead]

/-- Two consecutive balance reads in a single execution are NOT forced equal: any distinct
`before ≠ after` pair on the tape yields `b1 = before ≠ after = b2`. -/
theorem consecutive_balance_reads_not_forced_equal :
    ∃ (tape : BalanceDeltaTape) (b1 b2 : Int) (rest : BalanceDeltaTape),
      readBeforeAfter tape = ok (b1, b2, rest) ∧ b1 ≠ b2 :=
  ⟨[100, 250], 100, 250, [], readBeforeAfter_cons 100 250 [], by decide⟩

/-- Refunding at most the measured balance delta `after - before` preserves the contract's
pre-existing balance `before` (and when `before ≤ after`, the delta `after - before` is
non-negative so valid non-negative refunds exist). -/
theorem delta_refund_preserves_preBalance {before after refund : Int}
    (_hGain : before ≤ after) (hRefund : refund ≤ after - before) :
    before ≤ after - refund := by
  omega

/-- Temporary reentrancy / flash-loan lock state. -/
structure TempLockState where
  locked : Bool := false
  deriving DecidableEq, Repr

/-- Acquires the temporary lock, failing if already held (`locked = true`). -/
def acquireLock (s : TempLockState) : Result TempLockState :=
  if s.locked then fail .panic else ok { s with locked := true }

/-- Releases the temporary lock. -/
def releaseLock (_ : TempLockState) : Result TempLockState :=
  ok { locked := false }

theorem acquireLock_unlocked (s : TempLockState) (h : s.locked = false) :
    acquireLock s = ok { locked := true } := by
  cases s with
  | mk l =>
    simp at h
    subst h
    rfl

/-- Reentrant `acquireLock` fails whenever `locked = true`. -/
theorem acquireLock_reentrant_fails (s : TempLockState) (h : s.locked = true) :
    acquireLock s = fail .panic := by
  simp [acquireLock, h]

/-- Two back-to-back `acquireLock` calls without an intervening `releaseLock` always fail. -/
theorem acquireLock_twice_fails (s : TempLockState) :
    (do let s1 ← acquireLock s; acquireLock s1) = fail .panic := by
  cases h : s.locked <;> simp [acquireLock, h]

theorem acquire_release_roundtrip (s : TempLockState) (h : s.locked = false) :
    (do let s1 ← acquireLock s; releaseLock s1) = ok s := by
  cases s with
  | mk l =>
    simp at h
    subst h
    simp [acquireLock, releaseLock]

end TraceHook

end SorobanLeanAeneas.SdkModels
