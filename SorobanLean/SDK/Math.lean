import SorobanLean.Host.Math

namespace SorobanLean.SDK.Math

open SorobanLean.Host.Math (ArithmeticError U32 Word)

abbrev Narrow := BitVec 128
abbrev ArithmeticResult := Except ArithmeticError Word
abbrev CheckedResult := Except ArithmeticError (Option Word)

/--
A checked SDK wrapper returns `none` when its own guard rejects the inputs.
A call taken after the guard retains the host's error. The thunk represents
the fact that the rejected path does not invoke the host operation.
-/
def checkedAfterGuard {Error Result : Type} (invalid : Bool)
    (call : Unit → Except Error Result) : Except Error (Option Result) :=
  if invalid then .ok none else (call ()).map some

theorem checked_after_guard_rejects {Error Result : Type}
    (call : Unit → Except Error Result) : checkedAfterGuard true call = .ok none := rfl

theorem checked_after_guard_preserves_error {Error Result : Type}
    (call : Unit → Except Error Result) (error : Error) (h : call () = .error error) :
    checkedAfterGuard false call = .error error := by
  simp [checkedAfterGuard, h, Except.map]

theorem map_checked_after_guard {Error Result Decoded : Type}
    (decode : Result → Decoded) (invalid : Bool) (call : Unit → Except Error Result) :
    (checkedAfterGuard invalid call).map (Option.map decode) =
      checkedAfterGuard invalid (fun _ => (call ()).map decode) := by
  cases invalid <;> cases h : call () <;> simp [checkedAfterGuard, h, Except.map]

private theorem checked_after_guard_ite_spec {Result Decoded : Type}
    (decode : Result → Decoded) (P : Prop) [Decidable P] (guard : Bool)
    (hguard : guard = true ↔ ¬ P) (call : Unit → Except ArithmeticError Result)
    (val : Decoded)
    (hcall : (call ()).map decode = if P then .ok val else .error .arithDomain) :
    (checkedAfterGuard guard call).map (Option.map decode) =
      if P then .ok (some val) else .ok none := by
  rw [map_checked_after_guard, hcall]
  by_cases hp : P
  · simp [checkedAfterGuard, show guard = false by cases hb : guard <;> simp_all, hp, Except.map]
  · simp [checkedAfterGuard, hguard.mpr hp, hp]

private theorem checked_after_guard_ite_neg_spec {Result Decoded : Type}
    (decode : Result → Decoded) (P : Prop) [Decidable P] (guard : Bool)
    (hguard : guard = true ↔ P) (call : Unit → Except ArithmeticError Result)
    (val : Decoded)
    (hcall : (call ()).map decode = if P then .error .arithDomain else .ok val) :
    (checkedAfterGuard guard call).map (Option.map decode) =
      if P then .ok none else .ok (some val) := by
  simpa [ite_not] using checked_after_guard_ite_spec decode (¬ P) guard (by simpa using hguard)
    call val (by simpa [ite_not] using hcall)

/-!
The methods below project the arithmetic behavior of valid SDK numbers. The
direct checked imports represent guest Void as `none`. Host metering,
value representation, and SDK environment checks belong to the guest bridge.
-/
namespace U256

abbrev add := Host.Math.u256_add
abbrev sub := Host.Math.u256_sub
abbrev mul := Host.Math.u256_mul
abbrev div := Host.Math.u256_div
abbrev rem_euclid := Host.Math.u256_rem_euclid
abbrev pow := Host.Math.u256_pow
abbrev shl := Host.Math.u256_shl
abbrev shr := Host.Math.u256_shr

def checked_add (lhs rhs : Word) : CheckedResult := .ok (Host.Math.u256_checked_add lhs rhs)
def checked_sub (lhs rhs : Word) : CheckedResult := .ok (Host.Math.u256_checked_sub lhs rhs)
def checked_mul (lhs rhs : Word) : CheckedResult := .ok (Host.Math.u256_checked_mul lhs rhs)
def checked_pow (lhs : Word) (rhs : U32) : CheckedResult := .ok (Host.Math.u256_checked_pow lhs rhs)

def checked_div (lhs rhs : Word) : CheckedResult := checkedAfterGuard (decide (rhs.toNat = 0)) (fun _ => div lhs rhs)
def checked_rem_euclid (lhs rhs : Word) : CheckedResult := checkedAfterGuard (decide (rhs.toNat = 0)) (fun _ => rem_euclid lhs rhs)
def checked_shl (lhs : Word) (rhs : U32) : CheckedResult := checkedAfterGuard (decide (256 ≤ rhs.toNat)) (fun _ => shl lhs rhs)
def checked_shr (lhs : Word) : U32 → CheckedResult := fun rhs => checkedAfterGuard (decide (256 ≤ rhs.toNat)) (fun _ => shr lhs rhs)

theorem checked_add_spec (lhs rhs : Word) :
    (checked_add lhs rhs).map (Option.map BitVec.toNat) = .ok (Host.Math.unsignedRange (lhs.toNat + rhs.toNat)) :=
  congrArg Except.ok (Host.Math.u256_checked_add_spec lhs rhs)
theorem checked_sub_spec (lhs rhs : Word) :
    (checked_sub lhs rhs).map (Option.map BitVec.toNat) =
      .ok (if rhs.toNat ≤ lhs.toNat then some (lhs.toNat - rhs.toNat) else none) :=
  congrArg Except.ok (Host.Math.u256_checked_sub_spec lhs rhs)
theorem checked_mul_spec (lhs rhs : Word) :
    (checked_mul lhs rhs).map (Option.map BitVec.toNat) = .ok (Host.Math.unsignedRange (lhs.toNat * rhs.toNat)) :=
  congrArg Except.ok (Host.Math.u256_checked_mul_spec lhs rhs)
theorem checked_pow_spec (lhs : Word) (rhs : U32) :
    (checked_pow lhs rhs).map (Option.map BitVec.toNat) = .ok (Host.Math.unsignedRange (lhs.toNat ^ rhs.toNat)) :=
  congrArg Except.ok (Host.Math.u256_checked_pow_spec lhs rhs)
theorem checked_div_spec (lhs rhs : Word) :
    (checked_div lhs rhs).map (Option.map BitVec.toNat) =
      if rhs.toNat = 0 then .ok none else .ok (some (lhs.toNat / rhs.toNat)) :=
  checked_after_guard_ite_neg_spec BitVec.toNat (rhs.toNat = 0) _ (by simp) _ _ (Host.Math.u256_div_spec lhs rhs)
theorem checked_rem_euclid_spec (lhs rhs : Word) :
    (checked_rem_euclid lhs rhs).map (Option.map BitVec.toNat) =
      if rhs.toNat = 0 then .ok none else .ok (some (lhs.toNat % rhs.toNat)) :=
  checked_after_guard_ite_neg_spec BitVec.toNat (rhs.toNat = 0) _ (by simp) _ _ (Host.Math.u256_rem_euclid_spec lhs rhs)
theorem checked_shl_spec (lhs : Word) (rhs : U32) :
    (checked_shl lhs rhs).map (Option.map BitVec.toNat) =
      if rhs.toNat < 256 then .ok (some ((lhs.toNat * 2^rhs.toNat) % 2^256)) else .ok none :=
  checked_after_guard_ite_spec BitVec.toNat (rhs.toNat < 256) _ (by simp) _ _ (Host.Math.u256_shl_spec lhs rhs)
theorem checked_shr_spec (lhs : Word) (rhs : U32) :
    (checked_shr lhs rhs).map (Option.map BitVec.toNat) =
      if rhs.toNat < 256 then .ok (some (lhs.toNat / 2^rhs.toNat)) else .ok none :=
  checked_after_guard_ite_spec BitVec.toNat (rhs.toNat < 256) _ (by simp) _ _ (Host.Math.u256_shr_spec lhs rhs)

abbrev add_spec := @Host.Math.u256_add_spec
abbrev sub_spec := @Host.Math.u256_sub_spec
abbrev mul_spec := @Host.Math.u256_mul_spec
abbrev div_spec := @Host.Math.u256_div_spec
abbrev rem_euclid_spec := @Host.Math.u256_rem_euclid_spec
abbrev pow_spec := @Host.Math.u256_pow_spec
abbrev shl_spec := @Host.Math.u256_shl_spec
abbrev shr_spec := @Host.Math.u256_shr_spec

def from_u32 (value : U32) : Word := value.setWidth 256
def from_u128 (value : Narrow) : Word := value.setWidth 256

def to_u128 (word : Word) : Option Narrow :=
  let low := word.setWidth 128
  if from_u128 low = word then some low else none

theorem from_u32_spec (value : U32) : (from_u32 value).toNat = value.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)

theorem from_u128_spec (value : Narrow) : (from_u128 value).toNat = value.toNat :=
  BitVec.toNat_setWidth_of_le (by decide)

theorem from_u128_halves (value : Narrow) : from_u128 value = 0#128 ++ value :=
  BitVec.setWidth_eq_append (by decide)

theorem to_u128_halves (high low : Narrow) :
    to_u128 (high ++ low) = if high = 0#128 then some low else none := by
  have equal : 0#128 ++ low = high ++ low ↔ high = 0#128 := (BitVec.append_left_inj low).trans eq_comm
  simp only [to_u128, BitVec.setWidth_append_eq_right, from_u128_halves, equal]

private theorem zero_extend_truncation_iff (word : Word) :
    from_u128 (word.setWidth 128) = word ↔ word.toNat < 2^128 := by
  constructor
  · intro h; have d := congrArg BitVec.toNat h; rw [from_u128_spec] at d; rw [← d]; exact (word.setWidth 128).isLt
  · intro h; apply BitVec.toNat_inj.mp; rw [from_u128_spec, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem to_u128_spec (word : Word) :
    (to_u128 word).map BitVec.toNat = if word.toNat < 2^128 then some word.toNat else none := by
  by_cases h : word.toNat < 2^128
  · have recover := (zero_extend_truncation_iff word).mpr h
    have decoded := congrArg BitVec.toNat recover
    rw [from_u128_spec] at decoded
    simp only [to_u128, ite_eq_left h, ite_eq_left recover, Option.map_some, decoded]
  · simp [to_u128, h, mt (zero_extend_truncation_iff word).mp h]

theorem to_u128_from_u128 (value : Narrow) : to_u128 (from_u128 value) = some value := by
  simp [to_u128, show (from_u128 value).setWidth 128 = value by simp [from_u128, BitVec.setWidth_setWidth_of_le]]

/-! ### Direct Introduction, Elimination & Error Lemmas -/

abbrev add_eq_ok_iff := @Host.Math.u256_add_eq_ok_iff
abbrev add_eq_ok := @Host.Math.u256_add_eq_ok
abbrev add_overflow := @Host.Math.u256_add_overflow
abbrev sub_eq_ok_iff := @Host.Math.u256_sub_eq_ok_iff
abbrev sub_eq_ok := @Host.Math.u256_sub_eq_ok
abbrev sub_underflow := @Host.Math.u256_sub_underflow
abbrev mul_eq_ok_iff := @Host.Math.u256_mul_eq_ok_iff
abbrev mul_eq_ok := @Host.Math.u256_mul_eq_ok
abbrev mul_overflow := @Host.Math.u256_mul_overflow
abbrev div_eq_ok_iff := @Host.Math.u256_div_eq_ok_iff
abbrev div_eq_ok := @Host.Math.u256_div_eq_ok
abbrev div_zero := @Host.Math.u256_div_zero
abbrev rem_eq_ok_iff := @Host.Math.u256_rem_eq_ok_iff
abbrev rem_eq_ok := @Host.Math.u256_rem_eq_ok
abbrev rem_zero := @Host.Math.u256_rem_zero
abbrev pow_eq_ok := @Host.Math.u256_pow_eq_ok

theorem checked_add_eq_ok {lhs rhs : Word} (fits : lhs.toNat + rhs.toNat < 2^256) :
    checked_add lhs rhs = .ok (some (BitVec.ofNat 256 (lhs.toNat + rhs.toNat))) :=
  congrArg Except.ok (Host.Math.some_of_arithmeticResult_eq_ok (Host.Math.u256_add_eq_ok fits))
theorem checked_sub_eq_ok {lhs rhs : Word} (ordered : rhs.toNat ≤ lhs.toNat) :
    checked_sub lhs rhs = .ok (some (BitVec.ofNat 256 (lhs.toNat - rhs.toNat))) :=
  congrArg Except.ok (Host.Math.some_of_arithmeticResult_eq_ok (Host.Math.u256_sub_eq_ok ordered))
theorem checked_mul_eq_ok {lhs rhs : Word} (fits : lhs.toNat * rhs.toNat < 2^256) :
    checked_mul lhs rhs = .ok (some (BitVec.ofNat 256 (lhs.toNat * rhs.toNat))) :=
  congrArg Except.ok (Host.Math.some_of_arithmeticResult_eq_ok (Host.Math.u256_mul_eq_ok fits))
theorem checked_div_eq_ok {lhs rhs : Word} (nonzero : rhs.toNat ≠ 0) :
    checked_div lhs rhs = .ok (some (BitVec.ofNat 256 (lhs.toNat / rhs.toNat))) := by
  simp [checked_div, checkedAfterGuard, nonzero, Host.Math.u256_div_eq_ok nonzero, Except.map]
theorem checked_rem_eq_ok {lhs rhs : Word} (nonzero : rhs.toNat ≠ 0) :
    checked_rem_euclid lhs rhs = .ok (some (BitVec.ofNat 256 (lhs.toNat % rhs.toNat))) := by
  simp [checked_rem_euclid, checkedAfterGuard, nonzero, Host.Math.u256_rem_eq_ok nonzero, Except.map]

end U256

namespace I256

abbrev add := Host.Math.i256_add
abbrev sub := Host.Math.i256_sub
abbrev mul := Host.Math.i256_mul
abbrev div := Host.Math.i256_div
abbrev rem_euclid := Host.Math.i256_rem_euclid
abbrev pow := Host.Math.i256_pow
abbrev shl := Host.Math.i256_shl
abbrev shr := Host.Math.i256_shr

def checked_add (lhs rhs : Word) : CheckedResult := .ok (Host.Math.i256_checked_add lhs rhs)
def checked_sub (lhs rhs : Word) : CheckedResult := .ok (Host.Math.i256_checked_sub lhs rhs)
def checked_mul (lhs rhs : Word) : CheckedResult := .ok (Host.Math.i256_checked_mul lhs rhs)
def checked_pow (lhs : Word) (rhs : U32) : CheckedResult := .ok (Host.Math.i256_checked_pow lhs rhs)

def checked_div (lhs rhs : Word) : CheckedResult := checkedAfterGuard (Host.Math.invalidSignedDivision lhs rhs) (fun _ => div lhs rhs)
def checked_rem_euclid (lhs rhs : Word) : CheckedResult := checkedAfterGuard (Host.Math.invalidSignedDivision lhs rhs) (fun _ => rem_euclid lhs rhs)
def checked_shl (lhs : Word) (rhs : U32) : CheckedResult := checkedAfterGuard (decide (256 ≤ rhs.toNat)) (fun _ => shl lhs rhs)
def checked_shr (lhs : Word) (rhs : U32) : CheckedResult := checkedAfterGuard (decide (256 ≤ rhs.toNat)) (fun _ => shr lhs rhs)

theorem checked_add_spec (lhs rhs : Word) :
    (checked_add lhs rhs).map (Option.map BitVec.toInt) = .ok (Host.Math.signedRange (lhs.toInt + rhs.toInt)) :=
  congrArg Except.ok (Host.Math.i256_checked_add_spec lhs rhs)
theorem checked_sub_spec (lhs rhs : Word) :
    (checked_sub lhs rhs).map (Option.map BitVec.toInt) = .ok (Host.Math.signedRange (lhs.toInt - rhs.toInt)) :=
  congrArg Except.ok (Host.Math.i256_checked_sub_spec lhs rhs)
theorem checked_mul_spec (lhs rhs : Word) :
    (checked_mul lhs rhs).map (Option.map BitVec.toInt) = .ok (Host.Math.signedRange (lhs.toInt * rhs.toInt)) :=
  congrArg Except.ok (Host.Math.i256_checked_mul_spec lhs rhs)
theorem checked_pow_spec (lhs : Word) (rhs : U32) :
    (checked_pow lhs rhs).map (Option.map BitVec.toInt) = .ok (Host.Math.signedRange (lhs.toInt ^ rhs.toNat)) :=
  congrArg Except.ok (Host.Math.i256_checked_pow_spec lhs rhs)
theorem checked_div_spec (lhs rhs : Word) :
    (checked_div lhs rhs).map (Option.map BitVec.toInt) =
      if Host.Math.invalidSignedDivision lhs rhs then .ok none else .ok (some (lhs.toInt.tdiv rhs.toInt)) :=
  checked_after_guard_ite_neg_spec BitVec.toInt (Host.Math.invalidSignedDivision lhs rhs = true) _
    Iff.rfl _ _ (Host.Math.i256_div_spec lhs rhs)
theorem checked_rem_euclid_spec (lhs rhs : Word) :
    (checked_rem_euclid lhs rhs).map (Option.map BitVec.toInt) =
      if Host.Math.invalidSignedDivision lhs rhs then .ok none else .ok (some (lhs.toInt % rhs.toInt)) :=
  checked_after_guard_ite_neg_spec BitVec.toInt (Host.Math.invalidSignedDivision lhs rhs = true) _
    Iff.rfl _ _ (Host.Math.i256_rem_euclid_spec lhs rhs)
theorem checked_shl_spec (lhs : Word) (rhs : U32) :
    (checked_shl lhs rhs).map (Option.map BitVec.toInt) =
      if rhs.toNat < 256 then .ok (some ((lhs.toInt <<< rhs.toNat).bmod (2^256))) else .ok none :=
  checked_after_guard_ite_spec BitVec.toInt (rhs.toNat < 256) _ (by simp) _ _ (Host.Math.i256_shl_spec lhs rhs)
theorem checked_shr_spec (lhs : Word) (rhs : U32) :
    (checked_shr lhs rhs).map (Option.map BitVec.toInt) =
      if rhs.toNat < 256 then .ok (some (lhs.toInt >>> rhs.toNat)) else .ok none :=
  checked_after_guard_ite_spec BitVec.toInt (rhs.toNat < 256) _ (by simp) _ _ (Host.Math.i256_shr_spec lhs rhs)

abbrev add_spec := @Host.Math.i256_add_spec
abbrev sub_spec := @Host.Math.i256_sub_spec
abbrev mul_spec := @Host.Math.i256_mul_spec
abbrev div_spec := @Host.Math.i256_div_spec
abbrev rem_euclid_spec := @Host.Math.i256_rem_euclid_spec
abbrev pow_spec := @Host.Math.i256_pow_spec
abbrev shl_spec := @Host.Math.i256_shl_spec
abbrev shr_spec := @Host.Math.i256_shr_spec

def from_i32 (value : U32) : Word := value.signExtend 256
def from_i128 (value : Narrow) : Word := value.signExtend 256

def to_i128 (word : Word) : Option Narrow :=
  let low := word.setWidth 128
  if from_i128 low = word then some low else none

theorem from_i32_spec (value : U32) : (from_i32 value).toInt = value.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

theorem from_i128_spec (value : Narrow) : (from_i128 value).toInt = value.toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

theorem from_i128_halves (value : Narrow) :
    from_i128 value = (if value.msb then BitVec.allOnes 128 else 0#128) ++ value :=
  BitVec.signExtend_eq_append_of_le (by decide)

theorem to_i128_halves (high low : Narrow) :
    to_i128 (high ++ low) =
      if high = (if low.msb then BitVec.allOnes 128 else 0#128) then some low else none := by
  let fill : Narrow := if low.msb then BitVec.allOnes 128 else 0#128
  have equal : fill ++ low = high ++ low ↔ high = fill := (BitVec.append_left_inj low).trans eq_comm
  rw [to_i128, BitVec.setWidth_append_eq_right, from_i128_halves]
  change (if fill ++ low = high ++ low then some low else none) = if high = fill then some low else none
  simp only [equal]

private theorem truncated_toInt_of_fits (word : Word)
    (h : -(2^127 : Int) ≤ word.toInt ∧ word.toInt < 2^127) :
    (word.setWidth 128).toInt = word.toInt := by
  rw [← BitVec.signExtend_eq_setWidth_of_le word (by decide : 128 ≤ 256),
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le word (by decide), ← BitVec.toInt_ofInt (n := 128)]
  exact BitVec.toInt_ofInt_eq_self (w := 128) (by decide) h.1 h.2

private theorem sign_extend_truncation_iff (word : Word) :
    from_i128 (word.setWidth 128) = word ↔
      -(2^127 : Int) ≤ word.toInt ∧ word.toInt < 2^127 := by
  constructor
  · intro h; have d := congrArg BitVec.toInt h; rw [from_i128_spec] at d; rw [← d]; exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
  · intro h; apply BitVec.toInt_inj.mp; rw [from_i128_spec]; exact truncated_toInt_of_fits word h

theorem to_i128_spec (word : Word) :
    (to_i128 word).map BitVec.toInt =
      if -(2^127 : Int) ≤ word.toInt ∧ word.toInt < 2^127 then some word.toInt else none := by
  by_cases h : -(2^127 : Int) ≤ word.toInt ∧ word.toInt < 2^127
  · simp only [to_i128, ite_eq_left h, ite_eq_left ((sign_extend_truncation_iff word).mpr h),
      Option.map_some, truncated_toInt_of_fits word h]
  · simp only [to_i128, ite_eq_right h, ite_eq_right (mt (sign_extend_truncation_iff word).mp h),
      Option.map_none]

theorem to_i128_from_i128 (value : Narrow) : to_i128 (from_i128 value) = some value := by
  have wide := from_i128_spec value
  simp [to_i128, BitVec.toInt_inj.mp ((truncated_toInt_of_fits _ (wide ▸ ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩)).trans wide)]

/-! ### Direct Introduction, Elimination & Error Lemmas -/

abbrev add_eq_ok_iff := @Host.Math.i256_add_eq_ok_iff
abbrev add_eq_ok := @Host.Math.i256_add_eq_ok
abbrev add_overflow := @Host.Math.i256_add_overflow
abbrev sub_eq_ok_iff := @Host.Math.i256_sub_eq_ok_iff
abbrev sub_eq_ok := @Host.Math.i256_sub_eq_ok
abbrev sub_overflow := @Host.Math.i256_sub_overflow
abbrev mul_eq_ok_iff := @Host.Math.i256_mul_eq_ok_iff
abbrev mul_eq_ok := @Host.Math.i256_mul_eq_ok
abbrev mul_overflow := @Host.Math.i256_mul_overflow
abbrev div_eq_ok_iff := @Host.Math.i256_div_eq_ok_iff
abbrev div_eq_ok := @Host.Math.i256_div_eq_ok
abbrev div_zero := @Host.Math.i256_div_zero
abbrev div_overflow := @Host.Math.i256_div_overflow
abbrev rem_eq_ok_iff := @Host.Math.i256_rem_eq_ok_iff
abbrev rem_eq_ok := @Host.Math.i256_rem_eq_ok
abbrev rem_zero := @Host.Math.i256_rem_zero
abbrev rem_overflow := @Host.Math.i256_rem_overflow
abbrev pow_eq_ok := @Host.Math.i256_pow_eq_ok

theorem checked_add_eq_ok {lhs rhs : Word}
    (fits : Host.Math.minI256 ≤ lhs.toInt + rhs.toInt ∧ lhs.toInt + rhs.toInt < Host.Math.maxI256Exclusive) :
    checked_add lhs rhs = .ok (some (BitVec.ofInt 256 (lhs.toInt + rhs.toInt))) :=
  congrArg Except.ok (Host.Math.some_of_arithmeticResult_eq_ok (Host.Math.i256_add_eq_ok fits))
theorem checked_sub_eq_ok {lhs rhs : Word}
    (fits : Host.Math.minI256 ≤ lhs.toInt - rhs.toInt ∧ lhs.toInt - rhs.toInt < Host.Math.maxI256Exclusive) :
    checked_sub lhs rhs = .ok (some (BitVec.ofInt 256 (lhs.toInt - rhs.toInt))) :=
  congrArg Except.ok (Host.Math.some_of_arithmeticResult_eq_ok (Host.Math.i256_sub_eq_ok fits))
theorem checked_mul_eq_ok {lhs rhs : Word}
    (fits : Host.Math.minI256 ≤ lhs.toInt * rhs.toInt ∧ lhs.toInt * rhs.toInt < Host.Math.maxI256Exclusive) :
    checked_mul lhs rhs = .ok (some (BitVec.ofInt 256 (lhs.toInt * rhs.toInt))) :=
  congrArg Except.ok (Host.Math.some_of_arithmeticResult_eq_ok (Host.Math.i256_mul_eq_ok fits))

private theorem invalid_div_false {lhs rhs : Word} (nonzero : rhs.toInt ≠ 0)
    (noOverflow : lhs.toInt ≠ Host.Math.minI256 ∨ rhs.toInt ≠ -1) :
    Host.Math.invalidSignedDivision lhs rhs = false := by
  cases hb : Host.Math.invalidSignedDivision lhs rhs
  · rfl
  · rcases (Host.Math.invalidSignedDivision_toInt_iff lhs rhs).mp hb with hz | ⟨hl, hr⟩ <;> simp_all

theorem checked_div_eq_ok {lhs rhs : Word} (nonzero : rhs.toInt ≠ 0)
    (noOverflow : lhs.toInt ≠ Host.Math.minI256 ∨ rhs.toInt ≠ -1) :
    checked_div lhs rhs = .ok (some (BitVec.ofInt 256 (lhs.toInt.tdiv rhs.toInt))) := by
  simp [checked_div, checkedAfterGuard, invalid_div_false nonzero noOverflow,
    Host.Math.i256_div_eq_ok nonzero noOverflow, Except.map]

theorem checked_rem_eq_ok {lhs rhs : Word} (nonzero : rhs.toInt ≠ 0)
    (noOverflow : lhs.toInt ≠ Host.Math.minI256 ∨ rhs.toInt ≠ -1) :
    checked_rem_euclid lhs rhs = .ok (some (BitVec.ofInt 256 (lhs.toInt % rhs.toInt))) := by
  simp [checked_rem_euclid, checkedAfterGuard, invalid_div_false nonzero noOverflow,
    Host.Math.i256_rem_eq_ok nonzero noOverflow, Except.map]

end I256

end SorobanLean.SDK.Math
