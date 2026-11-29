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

def checked_add (lhs rhs : Word) : CheckedResult :=
  .ok (Host.Math.u256_checked_add lhs rhs)

def checked_sub (lhs rhs : Word) : CheckedResult :=
  .ok (Host.Math.u256_checked_sub lhs rhs)

def checked_mul (lhs rhs : Word) : CheckedResult :=
  .ok (Host.Math.u256_checked_mul lhs rhs)

def checked_pow (lhs : Word) (rhs : U32) : CheckedResult :=
  .ok (Host.Math.u256_checked_pow lhs rhs)

def checked_div (lhs rhs : Word) : CheckedResult :=
  checkedAfterGuard (decide (rhs.toNat = 0)) (fun _ => div lhs rhs)

def checked_rem_euclid (lhs rhs : Word) : CheckedResult :=
  checkedAfterGuard (decide (rhs.toNat = 0)) (fun _ => rem_euclid lhs rhs)

def checked_shl (lhs : Word) (rhs : U32) : CheckedResult :=
  checkedAfterGuard (decide (256 ≤ rhs.toNat)) (fun _ => shl lhs rhs)

def checked_shr (lhs : Word) (rhs : U32) : CheckedResult :=
  checkedAfterGuard (decide (256 ≤ rhs.toNat)) (fun _ => shr lhs rhs)

theorem checked_add_spec (lhs rhs : Word) :
    (checked_add lhs rhs).map (Option.map BitVec.toNat) =
      .ok (Host.Math.unsignedRange (lhs.toNat + rhs.toNat)) :=
  congrArg Except.ok (Host.Math.u256_checked_add_spec lhs rhs)

theorem checked_sub_spec (lhs rhs : Word) :
    (checked_sub lhs rhs).map (Option.map BitVec.toNat) =
      .ok (if rhs.toNat ≤ lhs.toNat then some (lhs.toNat - rhs.toNat) else none) :=
  congrArg Except.ok (Host.Math.u256_checked_sub_spec lhs rhs)

theorem checked_mul_spec (lhs rhs : Word) :
    (checked_mul lhs rhs).map (Option.map BitVec.toNat) =
      .ok (Host.Math.unsignedRange (lhs.toNat * rhs.toNat)) :=
  congrArg Except.ok (Host.Math.u256_checked_mul_spec lhs rhs)

theorem checked_pow_spec (lhs : Word) (rhs : U32) :
    (checked_pow lhs rhs).map (Option.map BitVec.toNat) =
      .ok (Host.Math.unsignedRange (lhs.toNat ^ rhs.toNat)) :=
  congrArg Except.ok (Host.Math.u256_checked_pow_spec lhs rhs)

theorem checked_div_spec (lhs rhs : Word) :
    (checked_div lhs rhs).map (Option.map BitVec.toNat) =
      if rhs.toNat = 0 then .ok none else .ok (some (lhs.toNat / rhs.toNat)) := by
  rw [checked_div, map_checked_after_guard]
  simp only [Host.Math.u256_div_spec]
  by_cases h : rhs.toNat = 0 <;> simp [checkedAfterGuard, h, Except.map]

theorem checked_rem_euclid_spec (lhs rhs : Word) :
    (checked_rem_euclid lhs rhs).map (Option.map BitVec.toNat) =
      if rhs.toNat = 0 then .ok none else .ok (some (lhs.toNat % rhs.toNat)) := by
  rw [checked_rem_euclid, map_checked_after_guard]
  simp only [Host.Math.u256_rem_euclid_spec]
  by_cases h : rhs.toNat = 0 <;> simp [checkedAfterGuard, h, Except.map]

theorem checked_shl_spec (lhs : Word) (rhs : U32) :
    (checked_shl lhs rhs).map (Option.map BitVec.toNat) =
      if rhs.toNat < 256 then .ok (some ((lhs.toNat * 2^rhs.toNat) % 2^256)) else .ok none := by
  rw [checked_shl, map_checked_after_guard]
  simp only [Host.Math.u256_shl_spec]
  by_cases h : rhs.toNat < 256 <;> simp [checkedAfterGuard, h, Except.map, Nat.not_le, Nat.le_of_not_gt]

theorem checked_shr_spec (lhs : Word) (rhs : U32) :
    (checked_shr lhs rhs).map (Option.map BitVec.toNat) =
      if rhs.toNat < 256 then .ok (some (lhs.toNat / 2^rhs.toNat)) else .ok none := by
  rw [checked_shr, map_checked_after_guard]
  simp only [Host.Math.u256_shr_spec]
  by_cases h : rhs.toNat < 256 <;> simp [checkedAfterGuard, h, Except.map, Nat.not_le, Nat.le_of_not_gt]

theorem add_spec (lhs rhs : Word) :
    (add lhs rhs).map BitVec.toNat =
      Host.Math.arithmeticResult (Host.Math.unsignedRange (lhs.toNat + rhs.toNat)) :=
  Host.Math.u256_add_spec lhs rhs

theorem sub_spec (lhs rhs : Word) :
    (sub lhs rhs).map BitVec.toNat =
      Host.Math.arithmeticResult (if rhs.toNat ≤ lhs.toNat then some (lhs.toNat - rhs.toNat) else none) :=
  Host.Math.u256_sub_spec lhs rhs

theorem mul_spec (lhs rhs : Word) :
    (mul lhs rhs).map BitVec.toNat =
      Host.Math.arithmeticResult (Host.Math.unsignedRange (lhs.toNat * rhs.toNat)) :=
  Host.Math.u256_mul_spec lhs rhs

theorem div_spec (lhs rhs : Word) :
    (div lhs rhs).map BitVec.toNat =
      if rhs.toNat = 0 then .error ArithmeticError.arithDomain else .ok (lhs.toNat / rhs.toNat) :=
  Host.Math.u256_div_spec lhs rhs

theorem rem_euclid_spec (lhs rhs : Word) :
    (rem_euclid lhs rhs).map BitVec.toNat =
      if rhs.toNat = 0 then .error ArithmeticError.arithDomain else .ok (lhs.toNat % rhs.toNat) :=
  Host.Math.u256_rem_euclid_spec lhs rhs

theorem pow_spec (lhs : Word) (rhs : U32) :
    (pow lhs rhs).map BitVec.toNat =
      Host.Math.arithmeticResult (Host.Math.unsignedRange (lhs.toNat ^ rhs.toNat)) :=
  Host.Math.u256_pow_spec lhs rhs

theorem shl_spec (lhs : Word) (rhs : U32) :
    (shl lhs rhs).map BitVec.toNat =
      if rhs.toNat < 256 then .ok ((lhs.toNat * 2 ^ rhs.toNat) % 2 ^ 256) else .error ArithmeticError.arithDomain :=
  Host.Math.u256_shl_spec lhs rhs

theorem shr_spec (lhs : Word) (rhs : U32) :
    (shr lhs rhs).map BitVec.toNat =
      if rhs.toNat < 256 then .ok (lhs.toNat / 2 ^ rhs.toNat) else .error ArithmeticError.arithDomain :=
  Host.Math.u256_shr_spec lhs rhs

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
  have equal : 0#128 ++ low = high ++ low ↔ high = 0#128 :=
    (BitVec.append_left_inj low).trans eq_comm
  simp only [to_u128, BitVec.setWidth_append_eq_right, from_u128_halves, equal]

private theorem zero_extend_truncation_iff (word : Word) :
    from_u128 (word.setWidth 128) = word ↔ word.toNat < 2^128 := by
  constructor
  · intro h
    have decoded := congrArg BitVec.toNat h
    rw [from_u128_spec] at decoded
    rw [← decoded]
    exact (word.setWidth 128).isLt
  · intro h
    apply BitVec.toNat_inj.mp
    rw [from_u128_spec, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem to_u128_spec (word : Word) :
    (to_u128 word).map BitVec.toNat = if word.toNat < 2^128 then some word.toNat else none := by
  by_cases h : word.toNat < 2^128
  · have recover := (zero_extend_truncation_iff word).mpr h
    have decoded := congrArg BitVec.toNat recover
    rw [from_u128_spec] at decoded
    simp only [to_u128, ite_eq_left h, ite_eq_left recover, Option.map_some, decoded]
  · have different := fun recover => h ((zero_extend_truncation_iff word).mp recover)
    simp only [to_u128, ite_eq_right h, ite_eq_right different, Option.map_none]

theorem to_u128_from_u128 (value : Narrow) : to_u128 (from_u128 value) = some value := by
  have low : (from_u128 value).setWidth 128 = value := by
    simp [from_u128, BitVec.setWidth_setWidth_of_le]
  simp [to_u128, low]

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

def checked_add (lhs rhs : Word) : CheckedResult :=
  .ok (Host.Math.i256_checked_add lhs rhs)

def checked_sub (lhs rhs : Word) : CheckedResult :=
  .ok (Host.Math.i256_checked_sub lhs rhs)

def checked_mul (lhs rhs : Word) : CheckedResult :=
  .ok (Host.Math.i256_checked_mul lhs rhs)

def checked_pow (lhs : Word) (rhs : U32) : CheckedResult :=
  .ok (Host.Math.i256_checked_pow lhs rhs)

def checked_div (lhs rhs : Word) : CheckedResult :=
  checkedAfterGuard (Host.Math.invalidSignedDivision lhs rhs) (fun _ => div lhs rhs)

def checked_rem_euclid (lhs rhs : Word) : CheckedResult :=
  checkedAfterGuard (Host.Math.invalidSignedDivision lhs rhs) (fun _ => rem_euclid lhs rhs)

def checked_shl (lhs : Word) (rhs : U32) : CheckedResult :=
  checkedAfterGuard (decide (256 ≤ rhs.toNat)) (fun _ => shl lhs rhs)

def checked_shr (lhs : Word) (rhs : U32) : CheckedResult :=
  checkedAfterGuard (decide (256 ≤ rhs.toNat)) (fun _ => shr lhs rhs)

theorem checked_add_spec (lhs rhs : Word) :
    (checked_add lhs rhs).map (Option.map BitVec.toInt) =
      .ok (Host.Math.signedRange (lhs.toInt + rhs.toInt)) :=
  congrArg Except.ok (Host.Math.i256_checked_add_spec lhs rhs)

theorem checked_sub_spec (lhs rhs : Word) :
    (checked_sub lhs rhs).map (Option.map BitVec.toInt) =
      .ok (Host.Math.signedRange (lhs.toInt - rhs.toInt)) :=
  congrArg Except.ok (Host.Math.i256_checked_sub_spec lhs rhs)

theorem checked_mul_spec (lhs rhs : Word) :
    (checked_mul lhs rhs).map (Option.map BitVec.toInt) =
      .ok (Host.Math.signedRange (lhs.toInt * rhs.toInt)) :=
  congrArg Except.ok (Host.Math.i256_checked_mul_spec lhs rhs)

theorem checked_pow_spec (lhs : Word) (rhs : U32) :
    (checked_pow lhs rhs).map (Option.map BitVec.toInt) =
      .ok (Host.Math.signedRange (lhs.toInt ^ rhs.toNat)) :=
  congrArg Except.ok (Host.Math.i256_checked_pow_spec lhs rhs)

theorem checked_div_spec (lhs rhs : Word) :
    (checked_div lhs rhs).map (Option.map BitVec.toInt) =
      if Host.Math.invalidSignedDivision lhs rhs then .ok none else .ok (some (lhs.toInt.tdiv rhs.toInt)) := by
  rw [checked_div, map_checked_after_guard]
  simp only [Host.Math.i256_div_spec]
  by_cases h : Host.Math.invalidSignedDivision lhs rhs <;> simp [checkedAfterGuard, h, Except.map]

theorem checked_rem_euclid_spec (lhs rhs : Word) :
    (checked_rem_euclid lhs rhs).map (Option.map BitVec.toInt) =
      if Host.Math.invalidSignedDivision lhs rhs then .ok none else .ok (some (lhs.toInt % rhs.toInt)) := by
  rw [checked_rem_euclid, map_checked_after_guard]
  simp only [Host.Math.i256_rem_euclid_spec]
  by_cases h : Host.Math.invalidSignedDivision lhs rhs <;> simp [checkedAfterGuard, h, Except.map]

theorem checked_shl_spec (lhs : Word) (rhs : U32) :
    (checked_shl lhs rhs).map (Option.map BitVec.toInt) =
      if rhs.toNat < 256 then .ok (some ((lhs.toInt <<< rhs.toNat).bmod (2^256))) else .ok none := by
  rw [checked_shl, map_checked_after_guard]
  simp only [Host.Math.i256_shl_spec]
  by_cases h : rhs.toNat < 256 <;> simp [checkedAfterGuard, h, Except.map, Nat.not_le, Nat.le_of_not_gt]

theorem checked_shr_spec (lhs : Word) (rhs : U32) :
    (checked_shr lhs rhs).map (Option.map BitVec.toInt) =
      if rhs.toNat < 256 then .ok (some (lhs.toInt >>> rhs.toNat)) else .ok none := by
  rw [checked_shr, map_checked_after_guard]
  simp only [Host.Math.i256_shr_spec]
  by_cases h : rhs.toNat < 256 <;> simp [checkedAfterGuard, h, Except.map, Nat.not_le, Nat.le_of_not_gt]

theorem add_spec (lhs rhs : Word) :
    (add lhs rhs).map BitVec.toInt =
      Host.Math.arithmeticResult (Host.Math.signedRange (lhs.toInt + rhs.toInt)) :=
  Host.Math.i256_add_spec lhs rhs

theorem sub_spec (lhs rhs : Word) :
    (sub lhs rhs).map BitVec.toInt =
      Host.Math.arithmeticResult (Host.Math.signedRange (lhs.toInt - rhs.toInt)) :=
  Host.Math.i256_sub_spec lhs rhs

theorem mul_spec (lhs rhs : Word) :
    (mul lhs rhs).map BitVec.toInt =
      Host.Math.arithmeticResult (Host.Math.signedRange (lhs.toInt * rhs.toInt)) :=
  Host.Math.i256_mul_spec lhs rhs

theorem div_spec (lhs rhs : Word) :
    (div lhs rhs).map BitVec.toInt =
      if Host.Math.invalidSignedDivision lhs rhs then .error ArithmeticError.arithDomain
      else .ok (lhs.toInt.tdiv rhs.toInt) :=
  Host.Math.i256_div_spec lhs rhs

theorem rem_euclid_spec (lhs rhs : Word) :
    (rem_euclid lhs rhs).map BitVec.toInt =
      if Host.Math.invalidSignedDivision lhs rhs then .error ArithmeticError.arithDomain
      else .ok (lhs.toInt % rhs.toInt) :=
  Host.Math.i256_rem_euclid_spec lhs rhs

theorem pow_spec (lhs : Word) (rhs : U32) :
    (pow lhs rhs).map BitVec.toInt =
      Host.Math.arithmeticResult (Host.Math.signedRange (lhs.toInt ^ rhs.toNat)) :=
  Host.Math.i256_pow_spec lhs rhs

theorem shl_spec (lhs : Word) (rhs : U32) :
    (shl lhs rhs).map BitVec.toInt =
      if rhs.toNat < 256 then .ok ((lhs.toInt <<< rhs.toNat).bmod (2 ^ 256))
      else .error ArithmeticError.arithDomain :=
  Host.Math.i256_shl_spec lhs rhs

theorem shr_spec (lhs : Word) (rhs : U32) :
    (shr lhs rhs).map BitVec.toInt =
      if rhs.toNat < 256 then .ok (lhs.toInt >>> rhs.toNat) else .error ArithmeticError.arithDomain :=
  Host.Math.i256_shr_spec lhs rhs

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
  have equal : fill ++ low = high ++ low ↔ high = fill :=
    (BitVec.append_left_inj low).trans eq_comm
  rw [to_i128, BitVec.setWidth_append_eq_right, from_i128_halves]
  change (if fill ++ low = high ++ low then some low else none) =
    if high = fill then some low else none
  simp only [equal]

private theorem truncated_toInt_of_fits (word : Word)
    (h : -(2^127 : Int) ≤ word.toInt ∧ word.toInt < 2^127) :
    (word.setWidth 128).toInt = word.toInt := by
  calc
    (word.setWidth 128).toInt = word.toInt.bmod (2^128) := by
      rw [← BitVec.signExtend_eq_setWidth_of_le word (by decide : 128 ≤ 256),
        BitVec.toInt_signExtend_eq_toInt_bmod_of_le word (by decide)]
    _ = word.toInt := by
      rw [← BitVec.toInt_ofInt (n := 128)]
      exact BitVec.toInt_ofInt_eq_self (w := 128) (by decide) h.1 h.2

private theorem sign_extend_truncation_iff (word : Word) :
    from_i128 (word.setWidth 128) = word ↔
      -(2^127 : Int) ≤ word.toInt ∧ word.toInt < 2^127 := by
  constructor
  · intro h
    have decoded := congrArg BitVec.toInt h
    rw [from_i128_spec] at decoded
    rw [← decoded]
    exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
  · intro h
    apply BitVec.toInt_inj.mp
    rw [from_i128_spec]
    exact truncated_toInt_of_fits word h

theorem to_i128_spec (word : Word) :
    (to_i128 word).map BitVec.toInt =
      if -(2^127 : Int) ≤ word.toInt ∧ word.toInt < 2^127 then some word.toInt else none := by
  by_cases h : -(2^127 : Int) ≤ word.toInt ∧ word.toInt < 2^127
  · have recover := (sign_extend_truncation_iff word).mpr h
    simp only [to_i128, ite_eq_left h, ite_eq_left recover, Option.map_some,
      truncated_toInt_of_fits word h]
  · have different := fun recover => h ((sign_extend_truncation_iff word).mp recover)
    simp only [to_i128, ite_eq_right h, ite_eq_right different, Option.map_none]

theorem to_i128_from_i128 (value : Narrow) : to_i128 (from_i128 value) = some value := by
  have wide : (from_i128 value).toInt = value.toInt := from_i128_spec value
  have fits : -(2^127 : Int) ≤ (from_i128 value).toInt ∧ (from_i128 value).toInt < 2^127 := by
    rw [wide]
    exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
  have low : (from_i128 value).setWidth 128 = value :=
    BitVec.toInt_inj.mp ((truncated_toInt_of_fits _ fits).trans wide)
  simp [to_i128, low]

end I256

end SorobanLean.SDK.Math
