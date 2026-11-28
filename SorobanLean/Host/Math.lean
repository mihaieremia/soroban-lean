import Std

namespace SorobanLean.Host.Math

abbrev Word := BitVec 256
abbrev U32 := BitVec 32

/-- The arithmetic-domain branch of the host's Object error class. -/
inductive ArithmeticError where
  | arithDomain
  deriving DecidableEq, Repr

/-- Trapping imports expose arithmetic failure as Object/ArithDomain.
    The nullable imports use Option directly, where none models guest Void.
    Both projections assume successful metering, argument decoding and result encoding. -/
def arithmeticResult {α : Type} : Option α → Except ArithmeticError α
  | some x => .ok x
  | none => .error .arithDomain

private theorem map_arithmeticResult {α β : Type} (f : α → β) (result : Option α) :
    (arithmeticResult result).map f = arithmeticResult (result.map f) := by
  cases result <;> rfl

def minI256 : Int := -(2^255 : Int)
def maxI256Exclusive : Int := 2^255

def unsignedRange (value : Nat) : Option Nat :=
  if value < 2^256 then some value else none

def signedRange (value : Int) : Option Int :=
  if minI256 ≤ value ∧ value < maxI256Exclusive then some value else none

private def checkedUnsigned (value : Nat) : Option Word :=
  (unsignedRange value).map (BitVec.ofNat 256)

private def checkedSigned (value : Int) : Option Word :=
  (signedRange value).map (BitVec.ofInt 256)

private theorem checkedUnsigned_decode (value : Nat) :
    (checkedUnsigned value).map BitVec.toNat = unsignedRange value := by
  by_cases h : value < 2^256
  · simp [checkedUnsigned, unsignedRange, h, Nat.mod_eq_of_lt h]
  · simp [checkedUnsigned, unsignedRange, h]

private theorem checkedSigned_decode (value : Int) :
    (checkedSigned value).map BitVec.toInt = signedRange value := by
  by_cases h : minI256 ≤ value ∧ value < maxI256Exclusive
  · have decoded := BitVec.toInt_ofInt_eq_self (w := 256) (by decide) h.1 h.2
    simp only [checkedSigned, signedRange, ite_eq_left h, Option.map_some, decoded]
  · simp only [checkedSigned, signedRange, ite_eq_right h, Option.map_none]

private def unsignedDifference (lhs rhs : Nat) : Option Nat :=
  if rhs ≤ lhs then some (lhs - rhs) else none

def u256_checked_add (lhs rhs : Word) : Option Word :=
  checkedUnsigned (lhs.toNat + rhs.toNat)

def u256_checked_sub (lhs rhs : Word) : Option Word :=
  (unsignedDifference lhs.toNat rhs.toNat).map (BitVec.ofNat 256)

def u256_checked_mul (lhs rhs : Word) : Option Word :=
  checkedUnsigned (lhs.toNat * rhs.toNat)

def i256_checked_add (lhs rhs : Word) : Option Word :=
  checkedSigned (lhs.toInt + rhs.toInt)

def i256_checked_sub (lhs rhs : Word) : Option Word :=
  checkedSigned (lhs.toInt - rhs.toInt)

def i256_checked_mul (lhs rhs : Word) : Option Word :=
  checkedSigned (lhs.toInt * rhs.toInt)

theorem u256_checked_add_spec (lhs rhs : Word) :
    (u256_checked_add lhs rhs).map BitVec.toNat = unsignedRange (lhs.toNat + rhs.toNat) :=
  checkedUnsigned_decode _

theorem u256_checked_sub_spec (lhs rhs : Word) :
    (u256_checked_sub lhs rhs).map BitVec.toNat =
      if rhs.toNat ≤ lhs.toNat then some (lhs.toNat - rhs.toNat) else none := by
  by_cases h : rhs.toNat ≤ lhs.toNat
  · have fits : lhs.toNat - rhs.toNat < 2^256 :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) lhs.isLt
    simp [u256_checked_sub, unsignedDifference, h, Nat.mod_eq_of_lt fits]
  · simp [u256_checked_sub, unsignedDifference, h]

theorem u256_checked_mul_spec (lhs rhs : Word) :
    (u256_checked_mul lhs rhs).map BitVec.toNat = unsignedRange (lhs.toNat * rhs.toNat) :=
  checkedUnsigned_decode _

theorem i256_checked_add_spec (lhs rhs : Word) :
    (i256_checked_add lhs rhs).map BitVec.toInt = signedRange (lhs.toInt + rhs.toInt) :=
  checkedSigned_decode _

theorem i256_checked_sub_spec (lhs rhs : Word) :
    (i256_checked_sub lhs rhs).map BitVec.toInt = signedRange (lhs.toInt - rhs.toInt) :=
  checkedSigned_decode _

theorem i256_checked_mul_spec (lhs rhs : Word) :
    (i256_checked_mul lhs rhs).map BitVec.toInt = signedRange (lhs.toInt * rhs.toInt) :=
  checkedSigned_decode _

def u256_add (lhs rhs : Word) : Except ArithmeticError Word :=
  arithmeticResult (u256_checked_add lhs rhs)

def u256_sub (lhs rhs : Word) : Except ArithmeticError Word :=
  arithmeticResult (u256_checked_sub lhs rhs)

def u256_mul (lhs rhs : Word) : Except ArithmeticError Word :=
  arithmeticResult (u256_checked_mul lhs rhs)

def i256_add (lhs rhs : Word) : Except ArithmeticError Word :=
  arithmeticResult (i256_checked_add lhs rhs)

def i256_sub (lhs rhs : Word) : Except ArithmeticError Word :=
  arithmeticResult (i256_checked_sub lhs rhs)

def i256_mul (lhs rhs : Word) : Except ArithmeticError Word :=
  arithmeticResult (i256_checked_mul lhs rhs)

theorem u256_add_spec (lhs rhs : Word) :
    (u256_add lhs rhs).map BitVec.toNat = arithmeticResult (unsignedRange (lhs.toNat + rhs.toNat)) := by
  rw [u256_add, map_arithmeticResult, u256_checked_add_spec]

theorem u256_sub_spec (lhs rhs : Word) :
    (u256_sub lhs rhs).map BitVec.toNat =
      arithmeticResult (if rhs.toNat ≤ lhs.toNat then some (lhs.toNat - rhs.toNat) else none) := by
  rw [u256_sub, map_arithmeticResult, u256_checked_sub_spec]

theorem u256_mul_spec (lhs rhs : Word) :
    (u256_mul lhs rhs).map BitVec.toNat = arithmeticResult (unsignedRange (lhs.toNat * rhs.toNat)) := by
  rw [u256_mul, map_arithmeticResult, u256_checked_mul_spec]

theorem i256_add_spec (lhs rhs : Word) :
    (i256_add lhs rhs).map BitVec.toInt = arithmeticResult (signedRange (lhs.toInt + rhs.toInt)) := by
  rw [i256_add, map_arithmeticResult, i256_checked_add_spec]

theorem i256_sub_spec (lhs rhs : Word) :
    (i256_sub lhs rhs).map BitVec.toInt = arithmeticResult (signedRange (lhs.toInt - rhs.toInt)) := by
  rw [i256_sub, map_arithmeticResult, i256_checked_sub_spec]

theorem i256_mul_spec (lhs rhs : Word) :
    (i256_mul lhs rhs).map BitVec.toInt = arithmeticResult (signedRange (lhs.toInt * rhs.toInt)) := by
  rw [i256_mul, map_arithmeticResult, i256_checked_mul_spec]

def u256_div (lhs rhs : Word) : Except ArithmeticError Word :=
  if rhs.toNat = 0 then .error .arithDomain else .ok (lhs / rhs)

def u256_rem_euclid (lhs rhs : Word) : Except ArithmeticError Word :=
  if rhs.toNat = 0 then .error .arithDomain else .ok (lhs % rhs)

def invalidSignedDivision (lhs rhs : Word) : Bool :=
  rhs == 0#256 || (lhs == BitVec.intMin 256 && rhs == -1#256)

def i256_div (lhs rhs : Word) : Except ArithmeticError Word :=
  if invalidSignedDivision lhs rhs then .error .arithDomain else .ok (lhs.sdiv rhs)

def i256_rem_euclid (lhs rhs : Word) : Except ArithmeticError Word :=
  if invalidSignedDivision lhs rhs then .error .arithDomain
  else .ok (BitVec.ofInt 256 (lhs.toInt % rhs.toInt))

theorem u256_div_spec (lhs rhs : Word) :
    (u256_div lhs rhs).map BitVec.toNat =
      if rhs.toNat = 0 then .error .arithDomain else .ok (lhs.toNat / rhs.toNat) := by
  by_cases h : rhs.toNat = 0 <;> simp [u256_div, Except.map, h, BitVec.toNat_udiv]

theorem u256_rem_euclid_spec (lhs rhs : Word) :
    (u256_rem_euclid lhs rhs).map BitVec.toNat =
      if rhs.toNat = 0 then .error .arithDomain else .ok (lhs.toNat % rhs.toNat) := by
  by_cases h : rhs.toNat = 0 <;> simp [u256_rem_euclid, Except.map, h, BitVec.toNat_umod]

theorem invalidSignedDivision_spec (lhs rhs : Word) :
    invalidSignedDivision lhs rhs = true ↔
      rhs = 0#256 ∨ (lhs = BitVec.intMin 256 ∧ rhs = -1#256) := by
  simp [invalidSignedDivision]

private theorem validSignedDivision_noOverflow {lhs rhs : Word}
    (h : ¬ invalidSignedDivision lhs rhs = true) :
    lhs ≠ BitVec.intMin 256 ∨ rhs ≠ -1#256 := by
  by_cases hL : lhs = BitVec.intMin 256
  · exact .inr fun hR => h ((invalidSignedDivision_spec lhs rhs).mpr (.inr ⟨hL, hR⟩))
  · exact .inl hL

private theorem validSignedDivision_nonzero {lhs rhs : Word}
    (h : ¬ invalidSignedDivision lhs rhs = true) : rhs.toInt ≠ 0 := by
  intro hz
  have rhsZero : rhs = 0#256 := BitVec.eq_of_toInt_eq (by simpa using hz)
  exact h ((invalidSignedDivision_spec lhs rhs).mpr (.inl rhsZero))

theorem i256_div_spec (lhs rhs : Word) :
    (i256_div lhs rhs).map BitVec.toInt =
      if invalidSignedDivision lhs rhs then .error .arithDomain
      else .ok (lhs.toInt.tdiv rhs.toInt) := by
  by_cases h : invalidSignedDivision lhs rhs
  · simp [i256_div, h, Except.map]
  · simp only [i256_div, ite_eq_right h, Except.map,
      BitVec.toInt_sdiv_of_ne_or_ne lhs rhs (validSignedDivision_noOverflow h)]

private theorem signedRemainder_fits {lhs rhs : Word} (h : rhs.toInt ≠ 0) :
    minI256 ≤ lhs.toInt % rhs.toInt ∧ lhs.toInt % rhs.toInt < maxI256Exclusive := by
  have nonnegative := Int.emod_nonneg lhs.toInt h
  have lessThanAbs := Int.emod_lt lhs.toInt h
  have rhsLower : minI256 ≤ rhs.toInt := BitVec.le_toInt rhs
  have rhsUpper : rhs.toInt < maxI256Exclusive := BitVec.toInt_lt
  have absBound : (rhs.toInt.natAbs : Int) ≤ maxI256Exclusive := by
    by_cases hs : 0 ≤ rhs.toInt
    · rw [Int.ofNat_natAbs_of_nonneg hs]
      exact Int.le_of_lt rhsUpper
    · rw [Int.ofNat_natAbs_of_nonpos (by omega)]
      unfold minI256 maxI256Exclusive at *
      omega
  exact ⟨Int.le_trans (by decide) nonnegative, Int.lt_of_lt_of_le lessThanAbs absBound⟩

theorem i256_rem_euclid_spec (lhs rhs : Word) :
    (i256_rem_euclid lhs rhs).map BitVec.toInt =
      if invalidSignedDivision lhs rhs then .error .arithDomain
      else .ok (lhs.toInt % rhs.toInt) := by
  by_cases h : invalidSignedDivision lhs rhs
  · simp [i256_rem_euclid, h, Except.map]
  · have fits := signedRemainder_fits (lhs := lhs) (validSignedDivision_nonzero h)
    have decode := BitVec.toInt_ofInt_eq_self (w := 256) (by decide) fits.1 fits.2
    simp only [i256_rem_euclid, ite_eq_right h, Except.map, decode]

/-- These imports check the count. Left shifts retain the low 256 bits. -/
def u256_shl (lhs : Word) (rhs : U32) : Except ArithmeticError Word :=
  if rhs.toNat < 256 then .ok (lhs <<< rhs.toNat) else .error .arithDomain

def u256_shr (lhs : Word) (rhs : U32) : Except ArithmeticError Word :=
  if rhs.toNat < 256 then .ok (lhs >>> rhs.toNat) else .error .arithDomain

def i256_shl (lhs : Word) (rhs : U32) : Except ArithmeticError Word :=
  u256_shl lhs rhs

def i256_shr (lhs : Word) (rhs : U32) : Except ArithmeticError Word :=
  if rhs.toNat < 256 then .ok (lhs.sshiftRight rhs.toNat) else .error .arithDomain

theorem u256_shl_spec (lhs : Word) (rhs : U32) :
    (u256_shl lhs rhs).map BitVec.toNat =
      if rhs.toNat < 256 then .ok ((lhs.toNat * 2^rhs.toNat) % 2^256)
      else .error .arithDomain := by
  by_cases h : rhs.toNat < 256 <;> simp [u256_shl, Except.map, h, Nat.shiftLeft_eq]

theorem u256_shr_spec (lhs : Word) (rhs : U32) :
    (u256_shr lhs rhs).map BitVec.toNat =
      if rhs.toNat < 256 then .ok (lhs.toNat / 2^rhs.toNat) else .error .arithDomain := by
  by_cases h : rhs.toNat < 256 <;> simp [u256_shr, Except.map, h, Nat.shiftRight_eq_div_pow]

theorem i256_shl_spec (lhs : Word) (rhs : U32) :
    (i256_shl lhs rhs).map BitVec.toInt =
      if rhs.toNat < 256 then .ok ((lhs.toInt <<< rhs.toNat).bmod (2^256))
      else .error .arithDomain := by
  by_cases h : rhs.toNat < 256
  · simp only [i256_shl, u256_shl, Except.map, ite_eq_left h,
      BitVec.toInt_shiftLeft_eq_toInt_shiftLeft_bmod]
  · simp [i256_shl, u256_shl, Except.map, h]

theorem i256_shr_spec (lhs : Word) (rhs : U32) :
    (i256_shr lhs rhs).map BitVec.toInt =
      if rhs.toNat < 256 then .ok (lhs.toInt >>> rhs.toNat) else .error .arithDomain := by
  by_cases h : rhs.toNat < 256
  · simp only [i256_shr, Except.map, ite_eq_left h, BitVec.toInt_sshiftRight]
  · simp only [i256_shr, Except.map, ite_eq_right h]

private theorem cap_mul_left (cap a b : Nat) :
    min cap (min cap a * b) = min cap (a * b) := by
  by_cases ha : a ≤ cap
  · rw [Nat.min_eq_right ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hc : cap ≤ cap * b := Nat.le_mul_of_pos_right cap (Nat.pos_of_ne_zero hb)
      have hab : cap ≤ a * b :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb))
      rw [Nat.min_eq_left (by omega : cap ≤ a), Nat.min_eq_left hc, Nat.min_eq_left hab]

private theorem cap_mul (cap a b : Nat) :
    min cap (min cap a * min cap b) = min cap (a * b) := by
  rw [cap_mul_left, Nat.mul_comm a (min cap b), cap_mul_left, Nat.mul_comm b a]

/-- Repeated squaring with a magnitude cap keeps intermediates small for any guest U32 exponent. -/
def cappedPow (cap base exponent : Nat) : Nat :=
  if _h : exponent = 0 then min cap 1
  else
    let half := cappedPow cap base (exponent / 2)
    let square := min cap (half * half)
    if exponent % 2 = 0 then square else min cap (square * base)
termination_by exponent
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

theorem cappedPow_spec (cap base exponent : Nat) :
    cappedPow cap base exponent = min cap (base^exponent) := by
  by_cases h : exponent = 0
  · subst exponent
    rw [cappedPow]
    simp
  · rw [cappedPow, dite_eq_right h]
    dsimp only
    rw [cappedPow_spec cap base (exponent / 2), cap_mul]
    have exponentSplit : exponent = exponent / 2 + exponent / 2 + exponent % 2 := by omega
    have powSplit :
        base^exponent = (base^(exponent / 2) * base^(exponent / 2)) * base^(exponent % 2) :=
      calc
        _ = base^(exponent / 2 + exponent / 2 + exponent % 2) :=
          congrArg (base^·) exponentSplit
        _ = _ := by simp only [Nat.pow_add]
    rw [powSplit]
    by_cases parity : exponent % 2 = 0
    · simp [parity]
    · have odd : exponent % 2 = 1 := by omega
      simp [odd, cap_mul_left]
termination_by exponent
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def u256_checked_pow (lhs : Word) (rhs : U32) : Option Word :=
  checkedUnsigned (cappedPow (2^256) lhs.toNat rhs.toNat)

theorem u256_checked_pow_spec (lhs : Word) (rhs : U32) :
    (u256_checked_pow lhs rhs).map BitVec.toNat = unsignedRange (lhs.toNat^rhs.toNat) := by
  rw [u256_checked_pow, checkedUnsigned_decode, cappedPow_spec]
  by_cases h : lhs.toNat^rhs.toNat < 2^256
  · rw [Nat.min_eq_right (Nat.le_of_lt h)]
  · rw [Nat.min_eq_left (Nat.le_of_not_gt h)]
    simp [unsignedRange, h]

def u256_pow (lhs : Word) (rhs : U32) : Except ArithmeticError Word :=
  arithmeticResult (u256_checked_pow lhs rhs)

theorem u256_pow_spec (lhs : Word) (rhs : U32) :
    (u256_pow lhs rhs).map BitVec.toNat = arithmeticResult (unsignedRange (lhs.toNat^rhs.toNat)) := by
  rw [u256_pow, map_arithmeticResult, u256_checked_pow_spec]

private def negativePower (base : Int) (exponent : Nat) : Bool :=
  decide (base < 0 ∧ exponent % 2 = 1)

private def signedMagnitude (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else magnitude

private theorem signedMagnitude_pow (base : Int) (exponent : Nat) :
    signedMagnitude (negativePower base exponent) (base.natAbs^exponent) = base^exponent := by
  simp only [signedMagnitude, Int.natCast_pow]
  by_cases negative : base < 0
  · have opposite := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt negative)
    have flip : base = -(base.natAbs : Int) := by omega
    conv => rhs; rw [flip, Int.neg_pow]
    by_cases odd : exponent % 2 = 1
    · simp [negativePower, negative, odd]
    · have even : exponent % 2 = 0 := by omega
      simp [negativePower, even]
  · have nonnegative : 0 ≤ base := by omega
    simp [negativePower, negative, Int.ofNat_natAbs_of_nonneg nonnegative]

private theorem signedRange_largeMagnitude (negative : Bool) {magnitude : Nat}
    (h : 2^255 + 1 ≤ magnitude) :
    signedRange (signedMagnitude negative magnitude) = none := by
  cases negative
  · have outside : ¬ (magnitude : Int) < maxI256Exclusive := by
      unfold maxI256Exclusive
      omega
    simp [signedRange, signedMagnitude, outside]
  · have outside : ¬ minI256 ≤ -(magnitude : Int) := by
      unfold minI256
      omega
    simp [signedRange, signedMagnitude, outside]

private theorem signedRange_cappedMagnitude (negative : Bool) (magnitude : Nat) :
    signedRange (signedMagnitude negative (min (2^255 + 1) magnitude)) =
      signedRange (signedMagnitude negative magnitude) := by
  by_cases fits : magnitude ≤ 2^255 + 1
  · rw [Nat.min_eq_right fits]
  · have atLeastCap : 2^255 + 1 ≤ magnitude := by omega
    rw [Nat.min_eq_left atLeastCap, signedRange_largeMagnitude negative (Nat.le_refl _),
      signedRange_largeMagnitude negative atLeastCap]

def i256_checked_pow (lhs : Word) (rhs : U32) : Option Word :=
  checkedSigned (signedMagnitude (negativePower lhs.toInt rhs.toNat)
    (cappedPow (2^255 + 1) lhs.toInt.natAbs rhs.toNat))

theorem i256_checked_pow_spec (lhs : Word) (rhs : U32) :
    (i256_checked_pow lhs rhs).map BitVec.toInt = signedRange (lhs.toInt^rhs.toNat) := by
  rw [i256_checked_pow, checkedSigned_decode, cappedPow_spec, signedRange_cappedMagnitude,
    signedMagnitude_pow]

def i256_pow (lhs : Word) (rhs : U32) : Except ArithmeticError Word :=
  arithmeticResult (i256_checked_pow lhs rhs)

theorem i256_pow_spec (lhs : Word) (rhs : U32) :
    (i256_pow lhs rhs).map BitVec.toInt = arithmeticResult (signedRange (lhs.toInt^rhs.toNat)) := by
  rw [i256_pow, map_arithmeticResult, i256_checked_pow_spec]

#guard (i256_div (-7#256) 3#256).toOption == some (-2#256)
#guard (i256_rem_euclid (-7#256) (-3#256)).toOption == some 2#256
#guard !(i256_rem_euclid (BitVec.intMin 256) (-1#256)).isOk
#guard (u256_shl (BitVec.allOnes 256) 1#32).toOption == some (-2#256)
#guard !(u256_shl (BitVec.allOnes 256) 256#32).isOk
#guard (i256_shr (-7#256) 1#32).toOption == some (-4#256)
#guard (i256_checked_pow (-2#256) 255#32).map BitVec.toInt == some minI256
#guard (i256_checked_pow 2#256 255#32).isNone
#guard (u256_checked_pow 2#256 (BitVec.allOnes 32)).isNone
#guard u256_checked_pow 0#256 0#32 == some 1#256

end SorobanLean.Host.Math
