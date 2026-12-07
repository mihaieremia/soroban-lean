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

private def checkedUnsigned (value : Nat) : Option Word := (unsignedRange value).map (BitVec.ofNat 256)
private def checkedSigned (value : Int) : Option Word := (signedRange value).map (BitVec.ofInt 256)

private theorem checkedUnsigned_decode (value : Nat) :
    (checkedUnsigned value).map BitVec.toNat = unsignedRange value := by
  by_cases h : value < 2^256 <;> simp [checkedUnsigned, unsignedRange, h, Nat.mod_eq_of_lt]

private theorem checkedSigned_decode (value : Int) :
    (checkedSigned value).map BitVec.toInt = signedRange value := by
  by_cases h : minI256 ≤ value ∧ value < maxI256Exclusive
  · simp [checkedSigned, signedRange, h, BitVec.toInt_ofInt_eq_self (w := 256) (by decide) h.1 h.2]
  · simp [checkedSigned, signedRange, h]

private def unsignedDifference (lhs rhs : Nat) : Option Nat :=
  if rhs ≤ lhs then some (lhs - rhs) else none

def u256_checked_add (lhs rhs : Word) : Option Word := checkedUnsigned (lhs.toNat + rhs.toNat)
def u256_checked_sub (lhs rhs : Word) : Option Word := (unsignedDifference lhs.toNat rhs.toNat).map (BitVec.ofNat 256)
def u256_checked_mul (lhs rhs : Word) : Option Word := checkedUnsigned (lhs.toNat * rhs.toNat)
def i256_checked_add (lhs rhs : Word) : Option Word := checkedSigned (lhs.toInt + rhs.toInt)
def i256_checked_sub (lhs rhs : Word) : Option Word := checkedSigned (lhs.toInt - rhs.toInt)
def i256_checked_mul (lhs rhs : Word) : Option Word := checkedSigned (lhs.toInt * rhs.toInt)

theorem u256_checked_add_spec (lhs rhs : Word) :
    (u256_checked_add lhs rhs).map BitVec.toNat = unsignedRange (lhs.toNat + rhs.toNat) := checkedUnsigned_decode _
theorem u256_checked_sub_spec (lhs rhs : Word) :
    (u256_checked_sub lhs rhs).map BitVec.toNat =
      if rhs.toNat ≤ lhs.toNat then some (lhs.toNat - rhs.toNat) else none := by
  by_cases h : rhs.toNat ≤ lhs.toNat
  · simp [u256_checked_sub, unsignedDifference, h, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) lhs.isLt)]
  · simp [u256_checked_sub, unsignedDifference, h]
theorem u256_checked_mul_spec (lhs rhs : Word) :
    (u256_checked_mul lhs rhs).map BitVec.toNat = unsignedRange (lhs.toNat * rhs.toNat) := checkedUnsigned_decode _
theorem i256_checked_add_spec (lhs rhs : Word) :
    (i256_checked_add lhs rhs).map BitVec.toInt = signedRange (lhs.toInt + rhs.toInt) := checkedSigned_decode _
theorem i256_checked_sub_spec (lhs rhs : Word) :
    (i256_checked_sub lhs rhs).map BitVec.toInt = signedRange (lhs.toInt - rhs.toInt) := checkedSigned_decode _
theorem i256_checked_mul_spec (lhs rhs : Word) :
    (i256_checked_mul lhs rhs).map BitVec.toInt = signedRange (lhs.toInt * rhs.toInt) := checkedSigned_decode _

def u256_add (lhs rhs : Word) : Except ArithmeticError Word := arithmeticResult (u256_checked_add lhs rhs)
def u256_sub (lhs rhs : Word) : Except ArithmeticError Word := arithmeticResult (u256_checked_sub lhs rhs)
def u256_mul (lhs rhs : Word) : Except ArithmeticError Word := arithmeticResult (u256_checked_mul lhs rhs)
def i256_add (lhs rhs : Word) : Except ArithmeticError Word := arithmeticResult (i256_checked_add lhs rhs)
def i256_sub (lhs rhs : Word) : Except ArithmeticError Word := arithmeticResult (i256_checked_sub lhs rhs)
def i256_mul (lhs rhs : Word) : Except ArithmeticError Word := arithmeticResult (i256_checked_mul lhs rhs)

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
  have hPos := Int.emod_nonneg lhs.toInt h
  have hLt := Int.emod_lt lhs.toInt h
  have hRhs : minI256 ≤ rhs.toInt ∧ rhs.toInt < maxI256Exclusive := ⟨BitVec.le_toInt rhs, BitVec.toInt_lt⟩
  have hAbs : (rhs.toInt.natAbs : Int) ≤ maxI256Exclusive := by
    unfold minI256 maxI256Exclusive at *; omega
  exact ⟨Int.le_trans (by decide) hPos, Int.lt_of_lt_of_le hLt hAbs⟩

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
    · have hpos := Nat.pos_of_ne_zero hb
      rw [Nat.min_eq_left (by omega : cap ≤ a),
        Nat.min_eq_left (Nat.le_mul_of_pos_right cap hpos),
        Nat.min_eq_left (Nat.le_trans (by omega) (Nat.le_mul_of_pos_right a hpos))]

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
  · subst exponent; simp [cappedPow]
  · rw [cappedPow, dite_eq_right h]; dsimp only
    rw [cappedPow_spec cap base (exponent / 2), cap_mul]
    have powSplit : base^exponent = (base^(exponent / 2) * base^(exponent / 2)) * base^(exponent % 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show exponent / 2 + exponent / 2 + exponent % 2 = exponent by omega]
    rw [powSplit]
    by_cases parity : exponent % 2 = 0
    · simp [parity]
    · simp [show exponent % 2 = 1 by omega, cap_mul_left]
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
  by_cases neg : base < 0
  · conv => rhs; rw [show base = -(base.natAbs : Int) by omega, Int.neg_pow]
    by_cases odd : exponent % 2 = 1
    · simp [negativePower, neg, odd]
    · simp [negativePower, show exponent % 2 = 0 by omega]
  · simp [negativePower, neg, Int.ofNat_natAbs_of_nonneg (by omega : 0 ≤ base)]

private theorem signedRange_largeMagnitude (negative : Bool) {magnitude : Nat}
    (h : 2^255 + 1 ≤ magnitude) :
    signedRange (signedMagnitude negative magnitude) = none := by
  cases negative <;> simp [signedRange, signedMagnitude, minI256, maxI256Exclusive] <;> omega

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

/-! ## Ergonomic Introduction, Elimination & Error Lemmas -/

theorem u256_ofNat_toNat {n : Nat} (h : n < 2^256) : (BitVec.ofNat 256 n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem i256_ofInt_toInt {z : Int} (h : minI256 ≤ z ∧ z < maxI256Exclusive) :
    (BitVec.ofInt 256 z).toInt = z :=
  BitVec.toInt_ofInt_eq_self (w := 256) (by decide) h.1 h.2

theorem u256_ok_of_map {op : Except ArithmeticError Word} {n : Nat}
    (h : op.map BitVec.toNat = .ok n) : op = .ok (BitVec.ofNat 256 n) := by
  cases op <;> simp [Except.map] at h; subst h; simp

theorem i256_ok_of_map {op : Except ArithmeticError Word} {z : Int}
    (h : op.map BitVec.toInt = .ok z) : op = .ok (BitVec.ofInt 256 z) := by
  cases op <;> simp [Except.map] at h; subst h; simp

theorem some_of_arithmeticResult_eq_ok {α : Type} {op : Option α} {x : α}
    (h : arithmeticResult op = .ok x) : op = some x := by
  cases op <;> cases h; rfl

private theorem eq_ok_iff_of_spec {α : Type} {op : Except ArithmeticError Word} {val : α} {P : Prop}
    [Decidable P] (proj : Word → α) (inj : ∀ {a b : Word}, proj a = proj b → a = b)
    (hspec : op.map proj = if P then .ok val else .error .arithDomain) {w : Word} :
    op = .ok w ↔ P ∧ proj w = val := by
  by_cases hp : P <;> cases op <;> simp_all [Except.map]
  exact ⟨fun h => by subst h; exact hspec, fun h => inj (hspec.trans h.symm)⟩

private theorem u256_eq_ok_iff_of_spec {op : Except ArithmeticError Word} {n : Nat} {P : Prop}
    [Decidable P] (hspec : op.map BitVec.toNat = arithmeticResult (if P then some n else none))
    {w : Word} : op = .ok w ↔ P ∧ w.toNat = n :=
  eq_ok_iff_of_spec BitVec.toNat BitVec.eq_of_toNat_eq
    (hspec.trans (by by_cases h : P <;> simp [h, arithmeticResult]))

private theorem i256_eq_ok_iff_of_spec {op : Except ArithmeticError Word} {z : Int}
    (hspec : op.map BitVec.toInt = arithmeticResult (signedRange z)) {w : Word} :
    op = .ok w ↔ (minI256 ≤ z ∧ z < maxI256Exclusive) ∧ w.toInt = z :=
  eq_ok_iff_of_spec BitVec.toInt BitVec.eq_of_toInt_eq
    (hspec.trans (by by_cases h : minI256 ≤ z ∧ z < maxI256Exclusive <;> simp [h, signedRange, arithmeticResult]))

theorem u256_add_eq_ok_iff {lhs rhs w : Word} :
    u256_add lhs rhs = .ok w ↔ lhs.toNat + rhs.toNat < 2^256 ∧ w.toNat = lhs.toNat + rhs.toNat :=
  u256_eq_ok_iff_of_spec (u256_add_spec lhs rhs)
theorem u256_add_eq_ok {lhs rhs : Word} (fits : lhs.toNat + rhs.toNat < 2^256) :
    u256_add lhs rhs = .ok (BitVec.ofNat 256 (lhs.toNat + rhs.toNat)) :=
  u256_add_eq_ok_iff.mpr ⟨fits, u256_ofNat_toNat fits⟩
theorem u256_add_overflow {lhs rhs : Word} (overflow : 2^256 ≤ lhs.toNat + rhs.toNat) :
    u256_add lhs rhs = .error .arithDomain := by
  simp [u256_add, u256_checked_add, checkedUnsigned, unsignedRange, arithmeticResult, Nat.not_lt.mpr overflow]

theorem u256_sub_eq_ok_iff {lhs rhs w : Word} :
    u256_sub lhs rhs = .ok w ↔ rhs.toNat ≤ lhs.toNat ∧ w.toNat = lhs.toNat - rhs.toNat :=
  u256_eq_ok_iff_of_spec (u256_sub_spec lhs rhs)
theorem u256_sub_eq_ok {lhs rhs : Word} (ordered : rhs.toNat ≤ lhs.toNat) :
    u256_sub lhs rhs = .ok (BitVec.ofNat 256 (lhs.toNat - rhs.toNat)) :=
  u256_sub_eq_ok_iff.mpr ⟨ordered, u256_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) lhs.isLt)⟩
theorem u256_sub_underflow {lhs rhs : Word} (underflow : lhs.toNat < rhs.toNat) :
    u256_sub lhs rhs = .error .arithDomain := by
  simp [u256_sub, u256_checked_sub, unsignedDifference, arithmeticResult, Nat.not_le.mpr underflow]

theorem u256_mul_eq_ok_iff {lhs rhs w : Word} :
    u256_mul lhs rhs = .ok w ↔ lhs.toNat * rhs.toNat < 2^256 ∧ w.toNat = lhs.toNat * rhs.toNat :=
  u256_eq_ok_iff_of_spec (u256_mul_spec lhs rhs)
theorem u256_mul_eq_ok {lhs rhs : Word} (fits : lhs.toNat * rhs.toNat < 2^256) :
    u256_mul lhs rhs = .ok (BitVec.ofNat 256 (lhs.toNat * rhs.toNat)) :=
  u256_mul_eq_ok_iff.mpr ⟨fits, u256_ofNat_toNat fits⟩
theorem u256_mul_overflow {lhs rhs : Word} (overflow : 2^256 ≤ lhs.toNat * rhs.toNat) :
    u256_mul lhs rhs = .error .arithDomain := by
  simp [u256_mul, u256_checked_mul, checkedUnsigned, unsignedRange, arithmeticResult, Nat.not_lt.mpr overflow]

private theorem u256_div_rem_ok_iff {op : Except ArithmeticError Word} {rhs w : Word} {val : Nat}
    (hspec : op.map BitVec.toNat = if rhs.toNat = 0 then .error .arithDomain else .ok val) :
    op = .ok w ↔ rhs.toNat ≠ 0 ∧ w.toNat = val :=
  eq_ok_iff_of_spec BitVec.toNat BitVec.eq_of_toNat_eq
    (hspec.trans (by by_cases h : rhs.toNat = 0 <;> simp [h]))

theorem u256_div_eq_ok_iff {lhs rhs w : Word} :
    u256_div lhs rhs = .ok w ↔ rhs.toNat ≠ 0 ∧ w.toNat = lhs.toNat / rhs.toNat :=
  u256_div_rem_ok_iff (u256_div_spec lhs rhs)
theorem u256_div_eq_ok {lhs rhs : Word} (nonzero : rhs.toNat ≠ 0) :
    u256_div lhs rhs = .ok (BitVec.ofNat 256 (lhs.toNat / rhs.toNat)) :=
  u256_div_eq_ok_iff.mpr ⟨nonzero, u256_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lhs.isLt)⟩
theorem u256_div_zero {lhs rhs : Word} (zero : rhs.toNat = 0) :
    u256_div lhs rhs = .error .arithDomain := by simp [u256_div, zero]

theorem u256_rem_eq_ok_iff {lhs rhs w : Word} :
    u256_rem_euclid lhs rhs = .ok w ↔ rhs.toNat ≠ 0 ∧ w.toNat = lhs.toNat % rhs.toNat :=
  u256_div_rem_ok_iff (u256_rem_euclid_spec lhs rhs)
theorem u256_rem_eq_ok {lhs rhs : Word} (nonzero : rhs.toNat ≠ 0) :
    u256_rem_euclid lhs rhs = .ok (BitVec.ofNat 256 (lhs.toNat % rhs.toNat)) :=
  u256_rem_eq_ok_iff.mpr ⟨nonzero, u256_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.mod_le _ _) lhs.isLt)⟩
theorem u256_rem_zero {lhs rhs : Word} (zero : rhs.toNat = 0) :
    u256_rem_euclid lhs rhs = .error .arithDomain := by simp [u256_rem_euclid, zero]

theorem u256_pow_eq_ok_iff {lhs : Word} {rhs : U32} {w : Word} :
    u256_pow lhs rhs = .ok w ↔ lhs.toNat ^ rhs.toNat < 2^256 ∧ w.toNat = lhs.toNat ^ rhs.toNat :=
  u256_eq_ok_iff_of_spec (u256_pow_spec lhs rhs)
theorem u256_pow_eq_ok {lhs : Word} {rhs : U32} (fits : lhs.toNat ^ rhs.toNat < 2^256) :
    u256_pow lhs rhs = .ok (BitVec.ofNat 256 (lhs.toNat ^ rhs.toNat)) :=
  u256_pow_eq_ok_iff.mpr ⟨fits, u256_ofNat_toNat fits⟩

theorem i256_add_eq_ok_iff {lhs rhs w : Word} :
    i256_add lhs rhs = .ok w ↔
      (minI256 ≤ lhs.toInt + rhs.toInt ∧ lhs.toInt + rhs.toInt < maxI256Exclusive) ∧
        w.toInt = lhs.toInt + rhs.toInt :=
  i256_eq_ok_iff_of_spec (i256_add_spec lhs rhs)
theorem i256_add_eq_ok {lhs rhs : Word}
    (fits : minI256 ≤ lhs.toInt + rhs.toInt ∧ lhs.toInt + rhs.toInt < maxI256Exclusive) :
    i256_add lhs rhs = .ok (BitVec.ofInt 256 (lhs.toInt + rhs.toInt)) :=
  i256_add_eq_ok_iff.mpr ⟨fits, i256_ofInt_toInt fits⟩
theorem i256_add_overflow {lhs rhs : Word}
    (overflow : ¬ (minI256 ≤ lhs.toInt + rhs.toInt ∧ lhs.toInt + rhs.toInt < maxI256Exclusive)) :
    i256_add lhs rhs = .error .arithDomain := by
  simp [i256_add, i256_checked_add, checkedSigned, signedRange, arithmeticResult, overflow]

theorem i256_sub_eq_ok_iff {lhs rhs w : Word} :
    i256_sub lhs rhs = .ok w ↔
      (minI256 ≤ lhs.toInt - rhs.toInt ∧ lhs.toInt - rhs.toInt < maxI256Exclusive) ∧
        w.toInt = lhs.toInt - rhs.toInt :=
  i256_eq_ok_iff_of_spec (i256_sub_spec lhs rhs)
theorem i256_sub_eq_ok {lhs rhs : Word}
    (fits : minI256 ≤ lhs.toInt - rhs.toInt ∧ lhs.toInt - rhs.toInt < maxI256Exclusive) :
    i256_sub lhs rhs = .ok (BitVec.ofInt 256 (lhs.toInt - rhs.toInt)) :=
  i256_sub_eq_ok_iff.mpr ⟨fits, i256_ofInt_toInt fits⟩
theorem i256_sub_overflow {lhs rhs : Word}
    (overflow : ¬ (minI256 ≤ lhs.toInt - rhs.toInt ∧ lhs.toInt - rhs.toInt < maxI256Exclusive)) :
    i256_sub lhs rhs = .error .arithDomain := by
  simp [i256_sub, i256_checked_sub, checkedSigned, signedRange, arithmeticResult, overflow]

theorem i256_mul_eq_ok_iff {lhs rhs w : Word} :
    i256_mul lhs rhs = .ok w ↔
      (minI256 ≤ lhs.toInt * rhs.toInt ∧ lhs.toInt * rhs.toInt < maxI256Exclusive) ∧
        w.toInt = lhs.toInt * rhs.toInt :=
  i256_eq_ok_iff_of_spec (i256_mul_spec lhs rhs)
theorem i256_mul_eq_ok {lhs rhs : Word}
    (fits : minI256 ≤ lhs.toInt * rhs.toInt ∧ lhs.toInt * rhs.toInt < maxI256Exclusive) :
    i256_mul lhs rhs = .ok (BitVec.ofInt 256 (lhs.toInt * rhs.toInt)) :=
  i256_mul_eq_ok_iff.mpr ⟨fits, i256_ofInt_toInt fits⟩
theorem i256_mul_overflow {lhs rhs : Word}
    (overflow : ¬ (minI256 ≤ lhs.toInt * rhs.toInt ∧ lhs.toInt * rhs.toInt < maxI256Exclusive)) :
    i256_mul lhs rhs = .error .arithDomain := by
  simp [i256_mul, i256_checked_mul, checkedSigned, signedRange, arithmeticResult, overflow]

theorem invalidSignedDivision_toInt_iff (lhs rhs : Word) :
    invalidSignedDivision lhs rhs = true ↔
      rhs.toInt = 0 ∨ (lhs.toInt = minI256 ∧ rhs.toInt = -1) := by
  rw [invalidSignedDivision_spec, ← BitVec.toInt_inj (x := rhs) (y := 0#256),
    ← BitVec.toInt_inj (x := lhs) (y := BitVec.intMin 256),
    ← BitVec.toInt_inj (x := rhs) (y := -1#256)]
  rfl

private theorem not_invalidSignedDivision_iff (lhs rhs : Word) :
    ¬ invalidSignedDivision lhs rhs = true ↔
      rhs.toInt ≠ 0 ∧ (lhs.toInt ≠ minI256 ∨ rhs.toInt ≠ -1) := by
  rw [invalidSignedDivision_toInt_iff, not_or, Classical.not_and_iff_not_or_not]

private theorem signed_div_rem_ok_iff {op : Except ArithmeticError Word} {lhs rhs w : Word} {val : Int}
    (hspec : op.map BitVec.toInt = if invalidSignedDivision lhs rhs then .error .arithDomain else .ok val) :
    op = .ok w ↔ rhs.toInt ≠ 0 ∧ (lhs.toInt ≠ minI256 ∨ rhs.toInt ≠ -1) ∧ w.toInt = val := by
  have h := eq_ok_iff_of_spec (op := op) (val := val) (P := ¬ invalidSignedDivision lhs rhs = true)
    BitVec.toInt BitVec.eq_of_toInt_eq
    (hspec.trans (by by_cases hinv : invalidSignedDivision lhs rhs = true <;> simp [hinv])) (w := w)
  rw [h, not_invalidSignedDivision_iff, and_assoc]

theorem i256_div_eq_ok_iff {lhs rhs w : Word} :
    i256_div lhs rhs = .ok w ↔
      rhs.toInt ≠ 0 ∧ (lhs.toInt ≠ minI256 ∨ rhs.toInt ≠ -1) ∧ w.toInt = lhs.toInt.tdiv rhs.toInt :=
  signed_div_rem_ok_iff (i256_div_spec lhs rhs)
theorem i256_div_eq_ok {lhs rhs : Word} (nonzero : rhs.toInt ≠ 0)
    (noOverflow : lhs.toInt ≠ minI256 ∨ rhs.toInt ≠ -1) :
    i256_div lhs rhs = .ok (BitVec.ofInt 256 (lhs.toInt.tdiv rhs.toInt)) := by
  have htoInt := BitVec.toInt_sdiv_of_ne_or_ne lhs rhs
    (validSignedDivision_noOverflow ((not_invalidSignedDivision_iff lhs rhs).mpr ⟨nonzero, noOverflow⟩))
  exact i256_div_eq_ok_iff.mpr ⟨nonzero, noOverflow,
    i256_ofInt_toInt (htoInt ▸ ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩)⟩
theorem i256_div_zero {lhs rhs : Word} (zero : rhs.toInt = 0) :
    i256_div lhs rhs = .error .arithDomain := by
  simp [i256_div, (invalidSignedDivision_toInt_iff lhs rhs).mpr (.inl zero)]
theorem i256_div_overflow {lhs rhs : Word} (hMin : lhs.toInt = minI256) (hNegOne : rhs.toInt = -1) :
    i256_div lhs rhs = .error .arithDomain := by
  simp [i256_div, (invalidSignedDivision_toInt_iff lhs rhs).mpr (.inr ⟨hMin, hNegOne⟩)]

theorem i256_rem_eq_ok_iff {lhs rhs w : Word} :
    i256_rem_euclid lhs rhs = .ok w ↔
      rhs.toInt ≠ 0 ∧ (lhs.toInt ≠ minI256 ∨ rhs.toInt ≠ -1) ∧ w.toInt = lhs.toInt % rhs.toInt :=
  signed_div_rem_ok_iff (i256_rem_euclid_spec lhs rhs)
theorem i256_rem_eq_ok {lhs rhs : Word} (nonzero : rhs.toInt ≠ 0)
    (noOverflow : lhs.toInt ≠ minI256 ∨ rhs.toInt ≠ -1) :
    i256_rem_euclid lhs rhs = .ok (BitVec.ofInt 256 (lhs.toInt % rhs.toInt)) :=
  i256_rem_eq_ok_iff.mpr ⟨nonzero, noOverflow, i256_ofInt_toInt (signedRemainder_fits nonzero)⟩
theorem i256_rem_zero {lhs rhs : Word} (zero : rhs.toInt = 0) :
    i256_rem_euclid lhs rhs = .error .arithDomain := by
  simp [i256_rem_euclid, (invalidSignedDivision_toInt_iff lhs rhs).mpr (.inl zero)]
theorem i256_rem_overflow {lhs rhs : Word} (hMin : lhs.toInt = minI256) (hNegOne : rhs.toInt = -1) :
    i256_rem_euclid lhs rhs = .error .arithDomain := by
  simp [i256_rem_euclid, (invalidSignedDivision_toInt_iff lhs rhs).mpr (.inr ⟨hMin, hNegOne⟩)]

theorem i256_pow_eq_ok_iff {lhs : Word} {rhs : U32} {w : Word} :
    i256_pow lhs rhs = .ok w ↔
      (minI256 ≤ lhs.toInt ^ rhs.toNat ∧ lhs.toInt ^ rhs.toNat < maxI256Exclusive) ∧
        w.toInt = lhs.toInt ^ rhs.toNat :=
  i256_eq_ok_iff_of_spec (i256_pow_spec lhs rhs)
theorem i256_pow_eq_ok {lhs : Word} {rhs : U32}
    (fits : minI256 ≤ lhs.toInt ^ rhs.toNat ∧ lhs.toInt ^ rhs.toNat < maxI256Exclusive) :
    i256_pow lhs rhs = .ok (BitVec.ofInt 256 (lhs.toInt ^ rhs.toNat)) :=
  i256_pow_eq_ok_iff.mpr ⟨fits, i256_ofInt_toInt fits⟩

/-! ## Regression Unit Checks -/

theorem unit_u256_eq_ok :
    u256_add 3#256 4#256 = .ok 7#256 ∧
    u256_sub 10#256 4#256 = .ok 6#256 ∧
    u256_mul 6#256 7#256 = .ok 42#256 ∧
    u256_div 43#256 5#256 = .ok 8#256 ∧
    u256_rem_euclid 43#256 5#256 = .ok 3#256 :=
  ⟨by simpa using u256_add_eq_ok (lhs := 3#256) (rhs := 4#256) (by decide),
   by simpa using u256_sub_eq_ok (lhs := 10#256) (rhs := 4#256) (by decide),
   by simpa using u256_mul_eq_ok (lhs := 6#256) (rhs := 7#256) (by decide),
   by simpa using u256_div_eq_ok (lhs := 43#256) (rhs := 5#256) (by decide),
   by simpa using u256_rem_eq_ok (lhs := 43#256) (rhs := 5#256) (by decide)⟩

theorem unit_i256_eq_ok :
    i256_add (-3#256) 10#256 = .ok 7#256 ∧
    i256_sub 3#256 10#256 = .ok (-7#256) ∧
    i256_mul (-6#256) 7#256 = .ok (-42#256) ∧
    i256_div (-7#256) 3#256 = .ok (-2#256) ∧
    i256_rem_euclid (-7#256) (-3#256) = .ok 2#256 :=
  ⟨by simpa using i256_add_eq_ok (lhs := -3#256) (rhs := 10#256) (by unfold minI256 maxI256Exclusive; decide),
   by simpa using i256_sub_eq_ok (lhs := 3#256) (rhs := 10#256) (by unfold minI256 maxI256Exclusive; decide),
   by simpa using i256_mul_eq_ok (lhs := -6#256) (rhs := 7#256) (by unfold minI256 maxI256Exclusive; decide),
   by simpa using i256_div_eq_ok (lhs := -7#256) (rhs := 3#256) (by decide) (.inr (by decide)),
   by simpa using i256_rem_eq_ok (lhs := -7#256) (rhs := -3#256) (by decide) (.inl (by unfold minI256; decide))⟩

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
