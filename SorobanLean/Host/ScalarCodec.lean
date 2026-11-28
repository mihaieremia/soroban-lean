import SorobanLean.Host.RuntimeVal
import SorobanLean.Host.Value

namespace SorobanLean.Host.ScalarCodec

abbrev Limb := BitVec 64
abbrev Wide := BitVec 128

/-!
Value-level semantics for Protocol 30's 128-bit limbs and time values.
The raw constructor imports build host objects even when their payload fits
in a small Val. Guest marshalling handles object allocation, lookup, and tags.
-/

def obj_from_u128_pieces (hi lo : Limb) : Wide := hi ++ lo

def obj_from_i128_pieces (hi lo : Limb) : Wide := hi ++ lo

def obj_to_u128_lo64 (bits : Wide) : Limb := bits.extractLsb' 0 64

def obj_to_u128_hi64 (bits : Wide) : Limb := bits.extractLsb' 64 64

def obj_to_i128_lo64 (bits : Wide) : Limb := bits.extractLsb' 0 64

def obj_to_i128_hi64 (bits : Wide) : Limb := bits.extractLsb' 64 64

theorem obj_from_u128_pieces_spec (hi lo : Limb) :
    (obj_from_u128_pieces hi lo).toNat = hi.toNat * 2^64 + lo.toNat :=
  BitVec.toNat_append_eq_mul_add hi lo

/-- The signed interpretation comes entirely from the high limb. -/
theorem obj_from_i128_pieces_spec (hi lo : Limb) :
    (obj_from_i128_pieces hi lo).toInt = 2^64 * hi.toInt + lo.toNat :=
  BitVec.toInt_append

@[simp] theorem obj_to_u128_hi64_from_pieces (hi lo : Limb) :
    obj_to_u128_hi64 (obj_from_u128_pieces hi lo) = hi :=
  BitVec.extractLsb'_append_eq_left

@[simp] theorem obj_to_u128_lo64_from_pieces (hi lo : Limb) :
    obj_to_u128_lo64 (obj_from_u128_pieces hi lo) = lo :=
  BitVec.extractLsb'_append_eq_right

@[simp] theorem obj_to_i128_hi64_from_pieces (hi lo : Limb) :
    obj_to_i128_hi64 (obj_from_i128_pieces hi lo) = hi :=
  BitVec.extractLsb'_append_eq_left

@[simp] theorem obj_to_i128_lo64_from_pieces (hi lo : Limb) :
    obj_to_i128_lo64 (obj_from_i128_pieces hi lo) = lo :=
  BitVec.extractLsb'_append_eq_right

theorem u128_from_extracted_pieces (bits : Wide) :
    obj_from_u128_pieces (obj_to_u128_hi64 bits) (obj_to_u128_lo64 bits) = bits :=
  BitVec.extractLsb'_append_extractLsb'

theorem i128_from_extracted_pieces (bits : Wide) :
    obj_from_i128_pieces (obj_to_i128_hi64 bits) (obj_to_i128_lo64 bits) = bits :=
  BitVec.extractLsb'_append_extractLsb'

theorem obj_to_u128_hi64_spec (bits : Wide) :
    (obj_to_u128_hi64 bits).toNat = bits.toNat / 2^64 := by
  unfold obj_to_u128_hi64
  rw [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  exact (Nat.div_lt_iff_lt_mul (by decide)).2 bits.isLt

theorem obj_to_u128_lo64_spec (bits : Wide) :
    (obj_to_u128_lo64 bits).toNat = bits.toNat % 2^64 := rfl

theorem obj_to_i128_hi64_spec (bits : Wide) :
    (obj_to_i128_hi64 bits).toInt = Int.bmod (bits.toNat / 2^64 : Nat) (2^64) := by
  rw [BitVec.toInt_eq_toNat_bmod]
  exact congrArg (fun n : Nat => Int.bmod n (2^64)) (obj_to_u128_hi64_spec bits)

theorem obj_to_i128_lo64_spec (bits : Wide) :
    (obj_to_i128_lo64 bits).toNat = bits.toNat % 2^64 := rfl

structure TimepointObject where
  bits : Limb
  deriving DecidableEq, Repr

structure DurationObject where
  bits : Limb
  deriving DecidableEq, Repr

def timepoint_obj_from_u64 (bits : Limb) : TimepointObject := ⟨bits⟩

def timepoint_obj_to_u64 (object : TimepointObject) : Limb := object.bits

def duration_obj_from_u64 (bits : Limb) : DurationObject := ⟨bits⟩

def duration_obj_to_u64 (object : DurationObject) : Limb := object.bits

@[simp] theorem timepoint_object_roundtrip (bits : Limb) :
    timepoint_obj_to_u64 (timepoint_obj_from_u64 bits) = bits :=
  rfl

@[simp] theorem duration_object_roundtrip (bits : Limb) :
    duration_obj_to_u64 (duration_obj_from_u64 bits) = bits :=
  rfl

def timepointSmallTag : Value.Tag := 8

def timepointObjectTag : Value.Tag := 66

def durationSmallTag : Value.Tag := 9

def durationObjectTag : Value.Tag := 67

def int128SmallTag : IntSign → Value.Tag
  | .unsigned => 10
  | .signed => 11

def int128ObjectTag : IntSign → Value.Tag
  | .unsigned => 68
  | .signed => 69

/-- Small unsigned payloads zero-extend. Small signed payloads sign-extend. -/
def extendSmall (sign : IntSign) (width : Nat) (body : Value.Body) : BitVec width :=
  match sign with
  | .unsigned => body.setWidth width
  | .signed => body.signExtend width

/-- Val conversion selects an inline body only when it represents the full value. -/
def smallBody (sign : IntSign) (bits : BitVec width) : Option Value.Body :=
  let body := bits.setWidth 56
  if extendSmall sign width body = bits then some body else none

theorem read_uint_small (body : Value.Body) (width : Nat) (fits : 56 ≤ width) :
    (extendSmall .unsigned width body).toNat = body.toNat :=
  BitVec.toNat_setWidth_of_le fits

theorem read_int_small (body : Value.Body) (width : Nat) (fits : 56 ≤ width) :
    (extendSmall .signed width body).toInt = body.toInt :=
  BitVec.toInt_signExtend_of_le fits

theorem unsigned_fits_small {width : Nat} (bits : BitVec width) (widthBound : 56 ≤ width) :
    extendSmall .unsigned width (bits.setWidth 56) = bits ↔ bits.toNat < 2^56 := by
  rw [← BitVec.toNat_inj, read_uint_small _ _ widthBound, BitVec.toNat_setWidth]
  constructor
  · intro eq
    exact eq ▸ Nat.mod_lt _ (by decide)
  · exact Nat.mod_eq_of_lt

theorem signed_fits_small {width : Nat} (bits : BitVec width) (widthBound : 56 ≤ width) :
    extendSmall .signed width (bits.setWidth 56) = bits ↔
      -(2^55 : Int) ≤ bits.toInt ∧ bits.toInt < 2^55 := by
  rw [← BitVec.toInt_inj, read_int_small _ _ widthBound,
    ← BitVec.signExtend_eq_setWidth_of_le bits widthBound,
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le bits widthBound]
  constructor
  · intro eq
    have lower : -(2^55 : Int) ≤ Int.bmod bits.toInt (2^56) :=
      Int.le_bmod (by decide : 0 < (2^56 : Nat))
    have upper : Int.bmod bits.toInt (2^56) < (2^55 : Int) :=
      Int.bmod_lt (by decide : 0 < (2^56 : Nat))
    exact eq ▸ ⟨lower, upper⟩
  · rintro ⟨lower, upper⟩
    exact Int.bmod_eq_of_le lower upper

theorem small_body_decodes {sign : IntSign} {width : Nat} {bits : BitVec width}
    {body : Value.Body} (chosen : smallBody sign bits = some body) :
    extendSmall sign width body = bits := by
  dsimp only [smallBody] at chosen
  split at chosen
  next fits =>
    rw [← Option.some.inj chosen]
    exact fits
  next => contradiction

theorem unsigned_small_body_spec {width : Nat} (bits : BitVec width) (widthBound : 56 ≤ width) :
    smallBody .unsigned bits =
      if bits.toNat < 2^56 then some (bits.setWidth 56) else none := by
  simp only [smallBody, unsigned_fits_small bits widthBound]

theorem signed_small_body_spec {width : Nat} (bits : BitVec width) (widthBound : 56 ≤ width) :
    smallBody .signed bits =
      if -(2^55 : Int) ≤ bits.toInt ∧ bits.toInt < 2^55 then some (bits.setWidth 56) else none := by
  simp only [smallBody, signed_fits_small bits widthBound]

end SorobanLean.Host.ScalarCodec
