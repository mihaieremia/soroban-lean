import Std

namespace SorobanLean.Host.Value

abbrev Word := BitVec 64
abbrev Tag := BitVec 8
abbrev Body := BitVec 56
abbrev Major := BitVec 32
abbrev Minor := BitVec 24

namespace Tag

def falseVal : Tag := 0
def trueVal : Tag := 1
def void : Tag := 2
def u32Val : Tag := 4
def i32Val : Tag := 5
def bad : Tag := 0x7f

def isObject (tag : Tag) : Bool := decide (63 < tag.toNat ∧ tag.toNat < 80)

def isRecognized (tag : Tag) : Bool := decide (tag.toNat < 15 ∨ tag.isObject = true)

def classify (tag : Tag) : Tag := if tag.isRecognized then tag else bad

theorem isObject_iff (tag : Tag) : tag.isObject = true ↔ 64 ≤ tag.toNat ∧ tag.toNat ≤ 79 := by
  simp [isObject]
  omega

theorem isRecognized_iff (tag : Tag) :
    tag.isRecognized = true ↔ tag.toNat ≤ 14 ∨ (64 ≤ tag.toNat ∧ tag.toNat ≤ 79) := by
  simp only [isRecognized, decide_eq_true_eq, isObject_iff]
  omega

theorem classify_recognized {tag : Tag} (h : tag.isRecognized = true) : tag.classify = tag := by
  simp [classify, h]

theorem classify_unrecognized {tag : Tag} (h : tag.isRecognized = false) :
    tag.classify = bad := by
  simp [classify, h]

end Tag

def pack (body : Body) (tag : Tag) : Word := body ++ tag

def rawTag (value : Word) : Tag := value.extractLsb' 0 8
def body (value : Word) : Body := value.extractLsb' 8 56
def signedBody (value : Word) : Int := (body value).toInt

def major (value : Word) : Major := (body value).extractLsb' 24 32
def minor (value : Word) : Minor := (body value).extractLsb' 0 24

def packFields (major : Major) (minor : Minor) (tag : Tag) : Word :=
  pack (major ++ minor) tag

@[simp] theorem rawTag_pack (payload : Body) (tag : Tag) : rawTag (pack payload tag) = tag :=
  BitVec.extractLsb'_append_eq_right

@[simp] theorem body_pack (payload : Body) (tag : Tag) : body (pack payload tag) = payload :=
  BitVec.extractLsb'_append_eq_left

@[simp] theorem major_packFields (large : Major) (small : Minor) (tag : Tag) :
    major (packFields large small tag) = large := by
  simp only [major, packFields, body_pack, BitVec.extractLsb'_append_eq_left]

@[simp] theorem minor_packFields (large : Major) (small : Minor) (tag : Tag) :
    minor (packFields large small tag) = small := by
  simp only [minor, packFields, body_pack, BitVec.extractLsb'_append_eq_right]

@[simp] theorem rawTag_packFields (large : Major) (small : Minor) (tag : Tag) :
    rawTag (packFields large small tag) = tag :=
  rawTag_pack (large ++ small) tag

theorem repack (value : Word) : pack (body value) (rawTag value) = value :=
  BitVec.extractLsb'_append_extractLsb'

theorem repackFields (value : Word) : packFields (major value) (minor value) (rawTag value) = value := by
  rw [packFields, major, minor, BitVec.extractLsb'_append_extractLsb', repack]

theorem pack_nat (payload : Body) (tag : Tag) :
    (pack payload tag).toNat = payload.toNat * 256 + tag.toNat :=
  BitVec.toNat_append_eq_mul_add payload tag

theorem packFields_nat (large : Major) (small : Minor) (tag : Tag) :
    (packFields large small tag).toNat = large.toNat * 2^32 + small.toNat * 256 + tag.toNat := by
  rw [packFields, pack_nat, BitVec.toNat_append_eq_mul_add]
  change (large.toNat * 16777216 + small.toNat) * 256 + tag.toNat =
    large.toNat * 4294967296 + small.toNat * 256 + tag.toNat
  omega

theorem pack_shift_or (payload : Body) (tag : Tag) :
    pack payload tag = ((payload.setWidth 64 <<< 8) ||| tag.setWidth 64) := by
  simpa only [pack, BitVec.setWidth_eq] using
    (BitVec.setWidth_append_eq_shiftLeft_setWidth_or
      (b := payload) (b' := tag) (w'' := 64))

theorem packFields_shift_or (large : Major) (small : Minor) (tag : Tag) :
    packFields large small tag =
      (((large.setWidth 64 <<< 32) ||| (small.setWidth 64 <<< 8)) ||| tag.setWidth 64) := by
  simpa only [packFields, pack, BitVec.setWidth_eq] using
    (BitVec.setWidth_append_append_eq_shiftLeft_setWidth_or
      (b := large) (b' := small) (b'' := tag) (w''' := 64))

theorem tag_body_disjoint (payload : Body) (tag : Tag) :
    ((payload.setWidth 64 <<< 8) &&& tag.setWidth 64) = 0 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  by_cases h : i < 8
  · simp [h]
  · simp [BitVec.getLsbD_of_ge, h, Nat.le_of_not_gt h]

theorem packFields_injective {large₁ large₂ : Major} {small₁ small₂ : Minor} {tag₁ tag₂ : Tag} :
    packFields large₁ small₁ tag₁ = packFields large₂ small₂ tag₂ ↔
      large₁ = large₂ ∧ small₁ = small₂ ∧ tag₁ = tag₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg major h,
      by simpa using congrArg minor h, by simpa using congrArg rawTag h⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem signedBody_shift (value : Word) : signedBody value = (value.sshiftRight 8).toInt := by
  have raw : value.toInt = 256 * (body value).toInt + (rawTag value).toNat := by
    calc
      _ = (pack (body value) (rawTag value)).toInt := congrArg BitVec.toInt (repack value).symm
      _ = _ := by rw [pack, BitVec.toInt_append]; rfl
  have tagBound : (rawTag value).toNat < 256 := (rawTag value).isLt
  rw [signedBody, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, raw]
  change (body value).toInt = (256 * (body value).toInt + (rawTag value).toNat) / 256
  omega

def fromU32 (bits : BitVec 32) : Word := packFields bits 0 .u32Val
def fromI32 (bits : BitVec 32) : Word := packFields bits 0 .i32Val

def fromVoid : Word := pack 0 .void
def fromBool (value : Bool) : Word := pack 0 (if value then .trueVal else .falseVal)

/-- Rust's tag-only conversion projects the major field. The host's value
    integrity check separately requires the 24 reserved bits to be zero. -/
def tryU32 (value : Word) : Option (BitVec 32) :=
  if rawTag value = .u32Val then some (major value) else none

def tryI32 (value : Word) : Option (BitVec 32) :=
  if rawTag value = .i32Val then some (major value) else none

def tryBool (value : Word) : Option Bool :=
  if rawTag value = .trueVal then some true
  else if rawTag value = .falseVal then some false else none

def IsCanonicalU32 (value : Word) : Prop := rawTag value = .u32Val ∧ minor value = 0
def IsCanonicalI32 (value : Word) : Prop := rawTag value = .i32Val ∧ minor value = 0

theorem fromU32_nat (bits : BitVec 32) : (fromU32 bits).toNat = bits.toNat * 2^32 + 4 := by
  simp [fromU32, packFields_nat, show Tag.u32Val.toNat = 4 by decide]

theorem fromI32_nat (bits : BitVec 32) : (fromI32 bits).toNat = bits.toNat * 2^32 + 5 := by
  simp [fromI32, packFields_nat, show Tag.i32Val.toNat = 5 by decide]

@[simp] theorem tryU32_fromU32 (bits : BitVec 32) : tryU32 (fromU32 bits) = some bits := by
  simp [tryU32, fromU32]

@[simp] theorem tryI32_fromI32 (bits : BitVec 32) : tryI32 (fromI32 bits) = some bits := by
  simp [tryI32, fromI32]

theorem tryI32_toInt (bits : BitVec 32) :
    (tryI32 (fromI32 bits)).map BitVec.toInt = some bits.toInt := by simp

@[simp] theorem tryBool_fromBool (value : Bool) : tryBool (fromBool value) = some value := by
  cases value <;> simp [tryBool, fromBool, Tag.trueVal, Tag.falseVal]

theorem isCanonicalU32_iff (value : Word) : IsCanonicalU32 value ↔ fromU32 (major value) = value := by
  constructor
  · rintro ⟨tagMatch, zeroMinor⟩
    simpa only [tagMatch, zeroMinor, fromU32] using repackFields value
  · intro h
    rw [← h]
    simp [fromU32, IsCanonicalU32]

theorem isCanonicalI32_iff (value : Word) : IsCanonicalI32 value ↔ fromI32 (major value) = value := by
  constructor
  · rintro ⟨tagMatch, zeroMinor⟩
    simpa only [tagMatch, zeroMinor, fromI32] using repackFields value
  · intro h
    rw [← h]
    simp [fromI32, IsCanonicalI32]

theorem fromU32_ne_fromI32 (unsigned signed : BitVec 32) : fromU32 unsigned ≠ fromI32 signed := by
  intro h
  have tagMatch : Tag.u32Val = Tag.i32Val := by simpa [fromU32, fromI32] using congrArg rawTag h
  contradiction

theorem fromVoid_nat : fromVoid.toNat = 2 := rfl

theorem fromBool_nat (value : Bool) : (fromBool value).toNat = if value then 1 else 0 := by
  cases value <;> rfl

end SorobanLean.Host.Value
