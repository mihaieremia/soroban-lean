import SorobanLean.Host.Endian
import SorobanLean.Host.Math

namespace SorobanLean.Host.Int256Codec

open Math (Word)

/-!
Value-level semantics for Protocol 30's 256-bit conversions. The guest adapter handles
argument tags, object lookup and allocation, and the host charges budget separately.
-/

/-- The fixed-size conversion reports `Object/UnexpectedSize` for a byte count other than 32. -/
inductive Error where
  | unexpectedSize
  deriving DecidableEq, Repr

private def join (hiHi hiLo loHi loLo : BitVec 64) : Word :=
  ((hiHi ++ hiLo) ++ (loHi ++ loLo))

def obj_from_u256_pieces (hiHi hiLo loHi loLo : UInt64) : Word :=
  join hiHi.toBitVec hiLo.toBitVec loHi.toBitVec loLo.toBitVec

def obj_from_i256_pieces (hiHi : Int64) (hiLo loHi loLo : UInt64) : Word :=
  join hiHi.toBitVec hiLo.toBitVec loHi.toBitVec loLo.toBitVec

private def piece (word : Word) (offset : Nat) : UInt64 :=
  UInt64.ofBitVec (word.extractLsb' offset 64)

def obj_to_u256_hi_hi (word : Word) : UInt64 := piece word 192
def obj_to_u256_hi_lo (word : Word) : UInt64 := piece word 128
def obj_to_u256_lo_hi (word : Word) : UInt64 := piece word 64
def obj_to_u256_lo_lo (word : Word) : UInt64 := piece word 0

def obj_to_i256_hi_hi (word : Word) : Int64 := (piece word 192).toInt64
def obj_to_i256_hi_lo (word : Word) : UInt64 := piece word 128
def obj_to_i256_lo_hi (word : Word) : UInt64 := piece word 64
def obj_to_i256_lo_lo (word : Word) : UInt64 := piece word 0

theorem obj_from_u256_pieces_spec (hiHi hiLo loHi loLo : UInt64) :
    (obj_from_u256_pieces hiHi hiLo loHi loLo).toNat =
      (hiHi.toNat * 2^64 + hiLo.toNat) * 2^128 + (loHi.toNat * 2^64 + loLo.toNat) := by
  simp only [obj_from_u256_pieces, join, BitVec.toNat_append_eq_mul_add]
  rfl

theorem obj_from_i256_pieces_spec (hiHi : Int64) (hiLo loHi loLo : UInt64) :
    (obj_from_i256_pieces hiHi hiLo loHi loLo).toInt =
      2^128 * (2^64 * hiHi.toInt + hiLo.toNat) + (loHi.toNat * 2^64 + loLo.toNat : Nat) := by
  simp only [obj_from_i256_pieces, join, BitVec.toInt_append, BitVec.toNat_append_eq_mul_add]
  rfl

private theorem piece_spec (word : Word) (offset : Nat) :
    (piece word offset).toNat = word.toNat / 2^offset % 2^64 := by
  change (word.extractLsb' offset 64).toNat = _
  rw [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

theorem obj_to_u256_hi_hi_spec (word : Word) :
    (obj_to_u256_hi_hi word).toNat = word.toNat / 2^192 := by
  rw [obj_to_u256_hi_hi, piece_spec, Nat.mod_eq_of_lt]
  exact (Nat.div_lt_iff_lt_mul (by decide)).2 word.isLt

theorem obj_to_u256_hi_lo_spec (word : Word) : (obj_to_u256_hi_lo word).toNat = word.toNat / 2^128 % 2^64 := piece_spec word 128
theorem obj_to_u256_lo_hi_spec (word : Word) : (obj_to_u256_lo_hi word).toNat = word.toNat / 2^64 % 2^64 := piece_spec word 64
theorem obj_to_u256_lo_lo_spec (word : Word) : (obj_to_u256_lo_lo word).toNat = word.toNat % 2^64 := by
  simpa [obj_to_u256_lo_lo] using piece_spec word 0

theorem obj_to_i256_hi_hi_spec (word : Word) :
    (obj_to_i256_hi_hi word).toInt = Int.bmod (word.toNat / 2^192 : Nat) (2^64) := by
  rw [obj_to_i256_hi_hi, ← obj_to_u256_hi_hi_spec word]
  exact BitVec.toInt_eq_toNat_bmod (piece word 192).toBitVec

theorem obj_to_i256_hi_lo_spec (word : Word) : (obj_to_i256_hi_lo word).toNat = word.toNat / 2^128 % 2^64 := obj_to_u256_hi_lo_spec word
theorem obj_to_i256_lo_hi_spec (word : Word) : (obj_to_i256_lo_hi word).toNat = word.toNat / 2^64 % 2^64 := obj_to_u256_lo_hi_spec word
theorem obj_to_i256_lo_lo_spec (word : Word) : (obj_to_i256_lo_lo word).toNat = word.toNat % 2^64 := obj_to_u256_lo_lo_spec word

/-- Interpret the leading byte as the most significant byte. -/
abbrev bigEndianNat := Endian.readBE

/-- An unsigned big-endian value fits in the width of its input. -/
abbrev bigEndianNat_lt := Endian.readBE_lt

abbrev disassemble_assemble := Endian.disassemble_assemble

private def fromBytes (bytes : ByteArray) : Except Error Word :=
  if bytes.size = 32 then .ok (BitVec.ofNat 256 (bigEndianNat bytes)) else .error .unexpectedSize

private def toBytes (word : Word) : ByteArray :=
  Endian.writeBE 32 word.toNat

def u256_val_from_be_bytes (bytes : ByteArray) : Except Error Word := fromBytes bytes
def i256_val_from_be_bytes (bytes : ByteArray) : Except Error Word := fromBytes bytes

def u256_val_to_be_bytes (word : Word) : ByteArray := toBytes word
def i256_val_to_be_bytes (word : Word) : ByteArray := toBytes word

private theorem decodedNat (bytes : ByteArray) (size : bytes.size = 32) :
    (BitVec.ofNat 256 (bigEndianNat bytes)).toNat = bigEndianNat bytes := by
  have b := bigEndianNat_lt bytes
  rw [size] at b
  exact Nat.mod_eq_of_lt b

private theorem fromBytes_map {α : Type} (bytes : ByteArray) (f : Word → α) :
    (fromBytes bytes).map f =
      if bytes.size = 32 then .ok (f (BitVec.ofNat 256 (bigEndianNat bytes)))
      else .error .unexpectedSize := by
  by_cases size : bytes.size = 32 <;> simp [fromBytes, Except.map, size]

theorem u256_val_from_be_bytes_spec (bytes : ByteArray) :
    (u256_val_from_be_bytes bytes).map BitVec.toNat =
      if bytes.size = 32 then .ok (bigEndianNat bytes) else .error .unexpectedSize := by
  rw [u256_val_from_be_bytes, fromBytes_map]
  split
  · rw [decodedNat _ ‹_›]
  · rfl

theorem i256_val_from_be_bytes_spec (bytes : ByteArray) :
    (i256_val_from_be_bytes bytes).map BitVec.toInt =
      if bytes.size = 32 then .ok (Int.bmod (bigEndianNat bytes) (2^256))
      else .error .unexpectedSize := by
  rw [i256_val_from_be_bytes, fromBytes_map]
  split
  · rw [BitVec.toInt_eq_toNat_bmod, decodedNat _ ‹_›]
  · rfl

theorem u256_val_from_be_bytes_error_iff (bytes : ByteArray) :
    u256_val_from_be_bytes bytes = .error .unexpectedSize ↔ bytes.size ≠ 32 := by
  by_cases h : bytes.size = 32 <;> simp [u256_val_from_be_bytes, fromBytes, h]

private theorem toBytes_spec (word : Word) :
    (toBytes word).size = 32 ∧
      ∀ i, i < 32 → (toBytes word).data.toList[i]? =
        some (UInt8.ofNat (word.toNat / 256^(31 - i))) :=
  ⟨Endian.writeBE_size 32 word.toNat, fun i hi => Endian.writeBE_index 32 word.toNat i hi⟩

theorem u256_val_to_be_bytes_spec (word : Word) :
    (u256_val_to_be_bytes word).size = 32 ∧
      ∀ i, i < 32 → (u256_val_to_be_bytes word).data.toList[i]? =
        some (UInt8.ofNat (word.toNat / 256^(31 - i))) :=
  toBytes_spec word

theorem i256_val_to_be_bytes_spec (word : Word) :
    (i256_val_to_be_bytes word).size = 32 ∧
      ∀ i, i < 32 → (i256_val_to_be_bytes word).data.toList[i]? =
        some (UInt8.ofNat (word.toNat / 256^(31 - i))) :=
  toBytes_spec word

private theorem fromBytes_toBytes (word : Word) : fromBytes (toBytes word) = .ok word := by
  have rt : bigEndianNat (toBytes word) = word.toNat := by
    simpa [bigEndianNat, toBytes, Nat.mod_eq_of_lt word.isLt] using Endian.readBE_writeBE 32 word.toNat
  have sz : (toBytes word).size = 32 := Endian.writeBE_size 32 word.toNat
  rw [fromBytes, ite_eq_left sz, rt]; simp

theorem u256_be_bytes_roundtrip (word : Word) : u256_val_from_be_bytes (u256_val_to_be_bytes word) = .ok word :=
  fromBytes_toBytes word
theorem i256_be_bytes_roundtrip (word : Word) : i256_val_from_be_bytes (i256_val_to_be_bytes word) = .ok word :=
  fromBytes_toBytes word

private theorem toBytes_fromBytes (bytes : ByteArray) (size : bytes.size = 32) :
    (fromBytes bytes).map toBytes = .ok bytes := by
  rw [fromBytes, ite_eq_left size]
  change Except.ok (Endian.writeBE 32 (BitVec.ofNat 256 (bigEndianNat bytes)).toNat) = _
  rw [decodedNat bytes size, ← size, Endian.writeBE_readBE]

theorem u256_be_bytes_roundtrip_of_size (bytes : ByteArray) (size : bytes.size = 32) :
    (u256_val_from_be_bytes bytes).map u256_val_to_be_bytes = .ok bytes := toBytes_fromBytes bytes size
theorem i256_be_bytes_roundtrip_of_size (bytes : ByteArray) (size : bytes.size = 32) :
    (i256_val_from_be_bytes bytes).map i256_val_to_be_bytes = .ok bytes := toBytes_fromBytes bytes size

end SorobanLean.Host.Int256Codec
