import SorobanLean.Host.Int256Codec
import SorobanLean.SDK.Math

namespace SorobanLean.SDK.Int256

open SorobanLean.Host
open Host.Math (Word)

/-!
Value-level models of `soroban-sdk` 29.0.1's U256 and I256 constructors.
`from_parts` calls the object constructor. `from_be_bytes` takes the value path, which
can return an inline value, and a rejected byte length traps through `unwrap_infallible`.
The constructors below relate the decoded values after either successful host call.
-/

private theorem decode_size_error (bytes : ByteArray) :
    Int256Codec.u256_val_from_be_bytes bytes = .error .unexpectedSize ↔ bytes.size ≠ 32 := by
  have spec := Int256Codec.u256_val_from_be_bytes_spec bytes
  cases dec : Int256Codec.u256_val_from_be_bytes bytes with
  | error err => cases err; constructor <;> intro h <;> simp_all [Except.map]
  | ok word => constructor <;> intro h <;> simp_all [Except.map]

private theorem decode_size {bytes : ByteArray} {word : Word}
    (decoded : Int256Codec.u256_val_from_be_bytes bytes = .ok word) : bytes.size = 32 := by
  by_cases size : bytes.size = 32; exact size
  have := (decode_size_error bytes).mpr size; rw [decoded] at this; contradiction

private theorem decode_equals_word_iff (bytes : ByteArray) (word : Word) :
    Int256Codec.u256_val_from_be_bytes bytes = .ok word ↔ bytes = Int256Codec.u256_val_to_be_bytes word := by
  constructor
  · intro decoded
    have rt := Int256Codec.u256_be_bytes_roundtrip_of_size bytes (decode_size decoded)
    rw [decoded] at rt; exact (Except.ok.inj rt).symm
  · rintro rfl; exact Int256Codec.u256_be_bytes_roundtrip word

namespace U256

abbrev from_parts := Int256Codec.obj_from_u256_pieces
abbrev from_be_bytes := Int256Codec.u256_val_from_be_bytes
abbrev to_be_bytes := Int256Codec.u256_val_to_be_bytes

theorem from_be_bytes_eq_from_parts_iff (bytes : ByteArray) (hiHi hiLo loHi loLo : UInt64) :
    from_be_bytes bytes = .ok (from_parts hiHi hiLo loHi loLo) ↔
      bytes = to_be_bytes (from_parts hiHi hiLo loHi loLo) :=
  decode_equals_word_iff bytes _

theorem from_be_bytes_size_error (bytes : ByteArray) :
    from_be_bytes bytes = .error .unexpectedSize ↔ bytes.size ≠ 32 :=
  decode_size_error bytes

theorem to_be_bytes_size (word : Word) : (to_be_bytes word).size = 32 :=
  (Int256Codec.u256_val_to_be_bytes_spec word).1

theorem from_be_bytes_eq_ok {bytes : ByteArray} (h : bytes.size = 32) :
    from_be_bytes bytes = .ok (BitVec.ofNat 256 (Int256Codec.bigEndianNat bytes)) := by
  have spec := Int256Codec.u256_val_from_be_bytes_spec bytes
  cases dec : from_be_bytes bytes with
  | error e => simp [dec, h, Except.map] at spec
  | ok w =>
    have hw : w.toNat = Int256Codec.bigEndianNat bytes := by simpa [from_be_bytes, dec, h, Except.map] using spec
    have hb : Int256Codec.bigEndianNat bytes < 2^256 := by simpa [h] using Int256Codec.bigEndianNat_lt bytes
    exact congrArg Except.ok (BitVec.eq_of_toNat_eq (hw.trans (Host.Math.u256_ofNat_toNat hb).symm))

export SorobanLean.SDK.Math.U256
  (add sub mul div rem_euclid pow shl shr
   checked_add checked_sub checked_mul checked_pow checked_div checked_rem_euclid checked_shl checked_shr
   checked_add_spec checked_sub_spec checked_mul_spec checked_pow_spec
   checked_div_spec checked_rem_euclid_spec checked_shl_spec checked_shr_spec
   add_spec sub_spec mul_spec div_spec rem_euclid_spec pow_spec shl_spec shr_spec
   from_u32 from_u128 to_u128 from_u32_spec from_u128_spec from_u128_halves to_u128_halves
   to_u128_spec to_u128_from_u128
   add_eq_ok_iff add_eq_ok add_overflow sub_eq_ok_iff sub_eq_ok sub_underflow
   mul_eq_ok_iff mul_eq_ok mul_overflow div_eq_ok_iff div_eq_ok div_zero
   rem_eq_ok_iff rem_eq_ok rem_zero pow_eq_ok
   checked_add_eq_ok checked_sub_eq_ok checked_mul_eq_ok checked_div_eq_ok checked_rem_eq_ok)

end U256

namespace I256

abbrev from_parts := Int256Codec.obj_from_i256_pieces
abbrev from_be_bytes := Int256Codec.i256_val_from_be_bytes
abbrev to_be_bytes := Int256Codec.i256_val_to_be_bytes

theorem from_be_bytes_eq_from_parts_iff (bytes : ByteArray) (hiHi : Int64)
    (hiLo loHi loLo : UInt64) :
    from_be_bytes bytes = .ok (from_parts hiHi hiLo loHi loLo) ↔
      bytes = to_be_bytes (from_parts hiHi hiLo loHi loLo) :=
  decode_equals_word_iff bytes _

theorem from_be_bytes_size_error (bytes : ByteArray) :
    from_be_bytes bytes = .error .unexpectedSize ↔ bytes.size ≠ 32 :=
  decode_size_error bytes

theorem to_be_bytes_size (word : Word) : (to_be_bytes word).size = 32 :=
  (Int256Codec.i256_val_to_be_bytes_spec word).1

theorem from_parts_negative_iff (hiHi : Int64) (hiLo loHi loLo : UInt64) :
    (from_parts hiHi hiLo loHi loLo).toInt < 0 ↔ hiHi.toInt < 0 := by
  rw [Int256Codec.obj_from_i256_pieces_spec]
  have : hiLo.toNat < 2^64 := hiLo.toBitVec.isLt; have : loHi.toNat < 2^64 := loHi.toBitVec.isLt
  have : loLo.toNat < 2^64 := loLo.toBitVec.isLt
  simp only [Nat.reducePow, Int.reducePow] at *; omega

theorem from_be_bytes_negative_iff {bytes : ByteArray} {word : Word}
    (decoded : from_be_bytes bytes = .ok word) :
    word.toInt < 0 ↔ 2^255 ≤ Int256Codec.bigEndianNat bytes := by
  have spec := Int256Codec.u256_val_from_be_bytes_spec bytes
  rw [show Int256Codec.u256_val_from_be_bytes bytes = .ok word from decoded,
    ite_eq_left (decode_size decoded)] at spec
  have value : word.toNat = Int256Codec.bigEndianNat bytes := Except.ok.inj spec
  have bound : Int256Codec.bigEndianNat bytes < 2^256 := value ▸ word.isLt
  rw [BitVec.toInt_eq_toNat_cond, value]; simp only [Nat.reducePow] at *; split <;> omega

theorem from_be_bytes_eq_ok {bytes : ByteArray} (h : bytes.size = 32) :
    from_be_bytes bytes = .ok (BitVec.ofNat 256 (Int256Codec.bigEndianNat bytes)) :=
  U256.from_be_bytes_eq_ok h

export SorobanLean.SDK.Math.I256
  (add sub mul div rem_euclid pow shl shr
   checked_add checked_sub checked_mul checked_pow checked_div checked_rem_euclid checked_shl checked_shr
   checked_add_spec checked_sub_spec checked_mul_spec checked_pow_spec
   checked_div_spec checked_rem_euclid_spec checked_shl_spec checked_shr_spec
   add_spec sub_spec mul_spec div_spec rem_euclid_spec pow_spec shl_spec shr_spec
   from_i32 from_i128 to_i128 from_i32_spec from_i128_spec from_i128_halves to_i128_halves
   to_i128_spec to_i128_from_i128
   add_eq_ok_iff add_eq_ok add_overflow sub_eq_ok_iff sub_eq_ok sub_overflow
   mul_eq_ok_iff mul_eq_ok mul_overflow div_eq_ok_iff div_eq_ok div_zero div_overflow
   rem_eq_ok_iff rem_eq_ok rem_zero rem_overflow pow_eq_ok
   checked_add_eq_ok checked_sub_eq_ok checked_mul_eq_ok checked_div_eq_ok checked_rem_eq_ok)

end I256

end SorobanLean.SDK.Int256
