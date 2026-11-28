import SorobanLean.Host.Int256Codec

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
  constructor
  · intro rejected size
    simp [rejected, size, Except.map] at spec
  · intro size
    cases decode : Int256Codec.u256_val_from_be_bytes bytes with
    | error error => cases error; rfl
    | ok word => simp [decode, size, Except.map] at spec

private theorem decode_size {bytes : ByteArray} {word : Word}
    (decoded : Int256Codec.u256_val_from_be_bytes bytes = .ok word) : bytes.size = 32 := by
  by_cases size : bytes.size = 32
  · exact size
  · have rejected := (decode_size_error bytes).mpr size
    rw [decoded] at rejected
    contradiction

private theorem decode_equals_word_iff (bytes : ByteArray) (word : Word) :
    Int256Codec.u256_val_from_be_bytes bytes = .ok word ↔
      bytes = Int256Codec.u256_val_to_be_bytes word := by
  constructor
  · intro decoded
    have roundtrip := Int256Codec.u256_be_bytes_roundtrip_of_size bytes (decode_size decoded)
    rw [decoded] at roundtrip
    exact (Except.ok.inj roundtrip).symm
  · rintro rfl
    exact Int256Codec.u256_be_bytes_roundtrip word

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
  have hiLoBound : hiLo.toNat < 2^64 := hiLo.toBitVec.isLt
  have loHiBound : loHi.toNat < 2^64 := loHi.toBitVec.isLt
  have loLoBound : loLo.toNat < 2^64 := loLo.toBitVec.isLt
  simp only [Nat.reducePow, Int.reducePow] at *
  omega

theorem from_be_bytes_negative_iff {bytes : ByteArray} {word : Word}
    (decoded : from_be_bytes bytes = .ok word) :
    word.toInt < 0 ↔ 2^255 ≤ Int256Codec.bigEndianNat bytes := by
  have unsigned : Int256Codec.u256_val_from_be_bytes bytes = .ok word := decoded
  have spec := Int256Codec.u256_val_from_be_bytes_spec bytes
  rw [unsigned, ite_eq_left (decode_size unsigned)] at spec
  have value : word.toNat = Int256Codec.bigEndianNat bytes := Except.ok.inj spec
  have bound : Int256Codec.bigEndianNat bytes < 2^256 := value ▸ word.isLt
  rw [BitVec.toInt_eq_toNat_cond, value]
  simp only [Nat.reducePow] at *
  split <;> omega

end I256

end SorobanLean.SDK.Int256
