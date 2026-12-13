import SorobanLean.SDK.ScalarCodec

namespace ScalarCodecTests
open SorobanLean.SDK SorobanLean.SDK.StorageCodecs SorobanLean.Host GuestAbi Value

theorem i32_min : ValCodec.i32.decode (.i32 0x80000000) = .ok (-2147483648) := rfl
theorem i64_min : ValCodec.i64.decode (.i64 0x8000000000000000) = .ok (-9223372036854775808) := rfl
theorem i32_reject_unsigned (b : BitVec 32) : ValCodec.i32.decode (.u32 b) = .error .unexpectedType := rfl
theorem i64_reject_unsigned (b : BitVec 64) : ValCodec.i64.decode (.u64 b) = .error .unexpectedType := rfl
theorem i256_reject_unsigned (b : BitVec 256) : ValCodec.i256Bits.decode (.int256 .unsigned b) =
    .error .unexpectedType := rfl
theorem u256_reject_signed (b : BitVec 256) : ValCodec.u256Bits.decode (.int256 .signed b) =
    .error .unexpectedType := rfl
theorem signed_key_ne_unsigned (x y : BitVec 256) :
    KeyCodec.i256Bits.encode x ≠ KeyCodec.u256Bits.encode y := by
  intro h
  cases h

theorem i32_guest : ValCodec.i32.fromGuest {} (fromI32 0xffffffff) = .ok (-1) := rfl
theorem i32_reject_minor : ValCodec.i32.fromGuest {} (packFields 0 1 5) = .error .invalidValue := rfl
theorem i64_negative (f : Frame) : ValCodec.i64.fromGuest f (pack 0xffffffffffffff 7) = .ok (-1) :=
  ValCodec.i64_small f 0xffffffffffffff
theorem i256_negative (f : Frame) : ValCodec.i256Bits.fromGuest f (pack 0xffffffffffffff 13) =
    .ok (-1) := ValCodec.i256_small f 0xffffffffffffff
theorem u256_positive (f : Frame) : ValCodec.u256Bits.fromGuest f (pack 0xffffffffffffff 12) =
    .ok 0xffffffffffffff := ValCodec.u256_small f 0xffffffffffffff

theorem i256_boxed (b : BitVec 256) : ∃ w g, box {} (.int256 .signed b) = .ok (w,g) ∧
    ValCodec.i256Bits.fromGuest g w = .ok b ∧ Extends {} g :=
  ValCodec.boxed_exists ValCodec.i256Bits b {} rfl (by decide) (by decide)
theorem bytes_boxed (n : Nat) (x : BytesN n) : ∃ w g, box {} (.bytes x.bytes) = .ok (w,g) ∧
    (ValCodec.bytesN n).fromGuest g w = .ok x ∧ Extends {} g :=
  ValCodec.boxed_exists (ValCodec.bytesN n) x {} rfl (by decide) (by decide)
theorem bytes_reject_string (n : Nat) (b : ByteArray) : (ValCodec.bytesN n).decode (.string b) =
    .error .unexpectedType := rfl
theorem bytes_zero : (ValCodec.bytesN 0).decode (.bytes ByteArray.empty) =
    .ok ⟨ByteArray.empty, rfl, by decide⟩ := rfl
theorem bytes_wrong_size : (ValCodec.bytesN 1).decode (.bytes ByteArray.empty) = .error .unexpectedType := rfl
theorem bytes_const_too_large (b : ByteArray) : (ValCodec.bytesN (2^32)).decode (.bytes b) =
    .error .unexpectedType := (ValCodec.bytesN_reject_iff _ _).mpr (.inr (by decide))
theorem signed_big_endian (b : BitVec 256) : Int256.I256.from_be_bytes (ValCodec.fixed256 b).bytes =
    .ok b := (ValCodec.fixed256_roundtrip b).2.1
theorem unsigned_big_endian (b : BitVec 256) : Int256.U256.from_be_bytes (ValCodec.fixed256 b).bytes =
    .ok b := (ValCodec.fixed256_roundtrip b).2.2

end ScalarCodecTests
#assert_module_standard_axioms
