import NativeValAbi.Code.Funs
import SorobanLean.Host.Value

namespace NativeValAbi.Bridge

open Aeneas Aeneas.Std
open NativeValAbi.Code
open SorobanLean.Host.Value

private theorem signed_cast_bits (value : I32) : (IScalar.hcast .U32 value).bv = value.bv := by
  rw [IScalar.hcast_bv_eq]
  change value.bv.signExtend 32 = value.bv
  simp

private theorem shift_left_tag (word : U64) :
    word <<< 8#usize = .ok (⟨(show BitVec 64 from word.bv) <<< 8⟩ : U64) := rfl

private theorem shift_left_minor (word : U64) :
    word <<< 24#usize = .ok (⟨(show BitVec 64 from word.bv) <<< 24⟩ : U64) := rfl

private theorem shift_right_tag (word : U64) :
    word >>> 8#usize = .ok (⟨(show BitVec 64 from word.bv) >>> 8⟩ : U64) := rfl

private theorem shift_right_minor (word : U64) :
    word >>> 24#usize = .ok (⟨(show BitVec 64 from word.bv) >>> 24⟩ : U64) := rfl

private theorem shift_right_signed_tag (word : I64) :
    word >>> 8#usize = .ok (⟨(show BitVec 64 from word.bv).sshiftRight 8⟩ : I64) := rfl

private theorem tag_mask : val.TAG_MASK = Result.ok 255#u64 := by
  simp only [val.TAG_MASK, val.TAG_BITS, shift_left_tag, bind_ok]
  rfl

private theorem minor_mask : val.MINOR_MASK = Result.ok 16777215#u64 := by
  simp only [val.MINOR_MASK, val.MINOR_BITS, shift_left_minor, bind_ok]
  rfl

private theorem lower_object_tag : (63#u8 + 0#u8 : Result U8) = .ok 63#u8 := by
  rfl

private theorem upper_object_tag : (80#u8 + 0#u8 : Result U8) = .ok 80#u8 := by
  rfl

private theorem result_bits64 {left right : BitVec 64} (bits : left = right) :
    Result.ok (⟨left⟩ : U64) = Result.ok (⟨right⟩ : U64) :=
  congrArg (fun bit => Result.ok (⟨bit⟩ : U64)) bits

private theorem result_bits32 {left right : BitVec 32} (bits : left = right) :
    Result.ok (⟨left⟩ : U32) = Result.ok (⟨right⟩ : U32) :=
  congrArg (fun bit => Result.ok (⟨bit⟩ : U32)) bits

theorem encode_u32 (value : U32) :
    abi_u32 value = .ok ⟨fromU32 value.bv⟩ := by
  simp only [abi_u32, num.Val.from_u32, num.U32Val.to_val, val.Val.get_payload,
    val.Val.from_major_minor_and_tag, val.Val.from_body_and_tag, val.MINOR_BITS, val.TAG_BITS,
    shift_left_tag, shift_left_minor, bind_ok, lift]
  change Result.ok (⟨((((show BitVec 32 from value.bv).setWidth 64 <<< 24) ||| 0) <<< 8)
    ||| (4 : BitVec 64)⟩ : U64) = _
  apply result_bits64
  simp [fromU32, packFields_shift_or, Tag.u32Val, ← BitVec.shiftLeft_add]

theorem encode_i32 (value : I32) :
    abi_i32 value = .ok ⟨fromI32 value.bv⟩ := by
  simp only [abi_i32, num.Val.from_i32, num.I32Val.to_val, val.Val.get_payload,
    val.Val.from_major_minor_and_tag, val.Val.from_body_and_tag, val.MINOR_BITS, val.TAG_BITS,
    shift_left_tag, shift_left_minor, bind_ok, lift]
  change Result.ok (⟨((((show BitVec 32 from (IScalar.hcast .U32 value).bv).setWidth 64
    <<< 24) ||| 0) <<< 8) ||| (5 : BitVec 64)⟩ : U64) = _
  rw [signed_cast_bits]
  apply result_bits64
  simp [fromI32, packFields_shift_or, Tag.i32Val, ← BitVec.shiftLeft_add]

theorem encode_bool (value : Bool) :
    abi_bool value = .ok ⟨fromBool value⟩ := by
  cases value <;>
    simp only [abi_bool, val.Val.from_bool, val.Bool.to_val, val.Val.get_payload,
      val.Val.from_body_and_tag, val.TAG_BITS, shift_left_tag, Bool.false_eq_true, ite_false,
      ite_true, bind_ok, lift] <;> rfl

theorem encode_void :
    abi_void = .ok ⟨fromVoid⟩ := by
  simp only [abi_void, val.Val.from_void, val.Void.to_val, val.Val.get_payload,
    val.Val.from_body_and_tag, val.TAG_BITS, shift_left_tag, bind_ok, lift]
  rfl

theorem major_matches (value : U64) :
    abi_major value = .ok ⟨major value.bv⟩ := by
  simp only [abi_major, val.Val.from_payload, val.Val.get_major, val.Val.get_body,
    val.TAG_BITS, val.MINOR_BITS, shift_right_tag, shift_right_minor, bind_ok]
  change Result.ok (⟨((value.bv >>> 8) >>> 24).setWidth 32⟩ : U32) = _
  apply result_bits32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have insideBody : 24 + i < 56 := by omega
  simp only [major, body, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, insideBody, decide_true, Bool.true_and]

theorem minor_matches (value : U64) :
    abi_minor value = .ok ⟨(minor value.bv).setWidth 32⟩ := by
  simp only [abi_minor, val.Val.from_payload, val.Val.get_minor, val.Val.get_body,
    val.TAG_BITS, minor_mask, shift_right_tag, bind_ok, lift]
  change Result.ok (⟨((value.bv >>> 8) &&& 16777215).setWidth 32⟩ : U32) = _
  apply result_bits32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (16777215 : BitVec 64).getLsbD i = decide (i < 24) := by
    change (BitVec.ofNat 64 (2^24 - 1)).getLsbD i = _
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, show i < 64 by omega,
      decide_true, Bool.true_and]
  simp only [minor, body, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', Nat.zero_add, hi,
    show i < 56 by omega, decide_true, Bool.true_and, mask, Bool.and_comm]

theorem body_matches (value : U64) :
    abi_body value = .ok ⟨(body value.bv).setWidth 64⟩ := by
  simp only [abi_body, val.Val.from_payload, val.Val.get_body, val.TAG_BITS, shift_right_tag, bind_ok]
  change Result.ok (⟨value.bv >>> 8⟩ : U64) = _
  apply result_bits64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases supported : i < 56
  · simp only [body, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', supported, hi, decide_true, Bool.true_and]
  · simp only [body, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', supported, decide_false,
      BitVec.getLsbD_of_ge value.bv (8 + i) (show 64 ≤ 8 + i by omega), Bool.and_false]

theorem signed_body_matches (value : U64) :
    (do let output ← abi_signed_body value; pure output.val) = Result.ok (signedBody value.bv) := by
  simp only [abi_signed_body, val.Val.from_payload, val.Val.get_signed_body, val.TAG_BITS, shift_right_signed_tag, bind_ok, lift]
  change Result.ok ((((UScalar.hcast .I64 value).bv).sshiftRight 8).toInt) = _
  rw [signedBody_shift]
  rw [UScalar.hcast_bv_eq]
  rfl

theorem raw_tag_matches (value : U64) :
    val.Val.get_tag_u8 value = .ok ⟨rawTag value.bv⟩ := by
  simp only [val.Val.get_tag_u8, tag_mask, bind_ok, lift]
  change Result.ok (⟨(value.bv &&& 255).setWidth 8⟩ : U8) = _
  apply congrArg (fun bit => Result.ok (⟨bit⟩ : U8))
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (255 : BitVec 64).getLsbD i = true := by
    change (BitVec.ofNat 64 (2^8 - 1)).getLsbD i = true
    simp only [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, hi, show i < 64 by omega,
      decide_true, Bool.true_and]
  simp only [rawTag, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb',
    Nat.zero_add, hi, decide_true, Bool.true_and, mask, Bool.and_true]

theorem object_tag_matches (value : U64) :
    abi_is_object value = .ok (Tag.isObject (rawTag value.bv)) := by
  simp only [abi_is_object, val.Val.from_payload, val.Val.is_object, raw_tag_matches, bind_ok,
    val.Tag.u8_is_object, lower_object_tag, upper_object_tag, lift]
  change (if 63 < (rawTag value.bv).toNat then Result.ok (decide ((rawTag value.bv).toNat < 80))
    else Result.ok false) = _
  by_cases lower : 63 < (rawTag value.bv).toNat <;> simp [Tag.isObject, lower]

theorem u32_tag_matches (value : U64) :
    abi_has_u32_tag value = .ok (rawTag value.bv == Tag.u32Val) := by
  simp only [abi_has_u32_tag, val.Val.from_payload, val.Val.has_tag, raw_tag_matches, bind_ok, lift]
  change Result.ok (decide ((⟨rawTag value.bv⟩ : U8) = ⟨Tag.u32Val⟩)) = _
  exact congrArg Result.ok (by apply Bool.eq_iff_iff.mpr; simp)

theorem i32_tag_matches (value : U64) :
    abi_has_i32_tag value = .ok (rawTag value.bv == Tag.i32Val) := by
  simp only [abi_has_i32_tag, val.Val.from_payload, val.Val.has_tag, raw_tag_matches, bind_ok, lift]
  change Result.ok (decide ((⟨rawTag value.bv⟩ : U8) = ⟨Tag.i32Val⟩)) = _
  exact congrArg Result.ok (by apply Bool.eq_iff_iff.mpr; simp)

private theorem word_eq (left right : U64) :
    decide (left = right) = (left.bv == right.bv) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  cases left
  cases right
  exact ⟨fun h => congrArg UScalar.bv h, fun h => by cases h; rfl⟩

theorem true_matches (value : U64) :
    abi_is_true value = .ok (value.bv == fromBool true) := by
  simp only [abi_is_true, val.Val.from_payload, val.Val.is_true, val.Val.TRUE, val.Val.from_bool,
    val.Val.shallow_eq, val.Val.from_body_and_tag, val.TAG_BITS, shift_left_tag, ite_true,
    bind_ok, lift]
  exact congrArg Result.ok (word_eq value ⟨fromBool true⟩)

theorem false_matches (value : U64) :
    abi_is_false value = .ok (value.bv == fromBool false) := by
  simp only [abi_is_false, val.Val.from_payload, val.Val.is_false, val.Val.FALSE, val.Val.from_bool,
    val.Val.shallow_eq, val.Val.from_body_and_tag, val.TAG_BITS, shift_left_tag,
    Bool.false_eq_true, ite_false, bind_ok, lift]
  exact congrArg Result.ok (word_eq value ⟨fromBool false⟩)

theorem void_matches (value : U64) :
    abi_is_void value = .ok (value.bv == fromVoid) := by
  simp only [abi_is_void, val.Val.from_payload, val.Val.is_void, val.Val.VOID, val.Val.from_void,
    val.Val.shallow_eq, val.Val.from_body_and_tag, val.TAG_BITS, shift_left_tag, bind_ok, lift]
  exact congrArg Result.ok (word_eq value ⟨fromVoid⟩)

end NativeValAbi.Bridge
