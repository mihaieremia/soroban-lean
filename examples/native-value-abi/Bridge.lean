import Mathlib.Tactic.IntervalCases
import NativeValAbi.Code.Funs
import SorobanLean.Host.ValueIntegrity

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

section Integrity

open SorobanLean.Host
open Aeneas

private theorem native_body (value : U64) :
    val.Val.get_body value = .ok ⟨(body value.bv).setWidth 64⟩ := by
  simpa only [abi_body, val.Val.from_payload, bind_ok] using body_matches value

private theorem native_minor (value : U64) :
    val.Val.get_minor value = .ok ⟨(minor value.bv).setWidth 32⟩ := by
  simpa only [abi_minor, val.Val.from_payload, bind_ok] using minor_matches value

private theorem check_body (value : U64) :
    val.Val.has_body value 0#u64 = .ok (decide (body value.bv = 0)) := by
  simp only [val.Val.has_body, native_body, bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro equal
    have bits := congrArg (fun n : U64 => n.bv.setWidth 56) equal
    simpa using bits
  · intro zero
    simp [zero]
    rfl

private theorem check_minor (value : U64) :
    val.Val.has_minor value 0#u32 = .ok (decide (minor value.bv = 0)) := by
  simp only [val.Val.has_minor, native_minor, bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro equal
    have bits := congrArg (fun n : U32 => n.bv.setWidth 24) equal
    simpa using bits
  · intro zero
    simp [zero]
    rfl

private theorem symbol_mask :
    symbol.SMALL_MASK = .ok 18014398509481983#u64 := by
  have product : (9#usize * 6#usize : Result Usize) = .ok 54#usize := by
    change UScalar.tryMk .Usize ((9#usize).val * (6#usize).val) = _
    have nine : (9#usize).val = 9 := by scalar_tac
    have six : (6#usize).val = 6 := by scalar_tac
    rw [nine, six]
    have bound : UScalar.check_bounds .Usize (9 * 6) := by
      apply decide_eq_true
      change 54 < 2 ^ System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    simp only [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_left bound, Result.ofOption]
  have shift : (1#u64 <<< 54#usize : Result U64) = .ok 18014398509481984#u64 := by
    change UScalar.shiftLeft (1#u64) (54#usize).val = _
    have count : (54#usize).val = 54 := by scalar_tac
    rw [count]
    rfl
  simp only [symbol.SMALL_MASK, symbol.MAX_SMALL_CHARS, symbol.CODE_BITS, product, shift, bind_ok]
  rfl

private theorem symbol_check (value : U64) :
    (do
      let result ← symbol.SymbolSmall.try_from_body value
      core.result.Result.is_ok result) = .ok (decide (value.val < 2^54)) := by
  have masked : (value &&& 18014398509481983#u64).val = value.val % 2^54 := by
    change (value.bv &&& (18014398509481983 : BitVec 64)).toNat = _
    rw [BitVec.toNat_and]
    change value.val &&& (2^54 - 1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have fits : (value &&& 18014398509481983#u64) = value ↔ value.val < 2^54 := by
    constructor
    · intro same
      have eq := congrArg UScalar.val same
      rw [masked] at eq
      rw [← eq]
      exact Nat.mod_lt _ (by decide)
    · intro valid
      exact UScalar.eq_of_val_eq (masked.trans (Nat.mod_eq_of_lt valid))
  simp only [symbol.SymbolSmall.try_from_body, symbol_mask, lift, bind_ok]
  by_cases valid : value.val < 2^54
  · have same := fits.mpr valid
    simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false,
      symbol.SymbolSmall.from_body, val.Val.from_body_and_tag, val.TAG_BITS, shift_left_tag,
      lift, bind_ok, core.result.Result.is_ok]
    change Aeneas.Std.bind (Result.ok (core.result.Result.Ok _ :
      core.result.Result symbol.SymbolSmall symbol.SymbolError)) core.result.Result.is_ok = _
    rw [bind_ok, decide_eq_true valid]
    rfl
  · have different := fun same => valid (fits.mp same)
    have differentBool : (value &&& 18014398509481983#u64) != value := bne_iff_ne.mpr different
    simp only [differentBool, ite_true, valid, decide_false]
    change Aeneas.Std.bind (Result.ok (core.result.Result.Err symbol.SymbolError.MalformedSmall :
      core.result.Result symbol.SymbolSmall symbol.SymbolError)) core.result.Result.is_ok = _
    rw [bind_ok]
    rfl

private theorem native_tag (tag : U8) :
    val.Tag.from_u8 tag =
      if tag.val < 15 ∨ (63 < tag.val ∧ tag.val < 80) then TagCast.fromByte tag
      else .ok .Bad := by
  have a : val.Tag.from_u8.A = .ok 15#u8 := by
    rw [val.Tag.from_u8.A, show (15#u8 + 0#u8 : Result U8) = .ok 15#u8 from rfl, bind_ok]
    rfl
  have b : val.Tag.from_u8.B = .ok 63#u8 := by rw [val.Tag.from_u8.B, lower_object_tag, bind_ok]; rfl
  have c : val.Tag.from_u8.C = .ok 80#u8 := by rw [val.Tag.from_u8.C, upper_object_tag, bind_ok]; rfl
  simp only [val.Tag.from_u8, a, b, c, bind_ok]
  change (if tag.val < 15 then core.intrinsics.transmute val.Tag tag
    else if 63 < tag.val then
      if tag.val < 80 then core.intrinsics.transmute val.Tag tag else .ok .Bad
    else .ok .Bad) = _
  have castTag : core.intrinsics.transmute val.Tag tag = TagCast.fromByte tag := by
    simp [core.intrinsics.transmute]
  by_cases small : tag.val < 15 <;> by_cases lower : 63 < tag.val <;>
    by_cases upper : tag.val < 80 <;> simp [small, lower, upper, castTag]

open stellar_xdr.generated.sc_error_code.ScErrorCode.Insts.CoreConvertTryFromI32Error
  renaming try_from → readCode

theorem xdr_code_valid (value : I32) :
    (do
      let result ← readCode value
      core.result.Result.is_ok result) = .ok (decide (0 ≤ value.val ∧ value.val < 10)) := by
  unfold readCode
  split <;> simp [core.result.Result.is_ok]
  all_goals try decide
  simp [IScalar.eq_equiv, IScalar.val, BitVec.toInt] at *
  omega

private theorem tag_byte_eq {tag : BitVec 8} {n : Nat} (bound : n < 256)
    (code : tag.toNat = n) : tag = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using code

/-- The original Rust structural check agrees on every non-error-valued ABI word. -/
theorem integrity_matches_nonerror (word : U64) (nonError : rawTag word.bv ≠ 3) :
    abi_good word = .ok (ValueIntegrity.isGood word.bv) := by
  simp only [abi_good, val.Val.from_payload, bind_ok, val.Val.is_good,
    val.Val.get_tag, raw_tag_matches, native_tag]
  let raw := rawTag word.bv
  by_cases small : raw.toNat < 15
  · interval_cases code : raw.toNat
    all_goals
      have bits := tag_byte_eq (by decide) code
      change rawTag word.bv = _ at bits
      first
      | exact (nonError bits).elim
      | simp [bits, TagCast.fromByte, TagCast.small, UScalar.val, check_body,
          check_minor, ValueIntegrity.isGood, native_body, SymbolCodec.decodeSmall,
          SymbolCodec.smallTag]
    all_goals
      refine (symbol_check (⟨(body word.bv).setWidth 64⟩ : U64)).trans ?_
      change Result.ok (decide (((body word.bv).setWidth 64).toNat < 2^54)) = _
      rw [BitVec.toNat_setWidth_of_le (by decide : 56 ≤ 64)]
      split <;> simp_all [Except.isOk, Except.toBool] <;> omega
  · by_cases objects : 63 < raw.toNat ∧ raw.toNat < 80
    · have lower := objects.1
      have upper := objects.2
      interval_cases code : raw.toNat
      all_goals
        have bits := tag_byte_eq (by decide) code
        change rawTag word.bv = _ at bits
        simp [bits, TagCast.fromByte, TagCast.objects, UScalar.val, check_minor,
          ValueIntegrity.isGood, Tag.isObject]
    · have outside : ¬ (rawTag word.bv).toNat < 15 := small
      have notObj : ¬ (63 < (rawTag word.bv).toNat ∧ (rawTag word.bv).toNat < 80) := objects
      have small14 : ¬ (rawTag word.bv).toNat = 14 := by omega
      simp [UScalar.val, ValueIntegrity.isGood, outside, notObj, Tag.isObject,
        show ¬ (rawTag word.bv).toNat < 3 by omega,
        show ¬ (rawTag word.bv).toNat = 3 by omega,
        show ¬ (rawTag word.bv).toNat < 6 by omega,
        show ¬ (rawTag word.bv).toNat < 14 by omega, small14]

open stellar_xdr.generated.sc_error_type.ScErrorType.Insts.CoreConvertTryFromI32Error
  renaming try_from → readKind
open stellar_xdr.generated.sc_error.ScError.Insts.CoreConvertTryFromErrorError
  renaming try_from → readError
open core.result.Result.Insts.CoreOpsTry renaming branch → branchResult
open core.result.Result.Insts.CoreOpsTry_traitFromResidualResult
  renaming from_residual → fromResidual

private abbrev XdrCode := stellar_xdr.generated.sc_error_code.ScErrorCode
private abbrev XdrError := stellar_xdr.generated.sc_error.ScError
private abbrev DecodeError := stellar_xdr.generated.Error

private theorem unsigned_cast_bits (value : U32) : (UScalar.hcast .I32 value).bv = value.bv := by
  rw [UScalar.hcast_bv_eq]
  change value.bv.setWidth 32 = value.bv
  simp

private theorem code_check (value : U32) (constructor : XdrCode → XdrError) :
    (do
      let output ← (do
        let decoded ← readCode (UScalar.hcast .I32 value)
        let flow ← branchResult decoded
        match flow with
        | .Continue code => .ok (core.result.Result.Ok (constructor code))
        | .Break residual => fromResidual XdrError (core.convert.FromSame DecodeError) residual)
      core.result.Result.is_ok output) = .ok (decide (value.bv.toNat < 10)) := by
  have bounds : (0 ≤ (UScalar.hcast .I32 value).val ∧ (UScalar.hcast .I32 value).val < 10)
      ↔ value.bv.toNat < 10 := by
    change (0 ≤ (UScalar.hcast .I32 value).bv.toInt ∧ (UScalar.hcast .I32 value).bv.toInt < 10) ↔ _
    rw [unsigned_cast_bits]
    change (0 ≤ value.bv.toInt ∧ value.bv.toInt < 10) ↔ _
    rw [BitVec.toInt_eq_toNat_cond]
    have := value.bv.isLt
    split <;> omega
  have validity := xdr_code_valid (UScalar.hcast .I32 value)
  change Aeneas.Std.bind (readCode (UScalar.hcast .I32 value))
    core.result.Result.is_ok = _ at validity
  simp only [bounds] at validity
  obtain ⟨decoded, read⟩ : ∃ decoded, readCode (UScalar.hcast .I32 value) = .ok decoded := by
    unfold readCode
    split <;> exact ⟨_, rfl⟩
  change Aeneas.Std.bind (Aeneas.Std.bind (readCode (UScalar.hcast .I32 value)) _) _ = _
  rw [read, bind_ok] at validity
  rw [read, bind_ok]
  cases decoded with
  | Ok code =>
    change Aeneas.Std.bind (Aeneas.Std.bind
      (branchResult (.Ok code : core.result.Result XdrCode DecodeError)) _) _ = _
    rw [branchResult, bind_ok]
    change Aeneas.Std.bind (.ok (core.result.Result.Ok (constructor code) :
      core.result.Result XdrError DecodeError)) _ = _
    rw [bind_ok]
    exact validity
  | Err error =>
    change Aeneas.Std.bind (Aeneas.Std.bind
      (branchResult (.Err error : core.result.Result XdrCode DecodeError)) _) _ = _
    rw [branchResult, bind_ok]
    change Aeneas.Std.bind (Aeneas.Std.bind (.ok error) _) _ = _
    rw [bind_ok]
    rw [bind_ok]
    exact validity

private theorem read_kind_invalid (value : I32) (invalid : ¬ (0 ≤ value.val ∧ value.val < 10)) :
    readKind value = .ok (.Err stellar_xdr.generated.Error.Invalid) := by
  unfold readKind
  split <;> first
  | rfl
  | exfalso
    apply invalid
    simp [IScalar.val, BitVec.toInt] at *

private theorem minor_cast_value (bits : BitVec 24) :
    (UScalar.hcast .I32 (⟨bits.setWidth 32⟩ : U32)).val = (bits.toNat : Int) := by
  change (UScalar.hcast .I32 (⟨bits.setWidth 32⟩ : U32)).bv.toInt = _
  rw [unsigned_cast_bits]
  change (bits.setWidth 32).toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt, BitVec.toNat_setWidth_of_le (by decide : 24 ≤ 32)]
  rw [BitVec.toNat_setWidth_of_le (by decide : 24 ≤ 32)]
  have := bits.isLt
  omega

private theorem read_error_check (word : U64) :
    (do let decoded ← readError word; core.result.Result.is_ok decoded) =
      .ok (decide ((minor word.bv).toNat < 10 ∧
        (minor word.bv = 0 ∨ (major word.bv).toNat < 10))) := by
  have minorResult : val.Val.get_minor word = .ok ⟨(minor word.bv).setWidth 32⟩ :=
    by simpa only [abi_minor, val.Val.from_payload, bind_ok] using minor_matches word
  have majorResult : val.Val.get_major word = .ok ⟨major word.bv⟩ :=
    by simpa only [abi_major, val.Val.from_payload, bind_ok] using major_matches word
  simp only [readError, error.Error.as_val, bind_ok, minorResult, majorResult, lift]
  generalize minor word.bv = kind
  have typeValue : (UScalar.hcast .I32 (⟨kind.setWidth 32⟩ : U32)).val = (kind.toNat : Int) :=
    minor_cast_value kind
  change Aeneas.Std.bind (Aeneas.Std.bind (readKind (UScalar.hcast .I32
    (⟨kind.setWidth 32⟩ : U32))) _) _ =
      Result.ok (decide (kind.toNat < 10 ∧ (kind = 0 ∨ (major word.bv).toNat < 10)))
  by_cases valid : kind.toNat < 10
  · have kindAt (n : Nat) (isN : kind.toNat = n) :
        readKind (UScalar.hcast .I32 (⟨kind.setWidth 32⟩ : U32)) =
          readKind (⟨BitVec.ofNat 32 n⟩ : I32) := by
      congr 1
      apply IScalar.eq_of_val_eq
      change (UScalar.hcast .I32 (⟨kind.setWidth 32⟩ : U32)).bv.toInt = _
      rw [unsigned_cast_bits]
      have widthBits : kind.setWidth 32 = BitVec.ofNat 32 n := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth_of_le (by decide : 24 ≤ 32), BitVec.toNat_ofNat, ← isN]
        exact (Nat.mod_eq_of_lt (by have := kind.isLt; omega)).symm
      change (kind.setWidth 32).toInt = (BitVec.ofNat 32 n).toInt
      rw [widthBits]
    have isZero : kind = 0 ↔ kind.toNat = 0 := by
      constructor
      · intro zero
        rw [zero]
        rfl
      · intro zero
        apply BitVec.eq_of_toNat_eq
        exact zero
    interval_cases code : kind.toNat
    all_goals
      rw [kindAt _ rfl]
      simp only [readKind, bind_ok, isZero]
      change Aeneas.Std.bind (Aeneas.Std.bind
        (branchResult (.Ok _ :
          core.result.Result stellar_xdr.generated.sc_error_type.ScErrorType DecodeError)) _) _ = _
      rw [branchResult, bind_ok]
    · change Aeneas.Std.bind (.ok (core.result.Result.Ok
        (stellar_xdr.generated.sc_error.ScError.Contract (⟨major word.bv⟩ : U32)) :
        core.result.Result XdrError DecodeError)) _ = _
      rw [bind_ok]
      rfl
    all_goals exact code_check _ _
  · have invalid : ¬ (0 ≤ (UScalar.hcast .I32 (⟨kind.setWidth 32⟩ : U32)).val ∧
        (UScalar.hcast .I32 (⟨kind.setWidth 32⟩ : U32)).val < 10) := by
      rw [typeValue]
      omega
    rw [read_kind_invalid _ invalid, bind_ok]
    change Aeneas.Std.bind (Aeneas.Std.bind
      (branchResult (.Err stellar_xdr.generated.Error.Invalid :
        core.result.Result stellar_xdr.generated.sc_error_type.ScErrorType DecodeError)) _) _ = _
    rw [branchResult, bind_ok]
    change Aeneas.Std.bind (Aeneas.Std.bind (.ok stellar_xdr.generated.Error.Invalid) _) _ = _
    rw [bind_ok]
    change Aeneas.Std.bind (.ok (.Err stellar_xdr.generated.Error.Invalid :
      core.result.Result XdrError DecodeError)) _ = _
    simp only [bind_ok, core.result.Result.is_ok, valid, false_and, decide_false]

private theorem model_error_validity (word : Word) (tagged : rawTag word = 3) :
    SorobanLean.Host.ValueIntegrity.isGood word = decide ((minor word).toNat < 10 ∧
      (minor word = 0 ∨ (major word).toNat < 10)) := by
  have kindBound : (minor word).toNat < UInt32.size := by
    have := (minor word).isLt
    change (minor word).toNat < 2^32
    omega
  have kindValue := UInt32.toNat_ofNat_of_lt' kindBound
  have kindZero : UInt32.ofNat (minor word).toNat = 0 ↔ minor word = 0 := by
    rw [← UInt32.toNat_inj, kindValue, ← BitVec.toNat_inj]
    rfl
  rw [SorobanLean.Host.ValueIntegrity.error_validity word tagged]
  simp only [SorobanLean.Host.GuestError.decode, tagged, true_and,
    SorobanLean.Host.GuestError.IsValid, kindValue, kindZero, UInt32.toNat_ofBitVec]
  split <;> simp_all [Except.isOk, Except.toBool]

/-- The extracted Rust structural check agrees on all 64-bit Soroban ABI words. -/
theorem integrity_matches (word : U64) :
    abi_good word = .ok (ValueIntegrity.isGood word.bv) := by
  by_cases tagged : rawTag word.bv = 3
  · rw [model_error_validity _ tagged]
    simp only [abi_good, val.Val.from_payload, bind_ok, val.Val.is_good, val.Val.get_tag,
      raw_tag_matches, native_tag]
    simp [tagged, TagCast.fromByte, TagCast.small, UScalar.val,
      error.Error.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val]
    exact read_error_check word
  · exact integrity_matches_nonerror word tagged

private theorem invalid_input_word :
    error.Error.from_type_and_code .Value .InvalidInput =
      .ok (⟨packFields 2 8 3⟩ : U64) := by
  simp only [error.Error.from_type_and_code, error.Error.from_major_minor,
    val.Val.from_major_minor_and_tag, val.Val.from_body_and_tag, val.MINOR_BITS, val.TAG_BITS,
    shift_left_minor, shift_left_tag, bind_ok, lift]
  rfl

/-- The extracted EnvBase default validates structure before dispatching objects
    and passes Value/InvalidInput unchanged into the environment's error conversion. -/
theorem default_integrity_matches {Env EnvError : Type} (inst : env.EnvBase Env EnvError)
    (self : Env) (word : U64) :
    env.EnvBase.check_val_integrity.default inst self word =
      if ValueIntegrity.isGood word.bv then
        if (rawTag word.bv).isObject then
          inst.check_obj_integrity self word
        else .ok (.Ok ())
      else Aeneas.Std.bind (inst.error_from_error_val self ⟨packFields 2 8 3⟩)
        (fun err => Result.ok (core.result.Result.Err err)) := by
  have structureValidity : val.Val.is_good word = .ok (ValueIntegrity.isGood word.bv) := by
    simpa only [abi_good, val.Val.from_payload, bind_ok] using integrity_matches word
  unfold env.EnvBase.check_val_integrity.default
  change Aeneas.Std.bind (val.Val.is_good word) _ = _
  rw [structureValidity, bind_ok]
  cases ValueIntegrity.isGood word.bv with
  | false =>
    change Aeneas.Std.bind (error.Error.from_type_and_code .Value .InvalidInput) _ = _
    rw [invalid_input_word, bind_ok]
    rfl
  | true =>
    change Aeneas.Std.bind
      (object.Object.Insts.CoreConvertTryFromValConversionError.try_from word) _ = _
    rw [object.Object.Insts.CoreConvertTryFromValConversionError.try_from, bind_ok]
    simp only [Tag.isObject, rawTag, ite_true]
    let tag := (word.bv.extractLsb' 0 8).toNat
    have tagDef : (word.bv.extractLsb' 0 8).toNat = tag := rfl
    simp only [tagDef]
    by_cases isObject : 63 < tag ∧ tag < 80 <;> simp [isObject]

end Integrity

end NativeValAbi.Bridge
