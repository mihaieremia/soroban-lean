import Abi
import SorobanLean.Host.Value
import SorobanLean.SDK.ScalarCodec
import SorobanLean.ProofAudit
import SorobanLean.Host.LedgerImport
namespace AbiCheck
open Aeneas Aeneas.Std srbl_abi
open SorobanLean.Host.Value
open soroban_env_common.val

theorem packed_u (x : U32) : pack_u32 x = .ok ⟨fromU32 x.bv⟩ := by
  simp only [UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq, UScalar.bv_or,
    pack_u32, soroban_env_common.num.Val.from_u32, Val.from_major_minor_and_tag,
    Val.from_body_and_tag, Val.get_payload, soroban_env_common.num.U32Val.to_val, lift,
    HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, MINOR_BITS,
    TAG_BITS, UScalar.eq_equiv_bv_eq]
  change (((x.bv.setWidth 64 <<< 24) ||| 0#64) <<< 8) ||| 4#64 = _
  rw [fromU32, packFields_shift_or]
  simp [SorobanLean.Host.Value.Tag.u32Val]

theorem get_major (x : U64) : Val.get_major x = .ok ⟨major x.bv⟩ := by
  simp only [UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq,
    Val.get_major, Val.get_body, HShiftRight.hShiftRight, UScalar.shiftRight_UScalar,
    UScalar.shiftRight, MINOR_BITS, TAG_BITS, UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [major, body, hi, show 24+i < 56 by omega, ← Nat.add_assoc]

theorem mask : TAG_MASK = .ok 255#u64 := by
  simp only [TAG_MASK, TAG_BITS, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar,
    UScalar.shiftLeft, UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT,
    ite_true, bind_ok]
  rfl

theorem get_tag (x : U64) : Val.get_tag_u8 x = .ok ⟨rawTag x.bv⟩ := by
  rw [Val.get_tag_u8, mask]
  simp only [bind_ok, lift, Result.ok.injEq, UScalar.eq_equiv_bv_eq, UScalar.cast_bv_eq,
    UScalar.bv_and, UScalarTy.U8_numBits_eq]
  change ((x.bv : BitVec 64) &&& 255#64).setWidth 8 = _
  simp [rawTag, BitVec.extractLsb', BitVec.setWidth_and]
  exact BitVec.and_allOnes

theorem packed_i (x : I32) : pack_i32 x = .ok ⟨fromI32 x.bv⟩ := by
  simp only [UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq, UScalar.bv_or,
    pack_i32, soroban_env_common.num.Val.from_i32, Val.from_major_minor_and_tag,
    Val.from_body_and_tag, Val.get_payload, soroban_env_common.num.I32Val.to_val, lift,
    HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, MINOR_BITS,
    TAG_BITS, UScalar.eq_equiv_bv_eq, IScalar.hcast_bv_eq]
  have h : x.bv.signExtend 32 = x.bv := BitVec.signExtend_eq _
  rw [h]
  change (((x.bv.setWidth 64 <<< 24) ||| 0#64) <<< 8) ||| 5#64 = _
  rw [fromI32, packFields_shift_or]
  simp [SorobanLean.Host.Value.Tag.i32Val]

theorem packed_bool (x : Bool) : pack_bool x = .ok ⟨fromBool x⟩ := by
  cases x <;> simp only [pack_bool, Val.from_bool, Val.from_body_and_tag, Val.get_payload,
    BoolVal.to_val, lift, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
    TAG_BITS, UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT,
    ite_true, bind_ok, Bool.false_eq_true, ite_false] <;> rfl

theorem packed_void : pack_void = .ok ⟨fromVoid⟩ := by
  simp only [pack_void, Val.from_void, Val.from_body_and_tag, Val.get_payload, Void.to_val,
    lift, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, TAG_BITS,
    UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true, bind_ok]
  rfl

theorem is_void_iff (x : U64) : is_void x = .ok (decide (x.bv = fromVoid)) := by
  have v : Val.VOID = .ok ⟨fromVoid⟩ := by
    rw [Val.VOID, Val.from_void]
    simp only [Val.from_body_and_tag, lift, HShiftLeft.hShiftLeft,
      UScalar.shiftLeft_UScalar, UScalar.shiftLeft, TAG_BITS, UScalar.ofNatCore_val_eq,
      UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true, bind_ok]
    rfl
  simp only [is_void, Val.from_payload, Val.is_void, v, Val.shallow_eq, bind_ok, UScalar.eq_equiv_bv_eq]

theorem matches_tag (x : U64) (t : soroban_env_common.val.Tag) :
    Val.has_tag x t = .ok (decide (rawTag x.bv = (read_discriminant t).bv)) := by
  simp only [Val.has_tag, get_tag, bind_ok, lift, UScalar.eq_equiv_bv_eq, UScalar.cast_bv_eq,
    UScalarTy.U8_numBits_eq, BitVec.setWidth_eq]

def conversion {α β} (cast : α → β) (o : Option α) : core.result.Result β Unit :=
  match o with
  | none => .Err ()
  | some v => .Ok (cast v)

theorem unpacked_u (x : U64) :
    unpack_u32 x = .ok (conversion (fun bits => (⟨bits⟩ : U32)) (tryU32 x.bv)) := by
  simp only [unpack_u32, Val.from_payload, U32.Insts.CoreConvertTryFromValConversionError.try_from,
    U32.Insts.Soroban_env_commonValValConvertConversionError.try_convert,
    U32.Insts.Soroban_env_commonValValConvertConversionError.is_val_type,
    U32.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val,
    get_major, matches_tag, bind_ok, decide_eq_true_eq, tryU32,
    show (read_discriminant Tag.U32Val).bv = SorobanLean.Host.Value.Tag.u32Val by rfl]
  split <;> simp only [bind_ok, conversion]

theorem unpacked_i (x : U64) :
    unpack_i32 x = .ok (conversion (fun bits => (⟨bits⟩ : I32)) (tryI32 x.bv)) := by
  simp only [unpack_i32, Val.from_payload, I32.Insts.CoreConvertTryFromValConversionError.try_from,
    I32.Insts.Soroban_env_commonValValConvertConversionError.try_convert,
    I32.Insts.Soroban_env_commonValValConvertConversionError.is_val_type,
    I32.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val,
    get_major, matches_tag, bind_ok, decide_eq_true_eq, tryI32,
    show (read_discriminant Tag.I32Val).bv = SorobanLean.Host.Value.Tag.i32Val by rfl]
  split <;> simp only [bind_ok, conversion]; rfl

theorem unpacked_bool (x : U64) :
    unpack_bool x = .ok (conversion id (tryBool x.bv)) := by
  simp only [unpack_bool, Val.from_payload, Bool.Insts.CoreConvertTryFromValConversionError.try_from,
    Bool.Insts.Soroban_env_commonValValConvertConversionError.try_convert,
    matches_tag, bind_ok, decide_eq_true_eq, tryBool,
    show (read_discriminant Tag.True).bv = SorobanLean.Host.Value.Tag.trueVal by rfl,
    show (read_discriminant Tag.False).bv = SorobanLean.Host.Value.Tag.falseVal by rfl]
  split
  · simp only [bind_ok, conversion]; rfl
  · split <;> simp only [bind_ok, conversion]; rfl

open SorobanLean.Host.GuestAbi SorobanLean.SDK.StorageCodecs

theorem sdk_u32 (f : Frame) (x : U32) (w : U64) (h : pack_u32 x = .ok w) :
    ValCodec.u32.fromGuest f w.bv = .ok (UInt32.ofBitVec x.bv) ∧
    unpack_u32 w = .ok (.Ok x) := by
  rw [packed_u] at h
  rw [Result.ok.injEq] at h
  subst w
  refine ⟨(ValCodec.guest_roundtrip ValCodec.u32 (UInt32.ofBitVec x.bv) (f := f) rfl).1, ?_⟩
  rw [unpacked_u, tryU32_fromU32]
  rfl

theorem sdk_i32 (f : Frame) (x : I32) (w : U64) (h : pack_i32 x = .ok w) :
    ValCodec.i32.fromGuest f w.bv = .ok (Int32.ofBitVec x.bv) ∧
    unpack_i32 w = .ok (.Ok x) := by
  rw [packed_i] at h
  rw [Result.ok.injEq] at h
  subst w
  refine ⟨(ValCodec.guest_roundtrip ValCodec.i32 (Int32.ofBitVec x.bv) (f := f) rfl).1, ?_⟩
  rw [unpacked_i, tryI32_fromI32]
  rfl

theorem sdk_bool (f : Frame) (x : Bool) (w : U64) (h : pack_bool x = .ok w) :
    ValCodec.bool.fromGuest f w.bv = .ok x ∧ unpack_bool w = .ok (.Ok x) := by
  rw [packed_bool] at h
  rw [Result.ok.injEq] at h
  subst w
  refine ⟨(ValCodec.guest_roundtrip ValCodec.bool x (f := f) rfl).1, ?_⟩
  rw [unpacked_bool, tryBool_fromBool]
  rfl

theorem sdk_void (f : Frame) (w : U64) (h : pack_void = .ok w) :
    ValCodec.unit.fromGuest f w.bv = .ok () ∧ is_void w = .ok true := by
  rw [packed_void] at h
  rw [Result.ok.injEq] at h
  subst w
  refine ⟨(ValCodec.guest_roundtrip ValCodec.unit () (f := f) rfl).1, ?_⟩
  rw [is_void_iff]
  simp

open SorobanLean.Host

/-- The modeled x.8 result agrees with the extracted packer and decoder for
any ledger snapshot, given ordinary metering and a successful deadline. -/
theorem deadline_word (ctx : LedgerContext.Info) (rates : Meter.Schedule) (fuel : UInt64)
    (s : Budget.State) (bits : BitVec 32)
    (fits : Meter.Fits s ((Meter.maxLiveUntil ctx).trace rates fuel))
    (ok : LedgerContext.checkedLiveUntilLedger ctx.sequence ctx.maxEntryTtl = some bits) :
    ∃ word : U64, pack_u32 ⟨bits⟩ = .ok word ∧
      (LedgerImport.invoke ctx rates fuel s).1 = .ok word.bv ∧
      unpack_u32 word = .ok (.Ok ⟨bits⟩) ∧
      SorobanLean.SDK.Ledger.max_live_until_ledger (some ctx) = .ok (UInt32.ofBitVec bits) := by
  have success := (LedgerImport.success_iff ctx rates fuel s bits).mpr ⟨fits, ok⟩
  refine ⟨⟨fromU32 bits⟩, packed_u ⟨bits⟩, success, ?_, ?_⟩
  · rw [unpacked_u, tryU32_fromU32]
    rfl
  · obtain ⟨v, h, read, _⟩ := LedgerImport.sdk_success ctx rates fuel s _ success
    rw [tryU32_fromU32] at h
    cases Option.some.inj h
    exact read

end AbiCheck
#assert_module_standard_axioms
#emit_soroban_theorem_type AbiCheck.packed_u
#emit_soroban_theorem_type AbiCheck.get_major
#emit_soroban_theorem_type AbiCheck.mask
#emit_soroban_theorem_type AbiCheck.get_tag
#emit_soroban_theorem_type AbiCheck.packed_i
#emit_soroban_theorem_type AbiCheck.packed_bool
#emit_soroban_theorem_type AbiCheck.packed_void
#emit_soroban_theorem_type AbiCheck.is_void_iff
#emit_soroban_theorem_type AbiCheck.matches_tag
#emit_soroban_theorem_type AbiCheck.unpacked_u
#emit_soroban_theorem_type AbiCheck.unpacked_i
#emit_soroban_theorem_type AbiCheck.unpacked_bool
#emit_soroban_theorem_type AbiCheck.sdk_u32
#emit_soroban_theorem_type AbiCheck.sdk_i32
#emit_soroban_theorem_type AbiCheck.sdk_bool
#emit_soroban_theorem_type AbiCheck.sdk_void
#emit_soroban_theorem_type AbiCheck.deadline_word
