import Object
import SorobanLean.Host.Value
import SorobanLean.ProofAudit

namespace ObjectCodec
open Aeneas Aeneas.Std srbl_object_codec
open SorobanLean.Host.Value soroban_env_common.val soroban_env_common.object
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

theorem get_major (x : U64) : Val.get_major x = .ok ⟨major x.bv⟩ := by
  simp only [UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq,
    Val.get_major, Val.get_body, HShiftRight.hShiftRight, UScalar.shiftRight_UScalar,
    UScalar.shiftRight, MINOR_BITS, TAG_BITS, UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [major, body, hi, show 24+i < 56 by omega, ← Nat.add_assoc]


theorem get_handle (x : U64) : Object.get_handle x = .ok ⟨major x.bv⟩ := by
  rw [Object.get_handle, Object.as_val, bind_ok, get_major]

theorem is_object (x : U64) : Val.is_object x = .ok (rawTag x.bv).isObject := by
  rw [Val.is_object, get_tag, bind_ok, Tag.u8_is_object,
    show 63#u8 + 0#u8 = Result.ok 63#u8 by rfl, bind_ok, lift, bind_ok]
  split <;> simp only [Tag.isObject, Result.ok.injEq]
  · rw [show 80#u8 + 0#u8 = Result.ok 80#u8 by rfl, bind_ok, lift, bind_ok]
    rename_i h
    change 63 < (rawTag x.bv).toNat at h
    rw [Result.ok.injEq, decide_eq_decide, and_iff_right h]
    rfl
  · rename_i h
    change ¬63 < (rawTag x.bv).toNat at h
    simp [h]

theorem try_from (x : U64) :
    Object.Insts.CoreConvertTryFromValConversionError.try_from x =
    .ok (if (rawTag x.bv).isObject then .Ok x else .Err ()) := by
  simp only [Object.Insts.CoreConvertTryFromValConversionError.try_from,
    Object.Insts.Soroban_env_commonValValConvertConversionError.try_convert,
    Object.Insts.Soroban_env_commonValValConvertConversionError.is_val_type,
    Object.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val,
    is_object, bind_ok]
  split <;> simp [*]

theorem correct (x : U64) : handle x =
    .ok (if (rawTag x.bv).isObject then some ⟨major x.bv⟩ else none) := by
  rw [handle, Val.from_payload, bind_ok, try_from, bind_ok]
  cases (rawTag x.bv).isObject <;> simp [get_handle]

end ObjectCodec
#assert_module_standard_axioms
#emit_soroban_theorem_type ObjectCodec.get_handle
#emit_soroban_theorem_type ObjectCodec.is_object
#emit_soroban_theorem_type ObjectCodec.try_from
#emit_soroban_theorem_type ObjectCodec.correct
