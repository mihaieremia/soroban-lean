import Admission
import SorobanLean.Host.GuestAbi
import SorobanLean.ProofAudit
namespace Adm
open Aeneas Aeneas.Std srbl_abi
open SorobanLean.Host.Value soroban_env_common.val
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

theorem minor_mask : MINOR_MASK = .ok 16777215#u64 := by
  simp only [MINOR_MASK, MINOR_BITS, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar,
    UScalar.shiftLeft, UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT,
    ite_true, bind_ok]
  rfl

theorem minor_zero (x : U64) :
    Val.has_minor x 0#u32 = .ok (decide (minor x.bv = 0)) := by
  simp only [Val.has_minor, Val.get_minor, minor_mask, Val.get_body, TAG_BITS, HShiftRight.hShiftRight,
    UScalar.shiftRight_UScalar, UScalar.shiftRight, UScalar.ofNatCore_val_eq,
    UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq, Nat.reduceLT, ite_true, bind_ok, lift,
    Result.ok.injEq, UScalar.eq_equiv_bv_eq, UScalar.cast_bv_eq, UScalar.bv_and, decide_eq_decide]
  change (((x.bv : BitVec 64) >>> 8) &&& 16777215#64).setWidth 32 = 0 ↔ _
  have h : (((x.bv : BitVec 64) >>> 8) &&& 16777215#64).setWidth 32 =
      (minor x.bv).setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have maskbit : (16777215#32)[i] = decide (i < 24) := by
      have m : ∀ j : Fin 32, (16777215#32)[j.val]'j.isLt = decide (j.val < 24) := by decide
      exact m ⟨i,hi⟩
    simp [minor, body, hi, maskbit]
    by_cases h : i < 24 <;> simp [h, show i < 56 by omega]
  rw [h, ← BitVec.toNat_inj, ← BitVec.toNat_inj (x := minor x.bv)]
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  rfl

theorem body_zero (x : U64) : Val.has_body x 0#u64 = .ok (decide (body x.bv = 0)) := by
  simp only [Val.has_body, Val.get_body, TAG_BITS, HShiftRight.hShiftRight,
    UScalar.shiftRight_UScalar, UScalar.shiftRight, UScalar.ofNatCore_val_eq,
    UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true, bind_ok,
    Result.ok.injEq, UScalar.eq_equiv_bv_eq, decide_eq_decide]
  change ((x.bv : BitVec 64) >>> 8) = 0 ↔ _
  have h : ((x.bv : BitVec 64) >>> 8) = (body x.bv).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [body, hi]
    intro bit
    by_contra h
    rw [BitVec.getLsbD_of_ge _ _ (by omega)] at bit
    contradiction
  rw [h, ← BitVec.toNat_inj, ← BitVec.toNat_inj (x := body x.bv)]
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  rfl

end Adm
#assert_module_standard_axioms
#emit_soroban_theorem_type Adm.minor_zero
#emit_soroban_theorem_type Adm.body_zero
