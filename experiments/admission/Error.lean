import Admission
import SorobanLean.Host.GuestAbi
import SorobanLean.ProofAudit

namespace AdmissionError
open Aeneas Aeneas.Std srbl_abi
open SorobanLean.Host SorobanLean.Host.Value
open soroban_env_common.val
open stellar_xdr.generated
open sc_error_code sc_error_type

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def check (x : Std.U64) : Result Bool := do
  let e ←
    soroban_env_common.error.Error.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val x
  let r ← sc_error.ScError.Insts.CoreConvertTryFromErrorError.try_from e
  core.result.Result.is_ok r

theorem get_major (x : U64) : Val.get_major x = .ok ⟨major x.bv⟩ := by
  simp only [UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq,
    Val.get_major, Val.get_body, HShiftRight.hShiftRight, UScalar.shiftRight_UScalar,
    UScalar.shiftRight, MINOR_BITS, TAG_BITS, UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [major, body, hi, show 24+i < 56 by omega, ← Nat.add_assoc]


theorem mask : MINOR_MASK = .ok 16777215#u64 := by
  simp only [MINOR_MASK, MINOR_BITS, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar,
    UScalar.shiftLeft, UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT,
    ite_true, bind_ok]
  rfl

theorem get_minor (x : U64) : Val.get_minor x = .ok ⟨(minor x.bv).setWidth 32⟩ := by
  simp only [UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq,
    Val.get_minor, Val.get_body, HShiftRight.hShiftRight, UScalar.shiftRight_UScalar,
    UScalar.shiftRight, mask, TAG_BITS, UScalar.eq_equiv_bv_eq, lift, UScalar.bv_and]
  change ((x.bv >>> 8) &&& 16777215#64).setWidth 32 = _
  unfold minor body
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 24
  · simp [hi, small, show i < 56 by omega]; intro; change Nat.testBit (2^24-1) i = true; rw [Nat.testBit_two_pow_sub_one]; simp [small]
  · simp [hi, small]; intro; change Nat.testBit (2^24-1) i = false; rw [Nat.testBit_two_pow_sub_one]; simp [small]

abbrev asI32 (u : UInt32) : Std.I32 := UScalar.hcast .I32 (⟨u.toBitVec⟩ : U32)

private theorem rejected (u : UInt32) (h : ¬u ≤ 9) :
    ScErrorCode.Insts.CoreConvertTryFromI32Error.try_from (asI32 u) = .ok (.Err .Invalid) ∧
    ScErrorType.Insts.CoreConvertTryFromI32Error.try_from (asI32 u) = .ok (.Err .Invalid) := by
  constructor <;> simp only [ScErrorCode.Insts.CoreConvertTryFromI32Error.try_from,
    ScErrorType.Insts.CoreConvertTryFromI32Error.try_from]
  all_goals split <;> first | rfl | (
    rename_i eq
    have e := congrArg IScalar.bv eq
    simp only [asI32, UScalar.hcast_bv_eq, IScalarTy.I32_numBits_eq, UScalarTy.U32_numBits_eq, BitVec.setWidth_eq] at e
    apply False.elim; apply h; apply UInt32.le_iff_toNat_le.mpr; change u.toBitVec.toNat ≤ 9; rw [e]; decide)

private theorem range (u : UInt32) (h : u ≤ 9) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by
  simp [← UInt32.toNat_inj, UInt32.le_iff_toNat_le] at *
  omega

private theorem small (u : UInt32) (h : u ≤ 9) :
    ∃ c, ScErrorCode.Insts.CoreConvertTryFromI32Error.try_from (asI32 u) = .ok (.Ok c) := by
  rcases range u h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

private theorem kind (u : UInt32) (h : u ≤ 9) (ne : u ≠ 0) :
    ∃ k, ScErrorType.Insts.CoreConvertTryFromI32Error.try_from (asI32 u) = .ok (.Ok k) ∧ k ≠ .Contract := by
  rcases range u h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · contradiction
  all_goals exact ⟨_,rfl,by intro he; contradiction⟩

theorem correct (x : Std.U64) : check x = .ok (GuestAbi.validError
    (Value.minor x.bv).toNat.toUInt32 (UInt32.ofBitVec (Value.major x.bv))) := by
  simp only [check, soroban_env_common.error.Error.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val,
    sc_error.ScError.Insts.CoreConvertTryFromErrorError.try_from, soroban_env_common.error.Error.as_val,
    get_minor, get_major, lift, bind_ok]
  have narrow : (minor x.bv).setWidth 32 = (minor x.bv).toNat.toUInt32.toBitVec := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.toUInt32]
  rw [narrow]
  generalize (minor x.bv).toNat.toUInt32 = u
  generalize major x.bv = b
  by_cases ok : u ≤ 9
  · by_cases contract : u = 0
    · subst u
      have hk : ScErrorType.Insts.CoreConvertTryFromI32Error.try_from (asI32 0) = .ok (.Ok .Contract) := rfl
      unfold asI32 at hk
      simp only [hk, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.is_ok]
      simp [GuestAbi.validError]
    obtain ⟨k, hk, nk⟩ := kind u ok contract
    unfold asI32 at hk
    simp only [hk, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have cond : (u == 0) = false := by simp [contract]
    by_cases good : UInt32.ofBitVec b ≤ 9
    · obtain ⟨v,hv⟩ := small _ good
      unfold asI32 at hv
      simp only [hv, GuestAbi.validError, decide_eq_true ok, cond, decide_eq_true good,
        Bool.true_and, Bool.false_or, bind_ok]
      cases k <;> first | contradiction | simp [core.result.Result.is_ok]
    · have hv := (rejected _ good).1
      unfold asI32 at hv
      simp only [hv, GuestAbi.validError, decide_eq_true ok, cond, decide_eq_false good,
        Bool.true_and, Bool.false_or, bind_ok]
      cases k <;> first | contradiction | simp [core.result.Result.is_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have hk := (rejected u ok).2
    unfold asI32 at hk
    simp only [hk, bind_ok, GuestAbi.validError, decide_eq_false ok, Bool.false_and,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.result.Result.is_ok]
    simp
end AdmissionError
#assert_module_standard_axioms
#emit_soroban_theorem_type AdmissionError.correct
