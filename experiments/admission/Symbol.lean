import Admission
import SorobanLean.Host.GuestAbi
import SorobanLean.ProofAudit

namespace AdmissionSymbol
open Aeneas Aeneas.Std srbl_abi SorobanLean.Host
open soroban_env_common.val soroban_env_common.symbol

def check (x : Std.U64) : Result Bool := do
  let i ← Val.get_body x
  let r ← SymbolSmall.try_from_body i
  core.result.Result.is_ok r

private theorem mask : SMALL_MASK = .ok 18014398509481983#u64 := by
  have mult : 9#usize * 6#usize = Result.ok 54#usize := by
    change UScalar.mul 9#usize 6#usize = _
    simp only [UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt, UScalar.ofNatCore_val_eq,
      Nat.reduceMul, UScalar.check_bounds]
    split <;> first | rfl | scalar_tac
  simp only [SMALL_MASK, MAX_SMALL_CHARS, CODE_BITS, mult, HShiftLeft.hShiftLeft,
    UScalar.shiftLeft_UScalar, UScalar.shiftLeft, UScalar.ofNatCore_val_eq,
    UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true, bind_ok]
  rfl

private theorem bits (w : BitVec 64) :
    ((w >>> 8) &&& 18014398509481983#64 = w >>> 8) ↔ (Value.body w).toNat < 2 ^ 54 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight, Value.body]
  change (w.toNat >>> 8) &&& (2^54 - 1) = w.toNat >>> 8 ↔ (w.toNat >>> 8) % 2^56 < 2^54
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have := w.isLt
  omega

theorem correct (x : Std.U64) :
    check x = .ok (decide ((Value.body x.bv).toNat < 2 ^ 54)) := by
  simp only [check, Val.get_body, HShiftRight.hShiftRight, UScalar.shiftRight_UScalar,
    UScalar.shiftRight, TAG_BITS, UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq,
    Nat.reduceLT, ite_true, bind_ok, SymbolSmall.try_from_body, mask, lift, bne_iff_ne, ne_eq,
    UScalar.eq_equiv_bv_eq, UScalar.bv_and]
  split <;> simp only [SymbolSmall.from_body, Val.from_body_and_tag, TAG_BITS, lift,
    HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, UScalar.ofNatCore_val_eq,
    UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true, bind_ok, core.result.Result.is_ok]

  all_goals
    rename_i h
    apply congrArg Result.ok
    symm
  · exact decide_eq_false (mt (bits x.bv).mpr h)
  · exact decide_eq_true ((bits x.bv).mp (not_not.mp h))

end AdmissionSymbol
#assert_module_standard_axioms
#emit_soroban_theorem_type AdmissionSymbol.correct
