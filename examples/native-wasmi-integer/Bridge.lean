import NativeWasmi.Code.Funs
import SorobanLean.Wasm.Integer

namespace NativeWasmi.Bridge

open Aeneas.Std
open SorobanLean.Wasm.Integer

/-- Read a Wasm result as the corresponding native result. Successful values
use the same bits, while each Wasm trap selects its own Wasmi variant. -/
private def encodeResult (encode : BitVec w → α) :
    Except Trap (BitVec w) → Result (core.result.Result α Code.trap.TrapCode)
  | .ok bits => .ok (.Ok (encode bits))
  | .error .integerDivisionByZero => .ok (.Err .IntegerDivisionByZero)
  | .error .integerOverflow => .ok (.Err .IntegerOverflow)

private def encodeArithmetic (encode : BitVec w → α) : Except Trap (BitVec w) → Result α
  | .ok bits => .ok (encode bits)
  | .error _ => .fail .panic

private theorem unsignedValZero {ty : UScalarTy} (y : UScalar ty) :
    y.val = 0 ↔ y.bv = 0#ty.numBits := by
  exact BitVec.toNat_inj (y := 0#ty.numBits)

private theorem signedValZero {ty : IScalarTy} (y : IScalar ty) :
    y.val = 0 ↔ y.bv = 0#ty.numBits := by
  change y.bv.toInt = (0 : Int) ↔ _
  simpa only [BitVec.toInt_zero] using (BitVec.toInt_inj (x := y.bv) (y := 0#ty.numBits))

private theorem unsignedZero {ty : UScalarTy} (y : UScalar ty) :
    y = (⟨0⟩ : UScalar ty) ↔ y.bv = 0#ty.numBits := by
  cases y
  simp

private theorem signedZero {ty : IScalarTy} (y : IScalar ty) :
    y = (⟨0⟩ : IScalar ty) ↔ y.bv = 0#ty.numBits := by
  cases y
  simp

theorem i32_add (x y : I32) :
    Code.I32.Insts.Wasmi_coreValueArithmeticOpsI32.add x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .add x.bv y.bv) := by
  rfl

theorem i32_sub (x y : I32) :
    Code.I32.Insts.Wasmi_coreValueArithmeticOpsI32.sub x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .sub x.bv y.bv) := by
  rfl

theorem i32_mul (x y : I32) :
    Code.I32.Insts.Wasmi_coreValueArithmeticOpsI32.mul x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .mul x.bv y.bv) := by
  rfl

theorem i32_divU (x y : U32) :
    Code.U32.Insts.Wasmi_coreValueIntegerU32.div x y =
      encodeResult (fun bits => ⟨bits⟩) (evalBin .divU x.bv y.bv) := by
  have zero : y = 0#u32 ↔ y.bv = 0#32 := unsignedZero y
  by_cases divisorZero : y.bv = 0#32 <;>
    simp [Code.U32.Insts.Wasmi_coreValueIntegerU32.div, evalBin, encodeResult,
      zero, divisorZero, core.num.U32.overflowing_div, UScalar.overflowing_div,
      bind_ok]

theorem i32_remU (x y : U32) :
    Code.U32.Insts.Wasmi_coreValueIntegerU32.rem x y =
      encodeResult (fun bits => ⟨bits⟩) (evalBin .remU x.bv y.bv) := by
  have zero : y = 0#u32 ↔ y.bv = 0#32 := unsignedZero y
  by_cases divisorZero : y.bv = 0#32 <;>
    simp [Code.U32.Insts.Wasmi_coreValueIntegerU32.rem, evalBin, encodeResult,
      zero, divisorZero, core.num.U32.wrapping_rem, UScalar.rem, unsignedValZero,
      bind_ok]

theorem i32_divS (x y : I32) :
    Code.I32.Insts.Wasmi_coreValueIntegerI32.div x y =
      encodeResult (fun bits => ⟨bits⟩) (evalBin .divS x.bv y.bv) := by
  have zero : y = 0#i32 ↔ y.bv = 0#32 := signedZero y
  by_cases divisorZero : y.bv = 0#32 <;>
    simp [Code.I32.Insts.Wasmi_coreValueIntegerI32.div, evalBin, encodeResult,
      zero, divisorZero, core.num.I32.overflowing_div, IScalar.overflowing_div, signedValZero,
      bind_ok, BitVec.sdivOverflow_eq]
  split <;> simp_all

theorem i32_remS (x y : I32) :
    Code.I32.Insts.Wasmi_coreValueIntegerI32.rem x y =
      encodeResult (fun bits => ⟨bits⟩) (evalBin .remS x.bv y.bv) := by
  have zero : y = 0#i32 ↔ y.bv = 0#32 := signedZero y
  by_cases divisorZero : y.bv = 0#32 <;>
    simp [Code.I32.Insts.Wasmi_coreValueIntegerI32.rem, evalBin, encodeResult,
      zero, divisorZero, core.num.I32.wrapping_rem, IScalar.rem, signedValZero,
      bind_ok]

theorem i64_add (x y : I64) :
    Code.I64.Insts.Wasmi_coreValueArithmeticOpsI64.add x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .add x.bv y.bv) := by
  rfl

theorem i64_sub (x y : I64) :
    Code.I64.Insts.Wasmi_coreValueArithmeticOpsI64.sub x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .sub x.bv y.bv) := by
  rfl

theorem i64_mul (x y : I64) :
    Code.I64.Insts.Wasmi_coreValueArithmeticOpsI64.mul x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .mul x.bv y.bv) := by
  rfl

theorem i64_divU (x y : U64) :
    Code.U64.Insts.Wasmi_coreValueIntegerU64.div x y =
      encodeResult (fun bits => ⟨bits⟩) (evalBin .divU x.bv y.bv) := by
  have zero : y = 0#u64 ↔ y.bv = 0#64 := unsignedZero y
  by_cases divisorZero : y.bv = 0#64 <;>
    simp [Code.U64.Insts.Wasmi_coreValueIntegerU64.div, evalBin, encodeResult,
      zero, divisorZero, core.num.U64.overflowing_div, UScalar.overflowing_div,
      bind_ok]

theorem i64_remU (x y : U64) :
    Code.U64.Insts.Wasmi_coreValueIntegerU64.rem x y =
      encodeResult (fun bits => ⟨bits⟩) (evalBin .remU x.bv y.bv) := by
  have zero : y = 0#u64 ↔ y.bv = 0#64 := unsignedZero y
  by_cases divisorZero : y.bv = 0#64 <;>
    simp [Code.U64.Insts.Wasmi_coreValueIntegerU64.rem, evalBin, encodeResult,
      zero, divisorZero, core.num.U64.wrapping_rem, UScalar.rem, unsignedValZero,
      bind_ok]

theorem i64_divS (x y : I64) :
    Code.I64.Insts.Wasmi_coreValueIntegerI64.div x y =
      encodeResult (fun bits => ⟨bits⟩) (evalBin .divS x.bv y.bv) := by
  have zero : y = 0#i64 ↔ y.bv = 0#64 := signedZero y
  by_cases divisorZero : y.bv = 0#64 <;>
    simp [Code.I64.Insts.Wasmi_coreValueIntegerI64.div, evalBin, encodeResult,
      zero, divisorZero, core.num.I64.overflowing_div, IScalar.overflowing_div, signedValZero,
      bind_ok, BitVec.sdivOverflow_eq]
  split <;> simp_all

theorem i64_remS (x y : I64) :
    Code.I64.Insts.Wasmi_coreValueIntegerI64.rem x y =
      encodeResult (fun bits => ⟨bits⟩) (evalBin .remS x.bv y.bv) := by
  have zero : y = 0#i64 ↔ y.bv = 0#64 := signedZero y
  by_cases divisorZero : y.bv = 0#64 <;>
    simp [Code.I64.Insts.Wasmi_coreValueIntegerI64.rem, evalBin, encodeResult,
      zero, divisorZero, core.num.I64.wrapping_rem, IScalar.rem, signedValZero,
      bind_ok]

private theorem maskedCount {w : Nat} (rhs : BitVec w) (n : Nat)
    (fits : 2 ^ n - 1 < 2 ^ w) :
    (rhs &&& BitVec.ofNat w (2 ^ n - 1)).toNat = rhs.toNat % 2 ^ n := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.and_two_pow_sub_one_eq_mod]

private theorem maskedSignedCount {ty : IScalarTy} (rhs mask : IScalar ty)
    (count : (rhs.bv &&& mask.bv).toNat = shiftAmount rhs.bv)
    (width : 0 < ty.numBits ∧ 2 * ty.numBits ≤ 2 ^ ty.numBits) :
    0 ≤ (rhs &&& mask).val ∧ (rhs &&& mask).toNat = shiftAmount rhs.bv := by
  have bounded : shiftAmount rhs.bv < ty.numBits := Nat.mod_lt _ width.1
  have small : 2 * (rhs.bv &&& mask.bv).toNat < 2 ^ ty.numBits := by
    rw [count]
    omega
  change 0 ≤ (rhs.bv &&& mask.bv).toInt ∧
    (rhs.bv &&& mask.bv).toInt.toNat = shiftAmount rhs.bv
  rw [BitVec.toInt_eq_toNat_of_lt small, count]
  simp

private theorem rotationCount64 (rhs : BitVec 64) :
    (rhs.signExtend 32).toNat % 64 = rhs.toNat % 64 := by
  rw [BitVec.signExtend_eq_setWidth_of_le _ (by decide), BitVec.toNat_setWidth]
  exact Nat.mod_mod_of_dvd _ (by decide)

theorem i32_and (x y : I32) :
    Code.proof_i32_and x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .and x.bv y.bv) := by
  rfl

theorem i32_or (x y : I32) :
    Code.proof_i32_or x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .or x.bv y.bv) := by
  rfl

theorem i32_xor (x y : I32) :
    Code.proof_i32_xor x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .xor x.bv y.bv) := by
  rfl

theorem i32_shl (x y : I32) :
    Code.proof_i32_shl x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .shl x.bv y.bv) := by
  have count := maskedSignedCount y 31#i32 (maskedCount y.bv 5 (by decide)) (by decide)
  have bounded : shiftAmount y.bv < IScalarTy.I32.numBits := Nat.mod_lt _ (by decide)
  simp only [Code.proof_i32_shl, lift, bind_ok, evalBin, encodeArithmetic,
    HShiftLeft.hShiftLeft, IScalar.shiftLeft_IScalar, IScalar.shiftLeft,
    count.1, count.2, ite_true, ite_eq_left bounded]

theorem i32_shrS (x y : I32) :
    Code.proof_i32_shr_s x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .shrS x.bv y.bv) := by
  have count := maskedSignedCount y 31#i32 (maskedCount y.bv 5 (by decide)) (by decide)
  have bounded : shiftAmount y.bv < IScalarTy.I32.numBits := Nat.mod_lt _ (by decide)
  simp only [Code.proof_i32_shr_s, lift, bind_ok, evalBin, encodeArithmetic,
    HShiftRight.hShiftRight, IScalar.shiftRight_IScalar, IScalar.shiftRight,
    count.1, count.2, ite_true, ite_eq_left bounded]

theorem i32_shrU (x y : U32) :
    Code.proof_i32_shr_u x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .shrU x.bv y.bv) := by
  have count : (y &&& 31#u32).val = shiftAmount y.bv :=
    maskedCount y.bv 5 (by decide)
  have bounded : shiftAmount y.bv < UScalarTy.U32.numBits := Nat.mod_lt _ (by decide)
  simp only [Code.proof_i32_shr_u, lift, bind_ok, evalBin, encodeArithmetic,
    HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight,
    count, ite_eq_left bounded]

theorem i32_rotl (x y : I32) :
    Code.I32.Insts.Wasmi_coreValueIntegerI32.rotl x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .rotl x.bv y.bv) := by
  simp only [Code.I32.Insts.Wasmi_coreValueIntegerI32.rotl, lift, bind_ok,
    core.num.I32.rotate_left, IScalar.rotate_left, UScalar.val, IScalar.hcast_bv_eq,
    evalBin, encodeArithmetic]
  rw [show y.bv.signExtend UScalarTy.U32.numBits = y.bv from BitVec.signExtend_eq y.bv]

theorem i32_rotr (x y : I32) :
    Code.I32.Insts.Wasmi_coreValueIntegerI32.rotr x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .rotr x.bv y.bv) := by
  simp only [Code.I32.Insts.Wasmi_coreValueIntegerI32.rotr, lift, bind_ok,
    core.num.I32.rotate_right, IScalar.rotate_right, UScalar.val, IScalar.hcast_bv_eq,
    evalBin, encodeArithmetic]
  rw [show y.bv.signExtend UScalarTy.U32.numBits = y.bv from BitVec.signExtend_eq y.bv]

theorem i64_and (x y : I64) :
    Code.proof_i64_and x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .and x.bv y.bv) := by
  rfl

theorem i64_or (x y : I64) :
    Code.proof_i64_or x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .or x.bv y.bv) := by
  rfl

theorem i64_xor (x y : I64) :
    Code.proof_i64_xor x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .xor x.bv y.bv) := by
  rfl

theorem i64_shl (x y : I64) :
    Code.proof_i64_shl x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .shl x.bv y.bv) := by
  have count := maskedSignedCount y 63#i64 (maskedCount y.bv 6 (by decide)) (by decide)
  have bounded : shiftAmount y.bv < IScalarTy.I64.numBits := Nat.mod_lt _ (by decide)
  simp only [Code.proof_i64_shl, lift, bind_ok, evalBin, encodeArithmetic,
    HShiftLeft.hShiftLeft, IScalar.shiftLeft_IScalar, IScalar.shiftLeft,
    count.1, count.2, ite_true, ite_eq_left bounded]

theorem i64_shrS (x y : I64) :
    Code.proof_i64_shr_s x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .shrS x.bv y.bv) := by
  have count := maskedSignedCount y 63#i64 (maskedCount y.bv 6 (by decide)) (by decide)
  have bounded : shiftAmount y.bv < IScalarTy.I64.numBits := Nat.mod_lt _ (by decide)
  simp only [Code.proof_i64_shr_s, lift, bind_ok, evalBin, encodeArithmetic,
    HShiftRight.hShiftRight, IScalar.shiftRight_IScalar, IScalar.shiftRight,
    count.1, count.2, ite_true, ite_eq_left bounded]

theorem i64_shrU (x y : U64) :
    Code.proof_i64_shr_u x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .shrU x.bv y.bv) := by
  have count : (y &&& 63#u64).val = shiftAmount y.bv :=
    maskedCount y.bv 6 (by decide)
  have bounded : shiftAmount y.bv < UScalarTy.U64.numBits := Nat.mod_lt _ (by decide)
  simp only [Code.proof_i64_shr_u, lift, bind_ok, evalBin, encodeArithmetic,
    HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight,
    count, ite_eq_left bounded]

theorem i64_rotl (x y : I64) :
    Code.I64.Insts.Wasmi_coreValueIntegerI64.rotl x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .rotl x.bv y.bv) := by
  simp only [Code.I64.Insts.Wasmi_coreValueIntegerI64.rotl, lift, bind_ok,
    core.num.I64.rotate_left, IScalar.rotate_left, UScalar.val, IScalar.hcast_bv_eq,
    evalBin, encodeArithmetic]
  have count : (y.bv.signExtend UScalarTy.U32.numBits).toNat % 64 =
      y.bv.toNat % 64 := rotationCount64 y.bv
  rw [← BitVec.rotateLeft_mod_eq_rotateLeft (x := x.bv)
    (r := (y.bv.signExtend UScalarTy.U32.numBits).toNat), count,
    BitVec.rotateLeft_mod_eq_rotateLeft (x := x.bv) (r := y.bv.toNat)]

theorem i64_rotr (x y : I64) :
    Code.I64.Insts.Wasmi_coreValueIntegerI64.rotr x y =
      encodeArithmetic (fun bits => ⟨bits⟩) (evalBin .rotr x.bv y.bv) := by
  simp only [Code.I64.Insts.Wasmi_coreValueIntegerI64.rotr, lift, bind_ok,
    core.num.I64.rotate_right, IScalar.rotate_right, UScalar.val, IScalar.hcast_bv_eq,
    evalBin, encodeArithmetic]
  have count : (y.bv.signExtend UScalarTy.U32.numBits).toNat % 64 =
      y.bv.toNat % 64 := rotationCount64 y.bv
  rw [← BitVec.rotateRight_mod_eq_rotateRight (x := x.bv)
    (r := (y.bv.signExtend UScalarTy.U32.numBits).toNat), count,
    BitVec.rotateRight_mod_eq_rotateRight (x := x.bv) (r := y.bv.toNat)]

private theorem comparisonWord (value : Bool) :
    UScalar.cast_fromBool .U64 value =
      ⟨((BitVec.ofBool value).setWidth 32).zeroExtend 64⟩ := by
  cases value <;> rfl

private theorem signedCompareEq {ty : IScalarTy} (x y : IScalar ty) :
    decide (x = y) = (x.bv == y.bv) := by
  by_cases equal : x = y
  · subst y
    simp
  · have bitsDifferent : x.bv ≠ y.bv := fun same => equal ((IScalar.eq_equiv_bv_eq x y).mpr same)
    simp [equal, bitsDifferent]

theorem i32_eq (x y : I32) :
    Code.proof_i32_eq x y =
      .ok ⟨(evalRel .eq x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_eq, comparisonWord, evalRel, signedCompareEq]

theorem i32_ne (x y : I32) :
    Code.proof_i32_ne x y =
      .ok ⟨(evalRel .ne x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_ne, comparisonWord, evalRel]
  rfl

theorem i32_ltS (x y : I32) :
    Code.proof_i32_lt_s x y =
      .ok ⟨(evalRel .ltS x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_lt_s, comparisonWord, evalRel]
  rfl

theorem i32_ltU (x y : U32) :
    Code.proof_i32_lt_u x y =
      .ok ⟨(evalRel .ltU x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_lt_u, comparisonWord, evalRel]
  rfl

theorem i32_leS (x y : I32) :
    Code.proof_i32_le_s x y =
      .ok ⟨(evalRel .leS x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_le_s, comparisonWord, evalRel]
  rfl

theorem i32_leU (x y : U32) :
    Code.proof_i32_le_u x y =
      .ok ⟨(evalRel .leU x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_le_u, comparisonWord, evalRel]
  rfl

theorem i32_gtS (x y : I32) :
    Code.proof_i32_gt_s x y =
      .ok ⟨(evalRel .gtS x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_gt_s, comparisonWord, evalRel]
  rfl

theorem i32_gtU (x y : U32) :
    Code.proof_i32_gt_u x y =
      .ok ⟨(evalRel .gtU x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_gt_u, comparisonWord, evalRel]
  rfl

theorem i32_geS (x y : I32) :
    Code.proof_i32_ge_s x y =
      .ok ⟨(evalRel .geS x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_ge_s, comparisonWord, evalRel]
  rfl

theorem i32_geU (x y : U32) :
    Code.proof_i32_ge_u x y =
      .ok ⟨(evalRel .geU x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_ge_u, comparisonWord, evalRel]
  rfl

theorem i32_eqz (x : I32) :
    Code.proof_i32_eqz x = .ok ⟨(evalEqz x.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i32_eqz, comparisonWord, evalEqz, signedCompareEq]
  rfl

theorem i64_eq (x y : I64) :
    Code.proof_i64_eq x y =
      .ok ⟨(evalRel .eq x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_eq, comparisonWord, evalRel, signedCompareEq]

theorem i64_ne (x y : I64) :
    Code.proof_i64_ne x y =
      .ok ⟨(evalRel .ne x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_ne, comparisonWord, evalRel]
  rfl

theorem i64_ltS (x y : I64) :
    Code.proof_i64_lt_s x y =
      .ok ⟨(evalRel .ltS x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_lt_s, comparisonWord, evalRel]
  rfl

theorem i64_ltU (x y : U64) :
    Code.proof_i64_lt_u x y =
      .ok ⟨(evalRel .ltU x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_lt_u, comparisonWord, evalRel]
  rfl

theorem i64_leS (x y : I64) :
    Code.proof_i64_le_s x y =
      .ok ⟨(evalRel .leS x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_le_s, comparisonWord, evalRel]
  rfl

theorem i64_leU (x y : U64) :
    Code.proof_i64_le_u x y =
      .ok ⟨(evalRel .leU x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_le_u, comparisonWord, evalRel]
  rfl

theorem i64_gtS (x y : I64) :
    Code.proof_i64_gt_s x y =
      .ok ⟨(evalRel .gtS x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_gt_s, comparisonWord, evalRel]
  rfl

theorem i64_gtU (x y : U64) :
    Code.proof_i64_gt_u x y =
      .ok ⟨(evalRel .gtU x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_gt_u, comparisonWord, evalRel]
  rfl

theorem i64_geS (x y : I64) :
    Code.proof_i64_ge_s x y =
      .ok ⟨(evalRel .geS x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_ge_s, comparisonWord, evalRel]
  rfl

theorem i64_geU (x y : U64) :
    Code.proof_i64_ge_u x y =
      .ok ⟨(evalRel .geU x.bv y.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_ge_u, comparisonWord, evalRel]
  rfl

theorem i64_eqz (x : I64) :
    Code.proof_i64_eqz x = .ok ⟨(evalEqz x.bv).zeroExtend 64⟩ := by
  simp only [Code.proof_i64_eqz, comparisonWord, evalEqz, signedCompareEq]
  rfl

private theorem clzBound (value : BitVec w) : value.clz.toNat ≤ w := by
  simpa only [BitVec.le_def, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt Nat.lt_two_pow_self] using BitVec.clz_le (x := value)

private theorem leadingZeros_eq (value : BitVec w) (nonempty : 0 < w) :
    Aeneas.Std.BitVec.leadingZeros value = value.clz.toNat := by
  by_cases zero : value = 0
  · rw [Aeneas.Std.BitVec.leadingZeros, ite_eq_left zero, BitVec.clz_eq_iff_eq_zero.mpr zero]
    simp [Nat.mod_eq_of_lt Nat.lt_two_pow_self]
  · have count : value.clz.toNat < w := by
      simpa only [BitVec.lt_def, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt Nat.lt_two_pow_self] using BitVec.clz_lt_iff_ne_zero.mpr zero
    have upper := BitVec.toNat_lt_two_pow_sub_clz (x := value)
    rw [show w - value.clz.toNat = w - 1 - value.clz.toNat + 1 by omega] at upper
    have index := Nat.log_eq_of_pow_le_of_lt_pow
      (BitVec.two_pow_sub_clz_le_toNat_of_ne_zero nonempty zero) upper
    rw [Aeneas.Std.BitVec.leadingZeros, ite_eq_right zero, index]
    omega

private theorem countCast {ty : IScalarTy} (value : BitVec ty.numBits)
    (fits : value.toNat < 2 ^ 32) :
    UScalar.hcast ty (⟨value.toNat⟩ : U32) = ⟨value⟩ := by
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  change (BitVec.ofNat 32 value.toNat).setWidth ty.numBits = value
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, BitVec.toNat_mod_cancel]

theorem i32_clz (x : I32) :
    Code.I32.Insts.Wasmi_coreValueIntegerI32.leading_zeros x = .ok ⟨evalUn .clz x.bv⟩ := by
  simp only [Code.I32.Insts.Wasmi_coreValueIntegerI32.leading_zeros, core.num.I32.leading_zeros, lift, bind_ok, evalUn,
    leadingZeros_eq x.bv (by decide)]
  rw [countCast (ty := .I32) x.bv.clz (Nat.lt_of_le_of_lt (clzBound x.bv) (by decide))]

theorem i32_ctz (x : I32) :
    Code.I32.Insts.Wasmi_coreValueIntegerI32.trailing_zeros x = .ok ⟨evalUn .ctz x.bv⟩ := by
  simp only [Code.I32.Insts.Wasmi_coreValueIntegerI32.trailing_zeros, core.num.I32.trailing_zeros, bind_ok, evalUn]
  rw [countCast (ty := .I32) x.bv.ctz (Nat.lt_of_le_of_lt (clzBound x.bv.reverse) (by decide))]

theorem i32_popcnt (x : I32) :
    Code.I32.Insts.Wasmi_coreValueIntegerI32.count_ones x = .ok ⟨evalUn .popcnt x.bv⟩ := by
  simp only [Code.I32.Insts.Wasmi_coreValueIntegerI32.count_ones, core.num.I32.count_ones, bind_ok, evalUn]
  rw [countCast (ty := .I32) x.bv.cpop (Nat.lt_of_le_of_lt (BitVec.toNat_cpop_le x.bv) (by decide))]

theorem i64_clz (x : I64) :
    Code.I64.Insts.Wasmi_coreValueIntegerI64.leading_zeros x = .ok ⟨evalUn .clz x.bv⟩ := by
  simp only [Code.I64.Insts.Wasmi_coreValueIntegerI64.leading_zeros, core.num.I64.leading_zeros, lift, bind_ok, evalUn,
    leadingZeros_eq x.bv (by decide)]
  rw [countCast (ty := .I64) x.bv.clz (Nat.lt_of_le_of_lt (clzBound x.bv) (by decide))]

theorem i64_ctz (x : I64) :
    Code.I64.Insts.Wasmi_coreValueIntegerI64.trailing_zeros x = .ok ⟨evalUn .ctz x.bv⟩ := by
  simp only [Code.I64.Insts.Wasmi_coreValueIntegerI64.trailing_zeros, core.num.I64.trailing_zeros, bind_ok, evalUn]
  rw [countCast (ty := .I64) x.bv.ctz (Nat.lt_of_le_of_lt (clzBound x.bv.reverse) (by decide))]

theorem i64_popcnt (x : I64) :
    Code.I64.Insts.Wasmi_coreValueIntegerI64.count_ones x = .ok ⟨evalUn .popcnt x.bv⟩ := by
  simp only [Code.I64.Insts.Wasmi_coreValueIntegerI64.count_ones, core.num.I64.count_ones, bind_ok, evalUn]
  rw [countCast (ty := .I64) x.bv.cpop (Nat.lt_of_le_of_lt (BitVec.toNat_cpop_le x.bv) (by decide))]

private theorem narrowSignedCast {source : IScalarTy} (value : IScalar source) (target : IScalarTy)
    (fits : target.numBits ≤ source.numBits) :
    IScalar.cast target value = ⟨value.bv.setWidth target.numBits⟩ := by
  apply (IScalar.eq_equiv_bv_eq _ _).mpr
  rw [IScalar.cast_bv_eq]
  exact BitVec.signExtend_eq_setWidth_of_le _ fits

private theorem extendLowSignedCast {ty : IScalarTy} (value : IScalar ty) (low : IScalarTy)
    (fits : low.numBits ≤ ty.numBits) :
    IScalar.cast ty (IScalar.cast low value) = ⟨signExtendLow low.numBits value.bv⟩ := by
  rw [narrowSignedCast value low fits]
  rfl

theorem i32_wrap_i64 (value : I64) :
    Code.I64.Insts.Wasmi_coreValueWrapIntoI32.wrap_into value = .ok ⟨wrapI64 value.bv⟩ := by
  exact congrArg Result.ok (narrowSignedCast value .I32 (by decide))

theorem i64_extend_i32_s (value : I32) :
    Code.I32.Insts.Wasmi_coreValueExtendIntoI64.extend_into value =
      .ok ⟨extendI32S value.bv⟩ := by
  rfl

theorem i64_extend_i32_u (value : U32) :
    Code.U32.Insts.Wasmi_coreValueExtendIntoI64.extend_into value =
      .ok ⟨extendI32U value.bv⟩ := by
  rfl

theorem i32_extend8_s (value : I32) :
    Code.I32.Insts.Wasmi_coreValueSignExtendFromI8.sign_extend_from value =
      .ok ⟨signExtendLow 8 value.bv⟩ := by
  simp only [Code.I32.Insts.Wasmi_coreValueSignExtendFromI8.sign_extend_from, lift, bind_ok]
  exact congrArg Result.ok (extendLowSignedCast value .I8 (by decide))

theorem i32_extend16_s (value : I32) :
    Code.I32.Insts.Wasmi_coreValueSignExtendFromI16.sign_extend_from value =
      .ok ⟨signExtendLow 16 value.bv⟩ := by
  simp only [Code.I32.Insts.Wasmi_coreValueSignExtendFromI16.sign_extend_from, lift, bind_ok]
  exact congrArg Result.ok (extendLowSignedCast value .I16 (by decide))

theorem i64_extend8_s (value : I64) :
    Code.I64.Insts.Wasmi_coreValueSignExtendFromI8.sign_extend_from value =
      .ok ⟨signExtendLow 8 value.bv⟩ := by
  simp only [Code.I64.Insts.Wasmi_coreValueSignExtendFromI8.sign_extend_from, lift, bind_ok]
  exact congrArg Result.ok (extendLowSignedCast value .I8 (by decide))

theorem i64_extend16_s (value : I64) :
    Code.I64.Insts.Wasmi_coreValueSignExtendFromI16.sign_extend_from value =
      .ok ⟨signExtendLow 16 value.bv⟩ := by
  simp only [Code.I64.Insts.Wasmi_coreValueSignExtendFromI16.sign_extend_from, lift, bind_ok]
  exact congrArg Result.ok (extendLowSignedCast value .I16 (by decide))

theorem i64_extend32_s (value : I64) :
    Code.I64.Insts.Wasmi_coreValueSignExtendFromI32.sign_extend_from value =
      .ok ⟨signExtendLow 32 value.bv⟩ := by
  simp only [Code.I64.Insts.Wasmi_coreValueSignExtendFromI32.sign_extend_from, lift, bind_ok]
  exact congrArg Result.ok (extendLowSignedCast value .I32 (by decide))

end NativeWasmi.Bridge
