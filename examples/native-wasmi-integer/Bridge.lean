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

end NativeWasmi.Bridge
