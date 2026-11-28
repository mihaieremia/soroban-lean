import NativeWasmi.Dispatch

namespace NativeWasmi.Comparison

open Aeneas.Std (Result U64)
open SorobanLean.Wasm

private def binaryKernel :
    (width : ValType) → Integer.RelOp → BitVec (Operands.bits width) →
      BitVec (Operands.bits width) → Result U64
  | .i32, .eq, lhs, rhs => Code.proof_i32_eq ⟨lhs⟩ ⟨rhs⟩
  | .i32, .ne, lhs, rhs => Code.proof_i32_ne ⟨lhs⟩ ⟨rhs⟩
  | .i32, .ltS, lhs, rhs => Code.proof_i32_lt_s ⟨lhs⟩ ⟨rhs⟩
  | .i32, .ltU, lhs, rhs => Code.proof_i32_lt_u ⟨lhs⟩ ⟨rhs⟩
  | .i32, .leS, lhs, rhs => Code.proof_i32_le_s ⟨lhs⟩ ⟨rhs⟩
  | .i32, .leU, lhs, rhs => Code.proof_i32_le_u ⟨lhs⟩ ⟨rhs⟩
  | .i32, .gtS, lhs, rhs => Code.proof_i32_gt_s ⟨lhs⟩ ⟨rhs⟩
  | .i32, .gtU, lhs, rhs => Code.proof_i32_gt_u ⟨lhs⟩ ⟨rhs⟩
  | .i32, .geS, lhs, rhs => Code.proof_i32_ge_s ⟨lhs⟩ ⟨rhs⟩
  | .i32, .geU, lhs, rhs => Code.proof_i32_ge_u ⟨lhs⟩ ⟨rhs⟩
  | .i64, .eq, lhs, rhs => Code.proof_i64_eq ⟨lhs⟩ ⟨rhs⟩
  | .i64, .ne, lhs, rhs => Code.proof_i64_ne ⟨lhs⟩ ⟨rhs⟩
  | .i64, .ltS, lhs, rhs => Code.proof_i64_lt_s ⟨lhs⟩ ⟨rhs⟩
  | .i64, .ltU, lhs, rhs => Code.proof_i64_lt_u ⟨lhs⟩ ⟨rhs⟩
  | .i64, .leS, lhs, rhs => Code.proof_i64_le_s ⟨lhs⟩ ⟨rhs⟩
  | .i64, .leU, lhs, rhs => Code.proof_i64_le_u ⟨lhs⟩ ⟨rhs⟩
  | .i64, .gtS, lhs, rhs => Code.proof_i64_gt_s ⟨lhs⟩ ⟨rhs⟩
  | .i64, .gtU, lhs, rhs => Code.proof_i64_gt_u ⟨lhs⟩ ⟨rhs⟩
  | .i64, .geS, lhs, rhs => Code.proof_i64_ge_s ⟨lhs⟩ ⟨rhs⟩
  | .i64, .geU, lhs, rhs => Code.proof_i64_ge_u ⟨lhs⟩ ⟨rhs⟩

private theorem binaryKernel_eq (width : ValType) (op : Integer.RelOp)
    (lhs rhs : BitVec (Operands.bits width)) :
    binaryKernel width op lhs rhs = .ok ⟨(Integer.evalRel op lhs rhs).zeroExtend 64⟩ := by
  cases width <;> cases op <;> simp only [binaryKernel,
    Bridge.i32_eq, Bridge.i32_ne, Bridge.i32_ltS, Bridge.i32_ltU, Bridge.i32_leS,
    Bridge.i32_leU, Bridge.i32_gtS, Bridge.i32_gtU, Bridge.i32_geS, Bridge.i32_geU,
    Bridge.i64_eq, Bridge.i64_ne, Bridge.i64_ltS, Bridge.i64_ltU, Bridge.i64_leS,
    Bridge.i64_leU, Bridge.i64_gtS, Bridge.i64_gtU, Bridge.i64_geS, Bridge.i64_geU]

private def zeroKernel : (width : ValType) → BitVec (Operands.bits width) → Result U64
  | .i32, value => Code.proof_i32_eqz ⟨value⟩
  | .i64, value => Code.proof_i64_eqz ⟨value⟩

private theorem zeroKernel_eq (width : ValType) (value : BitVec (Operands.bits width)) :
    zeroKernel width value = .ok ⟨(Integer.evalEqz value).zeroExtend 64⟩ := by
  cases width <;> simp only [zeroKernel, Bridge.i32_eqz, Bridge.i64_eqz]

def evalNativeRel (width : ValType) (op : Integer.RelOp) (stack : Dispatch.Stack) :
    Option Dispatch.EvalResult :=
  Dispatch.evalTop2 stack fun lhs rhs =>
    Dispatch.encodeArithmetic (·.bv)
      (binaryKernel width op (Dispatch.decodeWord width lhs) (Dispatch.decodeWord width rhs))

/-- Wasmi's unary comparison overwrites the live top slot. -/
def evalNativeEqz (width : ValType) (stack : Dispatch.Stack) : Option Dispatch.Stack := do
  let value :: tail := stack.live | none
  match (zeroKernel width (Dispatch.decodeWord width value)).match with
  | .ok result => some { stack with live := result.bv :: tail }
  | _ => none

/-- The two-operand visitor pops the right operand, overwrites the left
slot, and produces the same i32 result as the Wasm instruction. -/
theorem relation_step (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (width : ValType) (op : Integer.RelOp) (lhs rhs : BitVec 64)
    (live spare : List (BitVec 64)) (tail : List Value) (rest : List Instr) :
    let left := Dispatch.decodeWord width lhs
    let right := Dispatch.decodeWord width rhs
    let result := Integer.evalRel op left right
    evalNativeRel width op ⟨rhs :: lhs :: live, spare⟩ =
      some (.ok ⟨result.zeroExtend 64 :: live, rhs :: spare⟩) ∧
    VM.step m host limits { state with frame := { state.frame with
      code := .numeric (.rel width op) :: rest
      stack := Operands.pack width right :: Operands.pack width left :: tail } } =
      .next { state with frame := { state.frame with code := rest, stack := .i32 result :: tail } } := by
  dsimp
  constructor
  · simp only [evalNativeRel, Dispatch.evalTop2, Dispatch.Stack.pop,
      binaryKernel_eq, Dispatch.encodeArithmetic]
    rfl
  · exact VM.numeric_step m host limits state _ _ _ rest (Operands.relation_step width op _ _ tail)

/-- The unary visitor preserves stack height and returns a Wasm i32
even when the tested operand uses the full i64 width. -/
theorem eqz_step (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (width : ValType) (word : BitVec 64)
    (live spare : List (BitVec 64)) (tail : List Value) (rest : List Instr) :
    let value := Dispatch.decodeWord width word
    let result := Integer.evalEqz value
    evalNativeEqz width ⟨word :: live, spare⟩ = some ⟨result.zeroExtend 64 :: live, spare⟩ ∧
    VM.step m host limits { state with frame := { state.frame with
      code := .numeric (.eqz width) :: rest, stack := Operands.pack width value :: tail } } =
      .next { state with frame := { state.frame with code := rest, stack := .i32 result :: tail } } := by
  dsimp
  constructor
  · simp only [evalNativeEqz, zeroKernel_eq]
    rfl
  · exact VM.numeric_step m host limits state _ _ _ rest (Operands.eqz_step width _ tail)

end NativeWasmi.Comparison
