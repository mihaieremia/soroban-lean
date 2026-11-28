import Lean

namespace SorobanLean.Wasm.Eval

/-! Efficient kernel-checked reduction of literal byte arrays during `cbv`.
The simprocs propose the result directly from the literal syntax. The kernel checks each
reflexivity proof against Lean's ByteArray operation. -/

open Lean Meta Sym
open Lean.Meta.Tactic.Cbv

private def byteLitElems? (expr : Expr) : Option (Array Expr) := do
  let_expr ByteArray.mk data := expr | none
  let_expr Array.mk _ list := data | none
  getListLitElems list

cbv_simproc cbv_eval literalByteGet (@GetElem.getElem ByteArray Nat _ _ _ _ _ _) := fun expr => do
  let_expr GetElem.getElem _ _ _ _ instanceName bytes index _ := expr | return .rfl
  unless instanceName.isConstOf ``ByteArray.instGetElemNatUInt8LtSize do return .rfl
  let some data := byteLitElems? bytes | return .rfl
  let some index := Sym.getNatValue? index | return .rfl
  let some result := data[index]? | return .rfl
  return .step result (← Sym.mkEqRefl result)

cbv_simproc cbv_eval literalByteSize (ByteArray.size _) := fun expr => do
  let some data := byteLitElems? expr.appArg! | return .rfl
  let result ← Sym.share <| mkNatLit data.size
  return .step result (← Sym.mkEqRefl result)

cbv_simproc cbv_eval literalByteExtract (ByteArray.extract _ _ _) := fun expr => do
  let_expr ByteArray.extract bytes start stop := expr | return .rfl
  let some data := byteLitElems? bytes | return .rfl
  let some start := Sym.getNatValue? start | return .rfl
  let some stop := Sym.getNatValue? stop | return .rfl
  let byteType := mkConst ``UInt8
  let list := (data.extract start stop).foldr
    (fun byte tail => mkApp3 (mkConst ``List.cons [.zero]) byteType byte tail)
    (mkApp (mkConst ``List.nil [.zero]) byteType)
  let result ← Sym.shareCommon <| mkApp (mkConst ``ByteArray.mk)
    (mkApp2 (mkConst ``Array.mk [.zero]) byteType list)
  return .step result (← Sym.mkEqRefl result)

end SorobanLean.Wasm.Eval
