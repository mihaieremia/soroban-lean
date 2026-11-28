import Lean
import SorobanLean.Wasm.Binary

namespace SorobanLean.Wasm.Quote

open Lean Elab Command

local instance : ToExpr ByteArray where
  toExpr bytes := mkApp (mkConst ``ByteArray.mk) (toExpr bytes.data)
  toTypeExpr := mkConst ``ByteArray

deriving instance ToExpr for Integer.BinOp
deriving instance ToExpr for Integer.RelOp
deriving instance ToExpr for Integer.UnOp
deriving instance ToExpr for ValType
deriving instance ToExpr for Value
deriving instance ToExpr for FuncType
deriving instance ToExpr for SorobanLean.Wasm.Import
deriving instance ToExpr for Numeric
deriving instance ToExpr for MemoryOp
deriving instance ToExpr for Instr
deriving instance ToExpr for Function
deriving instance ToExpr for Limits
deriving instance ToExpr for Global
deriving instance ToExpr for ExportKind
deriving instance ToExpr for Export
deriving instance ToExpr for DataSegment
deriving instance ToExpr for ElementSegment
deriving instance ToExpr for SorobanLean.Wasm.Module

private unsafe def evalBytes (bytes : Syntax) : TermElabM ByteArray := do
  let expr ← Term.elabTermEnsuringType bytes (mkConst ``ByteArray)
  Term.synthesizeSyntheticMVarsNoPostponing
  Meta.evalExpr ByteArray (mkConst ``ByteArray) (← instantiateMVars expr)

private unsafe def quoteModule (name bytes : Syntax) : CommandElabM Unit := do
  let input ← liftTermElabM (evalBytes bytes)
  let .ok decoded := Binary.decode input | throwErrorAt bytes "unable to decode Wasm"
  let name := (← getCurrNamespace) ++ name.getId
  liftTermElabM <| addDecl <| .defnDecl {
    name, levelParams := [], type := mkConst ``SorobanLean.Wasm.Module
    value := toExpr decoded, hints := .abbrev, safety := .safe
  }

/-- Propose a literal module for a proof that independently checks decoding. -/
elab "def_wasm_module " name:ident " for " bytes:term : command => do
  unsafe quoteModule name bytes

end SorobanLean.Wasm.Quote
