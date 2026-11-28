import SorobanLean.Host.ContractTtl
import SorobanLean.Host.GuestObjects
import SorobanLean.Host.GuestStorage

namespace SorobanLean.Host.GuestContractTtl

open SorobanLean.Wasm
abbrev Word := GuestObjects.Word

inductive Operation where
  | current | addressed | instance | code | limited
  deriving DecidableEq

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "l", "8" => some .current
  | "l", "9" => some .addressed
  | "l", "c" => some .instance
  | "l", "d" => some .code
  | "l", "g" => some .limited
  | _, _ => none

private def Operation.arity : Operation → Nat
  | .current => 2
  | .limited => 5
  | _ => 3

private def Operation.minProtocol : Operation → Option UInt32
  | .current | .addressed => none
  | .limited => some 26
  | _ => some 21

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  if let some minimum := op.minProtocol then
    let version ← (SorobanMeta.check wasm).mapError fun error =>
      .hostError error.scError.1 error.scError.2
    if version.protocol < minimum then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate op.arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

def readContractId (objects : GuestObjects.Table) (wire : Word) : Except Trap ContractTtl.Hash := do
  let .contractAddress id ← GuestObjects.readAddress objects wire | throw (.hostError 4 2)
  return id

def readScope (wire : Word) : Except Trap ContractTtl.Scope :=
  match ContractTtl.decodeScope wire with
  | some scope => .ok scope
  | none => .error GuestObjects.invalidValue

def errorTrap : ContractTtl.Error → Trap
  | .storage cause => GuestStorage.errorTrap cause
  | .unexpectedHashSize => .hostError 4 9

private def execute (ctx : ContractTtl.Context) (time : Storage.LedgerTime)
    (current : ContractTtl.Hash) (objects : GuestObjects.Table) (state : ContractTtl.State) :
    Operation → List Wasm.Value → Except Trap ContractTtl.State
  | .current, [.i64 threshold, .i64 target] => do
    (ContractTtl.extendBoth ctx state time current (← GuestStorage.decodeU32 threshold)
      (← GuestStorage.decodeU32 target)).mapError errorTrap
  | .addressed, [.i64 address, .i64 threshold, .i64 target] => do
    (ContractTtl.extendBoth ctx state time (← readContractId objects address)
      (← GuestStorage.decodeU32 threshold) (← GuestStorage.decodeU32 target)).mapError errorTrap
  | .instance, [.i64 address, .i64 threshold, .i64 target] => do
    (ContractTtl.extendInstance ctx state time (← readContractId objects address)
      (← GuestStorage.decodeU32 threshold) (← GuestStorage.decodeU32 target)).mapError errorTrap
  | .code, [.i64 address, .i64 threshold, .i64 target] => do
    (ContractTtl.extendCode ctx state time (← readContractId objects address)
      (← GuestStorage.decodeU32 threshold) (← GuestStorage.decodeU32 target)).mapError errorTrap
  | .limited, [.i64 address, .i64 scope, .i64 target, .i64 minimum, .i64 maximum] => do
    -- The dispatch layer validates the U32 arguments and enum before the address lookup.
    let scope ← readScope scope
    let target ← GuestStorage.decodeU32 target
    let minimum ← GuestStorage.decodeU32 minimum
    let maximum ← GuestStorage.decodeU32 maximum
    let id ← readContractId objects address
    (ContractTtl.extendV2 ctx state time id scope target minimum maximum).mapError errorTrap
  | _, _ => .error .typeMismatch

def invoke (ctx : ContractTtl.Context) (time : Storage.LedgerTime)
    (current : ContractTtl.Hash) (objects : GuestObjects.Table) : VM.Host ContractTtl.State :=
  fun imported args memory state =>
    let result : Except Trap ContractTtl.State := match operation imported with
      | none => .error Trap.unsupportedImport
      | some op => execute ctx time current objects state op args.toList
    match result with
    | .error trap => { result := .error trap, memory, state }
    | .ok next => { result := .ok (some (.i64 Value.fromVoid)), memory, state := next }

theorem current_wire (ctx : ContractTtl.Context) (time : Storage.LedgerTime)
    (current : ContractTtl.Hash) (objects : GuestObjects.Table) (state next : ContractTtl.State)
    (memory : Option MemoryState) (threshold target : UInt32)
    (extended : ContractTtl.extendBoth ctx state time current threshold target = .ok next) :
    invoke ctx time current objects ⟨"l", "8", 0⟩
      #[.i64 (Value.fromU32 threshold.toBitVec), .i64 (Value.fromU32 target.toBitVec)] memory state =
      { result := .ok (some (.i64 Value.fromVoid)), memory, state := next } := by
  simp [invoke, operation, execute, extended, Bind.bind, Except.bind, Except.mapError]

theorem addressed_wire (ctx : ContractTtl.Context) (time : Storage.LedgerTime)
    (current id : ContractTtl.Hash) (objects : GuestObjects.Table) (state next : ContractTtl.State)
    (imported : Import) (selected : operation imported = some .addressed)
    (memory : Option MemoryState) (wire : Word) (threshold target : UInt32)
    (address : readContractId objects wire = .ok id)
    (extended : ContractTtl.extendBoth ctx state time id threshold target = .ok next) :
    invoke ctx time current objects imported
      #[.i64 wire, .i64 (Value.fromU32 threshold.toBitVec), .i64 (Value.fromU32 target.toBitVec)]
      memory state = { result := .ok (some (.i64 Value.fromVoid)), memory, state := next } := by
  simp [invoke, selected, execute, address, extended, Bind.bind, Except.bind, Except.mapError]

theorem instance_wire (ctx : ContractTtl.Context) (time : Storage.LedgerTime)
    (current id : ContractTtl.Hash) (objects : GuestObjects.Table) (state next : ContractTtl.State)
    (memory : Option MemoryState) (wire : Word) (threshold target : UInt32)
    (address : readContractId objects wire = .ok id)
    (extended : ContractTtl.extendInstance ctx state time id threshold target = .ok next) :
    invoke ctx time current objects ⟨"l", "c", 0⟩
      #[.i64 wire, .i64 (Value.fromU32 threshold.toBitVec), .i64 (Value.fromU32 target.toBitVec)]
      memory state = { result := .ok (some (.i64 Value.fromVoid)), memory, state := next } := by
  simp [invoke, operation, execute, address, extended, Bind.bind, Except.bind, Except.mapError]

theorem code_wire (ctx : ContractTtl.Context) (time : Storage.LedgerTime)
    (current id : ContractTtl.Hash) (objects : GuestObjects.Table) (state next : ContractTtl.State)
    (memory : Option MemoryState) (wire : Word) (threshold target : UInt32)
    (address : readContractId objects wire = .ok id)
    (extended : ContractTtl.extendCode ctx state time id threshold target = .ok next) :
    invoke ctx time current objects ⟨"l", "d", 0⟩
      #[.i64 wire, .i64 (Value.fromU32 threshold.toBitVec), .i64 (Value.fromU32 target.toBitVec)]
      memory state = { result := .ok (some (.i64 Value.fromVoid)), memory, state := next } := by
  simp [invoke, operation, execute, address, extended, Bind.bind, Except.bind, Except.mapError]

theorem limited_wire (ctx : ContractTtl.Context) (time : Storage.LedgerTime)
    (current id : ContractTtl.Hash) (objects : GuestObjects.Table) (state next : ContractTtl.State)
    (memory : Option MemoryState) (wire rawScope : Word) (scope : ContractTtl.Scope)
    (target minimum maximum : UInt32)
    (address : readContractId objects wire = .ok id) (scopeRead : readScope rawScope = .ok scope)
    (extended : ContractTtl.extendV2 ctx state time id scope target minimum maximum = .ok next) :
    invoke ctx time current objects ⟨"l", "g", 0⟩
      #[.i64 wire, .i64 rawScope, .i64 (Value.fromU32 target.toBitVec),
        .i64 (Value.fromU32 minimum.toBitVec), .i64 (Value.fromU32 maximum.toBitVec)]
      memory state = { result := .ok (some (.i64 Value.fromVoid)), memory, state := next } := by
  simp [invoke, operation, execute, address, scopeRead, extended,
    Bind.bind, Except.bind, Except.mapError]

end SorobanLean.Host.GuestContractTtl
