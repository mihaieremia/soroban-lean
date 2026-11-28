import SorobanLean.Host.GuestCall
import SorobanLean.Host.GuestLedger
import SorobanLean.Host.StellarAsset
import SorobanLean.Wasm.Contract

namespace SorobanLean.Host.LinkedLedger

open SorobanLean.Wasm

def codeHash (bytes : ByteArray) : ContractTtl.Hash :=
  BitVec.ofNat 256 (Int256Codec.bigEndianNat (Sha256.digest bytes))

/-- The registry only accepts modules with a checked decoding of their exact bytes. -/
structure Artifact (protocol : UInt32) where
  bytes : ByteArray
  loaded : Contract.Loaded bytes protocol
  hash : ContractTtl.Hash
  hash_matches : hash = codeHash bytes

def Artifact.ofLoaded {bytes : ByteArray} (loaded : Contract.Loaded bytes protocol) :
    Artifact protocol :=
  ⟨bytes, loaded, codeHash bytes, rfl⟩

abbrev Registry (protocol : UInt32) := List (Artifact protocol)

def link (wasm : Wasm.Module) : Except Trap Unit := do
  for imported in wasm.imports do
    if GuestCall.supports imported then GuestCall.linkImport wasm imported
    else GuestLedger.link { wasm with imports := #[imported] }

inductive Executable (α : Type) where
  | wasm (value : α)
  | stellarAsset

def resolve (registry : Registry protocol) (ctx : GuestLedger.Context)
    (state : GuestLedger.State) : Except Trap (Executable (Artifact protocol)) := do
  let references := GuestExecutableStorage.effectiveReferences state.store state.contractTtl
  let executable ← (ContractTtl.loadInstance ctx.ttlContext references ctx.contractId)
    |>.mapError GuestContractTtl.errorTrap
  let wasm := fun hash => do
    let .wasmCode ← (Storage.getContractData ctx.ttlContext references .persistent (.code hash))
      |>.mapError GuestStorage.errorTrap | throw (.hostError 3 7)
    let some artifact := registry.find? (·.hash == hash) | throw .unsupportedImport
    return Executable.wasm artifact
  match executable with
  | .stellarAsset => return .stellarAsset
  | .wasm hash => wasm hash
  | .externalRef reference => do
    let hash ← (ContractTtl.resolveReference ctx.ttlContext references reference)
      |>.mapError GuestContractTtl.errorTrap
    wasm hash

def enterChild (parent : GuestLedger.State) (request : GuestCall.Request)
    (objects : GuestObjects.Table) : GuestLedger.State :=
  { parent with
    auth := parent.auth.pushFrame ⟨request.contractId, request.functionName, request.args⟩
    objects
    prngFrame := none
    inadmissibleInstanceKeys := [] }

def leaveChild (parent child : GuestLedger.State) (id : Auth.ContractId) : GuestLedger.State :=
  { child with
    store := fun slot =>
      if slot.contract = id && slot.durability = .instance then
        (child.store slot).map fun entry =>
          { entry with value := { entry.value with source := none } }
      else child.store slot
    auth := child.auth.popFrame
    objects := parent.objects
    prngFrame := parent.prngFrame
    inadmissibleInstanceKeys := parent.inadmissibleInstanceKeys }

private def vmTrap : Trap → Trap
  | .unreachable => .hostError 1 6
  | .integer _ => .hostError 1 0
  | .memory _ => .hostError 1 1
  | .uninitializedElement | .unknownExport => .hostError 1 3
  | .indirectCallTypeMismatch => .hostError 1 8
  | other => other

private def checkExport (wasm : Wasm.Module) (name : String) (arity : Nat) : Except Trap Unit := do
  let some exported := wasm.exports.find? (·.name == name) | throw (.hostError 1 3)
  unless exported.kind = .func do throw (.hostError 1 8)
  if arity > 32 then throw (.hostError 1 2)
  let signature ← VM.functionType wasm exported.index
  unless arity = signature.params.size && signature.result.isSome do throw (.hostError 1 9)
  unless signature.params.all (· == .i64) && signature.result == some .i64 do
    throw (.hostError 1 8)

private def ready (registry : Registry protocol) (ctx : GuestLedger.Context)
    (initial : GuestLedger.State) : Except Trap (Executable (Wasm.Module × VM.Instance)) := do
  match ← resolve registry ctx initial with
  | .stellarAsset => return .stellarAsset
  | .wasm artifact =>
    let wasm := artifact.loaded.core
    link wasm
    let inst ← (VM.instantiate wasm).mapError vmTrap
    return .wasm (wasm, inst)

private def runWasmFrame (wasm : Wasm.Module) (inst : VM.Instance) (ctx : GuestLedger.Context)
    (fuel : Nat) (name : String) (argv : Array Wasm.Value) (initial : GuestLedger.State)
    (runChild : GuestCall.Request → GuestLedger.State → Except Trap RuntimeVal × GuestLedger.State) :
    Except Trap RuntimeVal × GuestLedger.State :=
  match checkExport wasm name argv.size with
  | .error trap => (.error trap, initial)
  | .ok () =>
    let host : VM.Host GuestLedger.State := fun imported args memory state =>
      if GuestCall.supports imported then
        GuestCall.invokeKeepingState (·.objects) (fun next objects => { next with objects })
          runChild imported args memory state
      else GuestLedger.invoke ctx imported args memory state
    let (result, next) := VM.runExportOnInstance wasm inst (GuestBytes.withVisibleMemory wasm host)
      initial name argv fuel
    let value := (result.mapError vmTrap).bind fun returned =>
      (GuestLedger.finishInvocation returned next).map fun (invocation, _) => invocation.value
    (value, next)

private def runFrame (executable : Executable (Wasm.Module × VM.Instance)) (ctx : GuestLedger.Context)
    (fuel : Nat) (name : String) (args : List RuntimeVal) (argv : Array Wasm.Value)
    (initial : GuestLedger.State)
    (runChild : GuestCall.Request → GuestLedger.State → Except Trap RuntimeVal × GuestLedger.State) :
    Except Trap RuntimeVal × GuestLedger.State :=
  match executable with
  | .wasm (wasm, inst) => runWasmFrame wasm inst ctx fuel name argv initial runChild
  | .stellarAsset =>
    match StellarAsset.invoke ctx initial name args with
    | .ok (value, next) => (.ok value, next)
    | .error trap => (.error trap, initial)

/-- Preserve the shared random stream and expire pending invoker grants when the child exits. -/
def rollbackChild (parent child : GuestLedger.State) : GuestLedger.State :=
  { parent with auth := parent.auth.afterFailedChild, prngBase := child.prngBase }

def runChild (registry : Registry protocol) (ctx : GuestLedger.Context) (fuel : Nat) :
    Nat → GuestCall.Request → GuestLedger.State → Except Trap RuntimeVal × GuestLedger.State
  | 0, _, parent => (.error .outOfFuel, parent)
  | depth + 1, request, parent =>
    if parent.auth.frames.any (·.contract == request.contractId) then
      (.error GuestCall.invalidAction, parent)
    else
      let childContext := { ctx with storage := { ctx.storage with currentContract := request.contractId } }
      let prepared : Except Trap (Executable (Wasm.Module × VM.Instance) × Array Wasm.Value ×
          GuestObjects.Table) := do
        let executable ← ready registry childContext parent
        let (argv, objects) ← GuestLedger.encodeArgs request.args
        return (executable, argv, objects)
      match prepared with
      | .error trap => (.error trap, parent)
      | .ok (executable, argv, objects) =>
        let (value, child) := runFrame executable childContext fuel request.functionName request.args argv
          (enterChild parent request objects) (runChild registry childContext fuel depth)
        match value with
        | .error trap => (.error trap, rollbackChild parent child)
        | .ok result => (.ok result, leaveChild parent child request.contractId)

def runExport (registry : Registry protocol) (ctx : GuestLedger.Context) (fuel maxChildDepth : Nat)
    (ledger : GuestLedger.LedgerState) (request : GuestLedger.Request) :
    Except Trap (GuestLedger.Invocation × GuestLedger.LedgerState) := do
  if request.functionName.startsWith "__" then throw GuestCall.invalidAction
  let (argv, initial) ← GuestLedger.prepare ctx ledger.store request ledger.contractTtl ledger.classic
  let executable ← ready registry ctx initial
  let (result, next) := runFrame executable ctx fuel request.functionName request.args argv initial
    (runChild registry ctx fuel maxChildDepth)
  let value ← result
  return (⟨value, next.events⟩, ⟨GuestLedger.commitStorageFrame next.store, next.contractTtl, next.classic⟩)

def run (registry : Registry protocol) (ctx : GuestLedger.Context) (ledger : GuestLedger.LedgerState)
    (requests : List GuestLedger.Request) (fuel : Nat := 10000) (maxChildDepth : Nat := 32) :
    List (Except Trap GuestLedger.Invocation) × GuestLedger.LedgerState :=
  Transaction.run (runExport registry ctx fuel maxChildDepth) ledger requests

theorem reentry_rejected (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (request : GuestCall.Request) (parent : GuestLedger.State)
    (active : parent.auth.frames.any (·.contract == request.contractId) = true) :
    runChild registry ctx fuel (depth + 1) request parent = (.error GuestCall.invalidAction, parent) := by
  simp [runChild, active]

theorem rollbackChild_preserves_caller (parent child : GuestLedger.State) :
    (rollbackChild parent child).store = parent.store ∧
    (rollbackChild parent child).contractTtl = parent.contractTtl ∧
    (rollbackChild parent child).events = parent.events ∧
    (rollbackChild parent child).objects = parent.objects ∧
    (rollbackChild parent child).prngFrame = parent.prngFrame ∧
    (rollbackChild parent child).prngBase = child.prngBase ∧
    (rollbackChild parent child).auth = parent.auth.afterFailedChild :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rollbackChild_preserves_classic (parent child : GuestLedger.State) :
    (rollbackChild parent child).classic = parent.classic := rfl

theorem leaveChild_commits_classic (parent child : GuestLedger.State) (id : Auth.ContractId) :
    (leaveChild parent child id).classic = child.classic := rfl

theorem leaveChild_restores_frame (parent child : GuestLedger.State) (id : Auth.ContractId) :
    (leaveChild parent child id).objects = parent.objects ∧
    (leaveChild parent child id).prngFrame = parent.prngFrame ∧
    (leaveChild parent child id).inadmissibleInstanceKeys = parent.inadmissibleInstanceKeys ∧
    (leaveChild parent child id).auth = child.auth.popFrame :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem leaveChild_commits_ledger_and_events (parent child : GuestLedger.State)
    (id : Auth.ContractId) :
    GuestLedger.commitStorageFrame (leaveChild parent child id).store =
        GuestLedger.commitStorageFrame child.store ∧
    (leaveChild parent child id).contractTtl = child.contractTtl ∧
    (leaveChild parent child id).events = child.events := by
  refine ⟨?_, rfl, rfl⟩
  funext slot
  unfold GuestLedger.commitStorageFrame
  simp only [leaveChild]
  split
  · cases child.store slot <;> rfl
  · rfl

theorem failed_export_rolls_back (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel maxChildDepth : Nat) (ledger : GuestLedger.LedgerState) (request : GuestLedger.Request)
    (trap : Trap) (failed : runExport registry ctx fuel maxChildDepth ledger request = .error trap) :
    Transaction.step (runExport registry ctx fuel maxChildDepth) ledger request =
      (.error trap, ledger) :=
  Transaction.step_error _ _ _ _ failed

end SorobanLean.Host.LinkedLedger
