import SorobanLean.Host.GuestCall
import SorobanLean.Host.GuestLedger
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

def resolve (registry : Registry protocol) (ctx : GuestLedger.Context)
    (state : GuestLedger.State) : Except Trap (Artifact protocol) := do
  let references := GuestExecutableStorage.effectiveReferences state.store state.contractTtl
  let executable ← (ContractTtl.loadInstance ctx.ttlContext references ctx.contractId)
    |>.mapError GuestContractTtl.errorTrap
  let hash ← match executable with
    | .wasm hash => pure hash
    | .externalRef reference =>
      (ContractTtl.resolveReference ctx.ttlContext references reference)
        |>.mapError GuestContractTtl.errorTrap
    | .stellarAsset => throw .unsupportedImport
  let .wasmCode ← (Storage.getContractData ctx.ttlContext references .persistent (.code hash))
    |>.mapError GuestStorage.errorTrap | throw (.hostError 3 7)
  let some artifact := registry.find? (·.hash == hash) | throw .unsupportedImport
  return artifact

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

private def runFrame (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel : Nat) (name : String) (argv : Array Wasm.Value) (initial : GuestLedger.State)
    (runChild : GuestCall.Request → GuestLedger.State → Except Trap (RuntimeVal × GuestLedger.State)) :
    Except Trap (RuntimeVal × GuestLedger.State) := do
  let artifact ← resolve registry ctx initial
  let wasm := artifact.loaded.core
  link wasm
  checkExport wasm name argv.size
  let host : VM.Host GuestLedger.State := fun imported args memory state =>
    if GuestCall.supports imported then
      GuestCall.invoke (·.objects) (fun next objects => { next with objects })
        runChild imported args memory state
    else GuestLedger.invoke ctx imported args memory state
  let (result, next) ← (VM.runExport wasm (GuestBytes.withVisibleMemory wasm host)
    initial name argv fuel).mapError vmTrap
  let (invocation, _) ← GuestLedger.finishInvocation result next
  return (invocation.value, next)

def runChild (registry : Registry protocol) (ctx : GuestLedger.Context) (fuel : Nat) :
    Nat → GuestCall.Request → GuestLedger.State → Except Trap (RuntimeVal × GuestLedger.State)
  | 0, _, _ => .error .outOfFuel
  | depth + 1, request, parent => do
    if parent.auth.frames.any (·.contract == request.contractId) then
      throw GuestCall.invalidAction
    let (argv, objects) ← GuestLedger.encodeArgs request.args
    let childContext := { ctx with storage := { ctx.storage with currentContract := request.contractId } }
    let (value, child) ← runFrame registry childContext fuel request.functionName argv
      (enterChild parent request objects) (runChild registry childContext fuel depth)
    return (value, leaveChild parent child request.contractId)

def runExport (registry : Registry protocol) (ctx : GuestLedger.Context) (fuel maxChildDepth : Nat)
    (ledger : GuestLedger.LedgerState) (request : GuestLedger.Request) :
    Except Trap (GuestLedger.Invocation × GuestLedger.LedgerState) := do
  if request.functionName.startsWith "__" then throw GuestCall.invalidAction
  let (argv, initial) ← GuestLedger.prepare ctx ledger.store request ledger.contractTtl
  let (value, next) ← runFrame registry ctx fuel request.functionName argv initial
    (runChild registry ctx fuel maxChildDepth)
  return (⟨value, next.events⟩, ⟨GuestLedger.commitStorageFrame next.store, next.contractTtl⟩)

def run (registry : Registry protocol) (ctx : GuestLedger.Context) (ledger : GuestLedger.LedgerState)
    (requests : List GuestLedger.Request) (fuel : Nat := 10000) (maxChildDepth : Nat := 32) :
    List (Except Trap GuestLedger.Invocation) × GuestLedger.LedgerState :=
  Transaction.run (runExport registry ctx fuel maxChildDepth) ledger requests

theorem reentry_rejected (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (request : GuestCall.Request) (parent : GuestLedger.State)
    (active : parent.auth.frames.any (·.contract == request.contractId) = true) :
    runChild registry ctx fuel (depth + 1) request parent = .error GuestCall.invalidAction := by
  simp [runChild, active, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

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
