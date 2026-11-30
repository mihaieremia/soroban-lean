import SorobanLean.Host.GuestCall
import SorobanLean.Host.GuestDelegatedAccountAuth
import SorobanLean.Host.CreationAuth
import SorobanLean.Host.GuestLedger
import SorobanLean.Host.StellarAsset
import SorobanLean.Host.WasmUpload
import SorobanLean.Wasm.Contract
import SorobanLean.Wasm.Execution

namespace SorobanLean.Host.LinkedLedger

open SorobanLean.Wasm

abbrev codeHash := WasmUpload.codeHash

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

private def uploadImport (imported : Import) : Bool :=
  imported.moduleName == "l" && imported.fieldName == "5"

def link (wasm : Wasm.Module) : Except Trap Unit := do
  for imported in wasm.imports do
    if GuestCall.supports imported then GuestCall.linkImport wasm imported
    else if GuestDelegatedAccountAuth.supports imported then
      GuestDelegatedAccountAuth.linkImport wasm imported
    else if ContractCreation.supports imported then ContractCreation.linkImport wasm imported
    else if uploadImport imported then
      let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
      unless signature.params == #[.i64] && signature.result == some .i64 do throw .typeMismatch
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
    let payload ← (Storage.getContractData ctx.ttlContext references .persistent (.code hash))
      |>.mapError GuestStorage.errorTrap
    match payload with
    | .wasmCode =>
      let some artifact := registry.find? (·.hash == hash) | throw .unsupportedImport
      return Executable.wasm artifact
    | .wasmBytes bytes =>
      let loaded ← (Contract.load bytes protocol).mapError fun
        | .metadata cause => .hostError cause.scError.1 cause.scError.2
        | _ => .hostError 1 6
      let artifact := Artifact.ofLoaded loaded
      unless artifact.hash = hash do throw (.hostError 3 7)
      return Executable.wasm artifact
    | _ => throw (.hostError 3 7)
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
    signedAuthorization := parent.signedAuthorization.map
      (·.pushFrame ⟨request.contractId, request.functionName, request.args⟩)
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
    signedAuthorization := child.signedAuthorization.map SignedAuthorization.State.popFrame
    objects := parent.objects
    prngFrame := parent.prngFrame
    inadmissibleInstanceKeys := parent.inadmissibleInstanceKeys }

/-- Translate traps reported by the Wasm engine to Host errors. -/
def vmTrap : Trap → Trap
  | .unreachable => .hostError 1 6
  | .integer _ => .hostError 1 0
  | .memory _ => .hostError 1 1
  | .uninitializedElement | .unknownExport => .hostError 1 3
  | .indirectCallTypeMismatch => .hostError 1 8
  | other => other

/-- Check the Host ABI for an exported contract function before running it. -/
def checkExport (wasm : Wasm.Module) (name : String) (arity : Nat) : Except Trap Unit := do
  let some exported := wasm.exports.find? (·.name == name) | throw (.hostError 1 3)
  unless exported.kind = .func do throw (.hostError 1 8)
  if arity > 32 then throw (.hostError 1 2)
  let signature ← VM.functionType wasm exported.index
  unless arity = signature.params.size && signature.result.isSome do throw (.hostError 1 9)
  unless signature.params.all (· == .i64) && signature.result == some .i64 do
    throw (.hostError 1 8)

abbrev Nested := GuestCall.Request → GuestLedger.State → Except Trap RuntimeVal × GuestLedger.State

def upload (protocol : UInt32) (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (bytes : ByteArray) : Except Trap (RuntimeVal × GuestLedger.State) := do
  let (hash, contractTtl) ← WasmUpload.upload link protocol ctx.ttlContext state.contractTtl bytes
  return (.bytes (Int256Codec.u256_val_to_be_bytes hash), { state with contractTtl })

/-- Authorize the requested address and arguments in the current frame state. -/
abbrev Authorize := GuestLedger.State → StrKey.Address → Auth.Args RuntimeVal →
  Except Trap GuestLedger.State

private def authorizeCreation (state : GuestLedger.State) (request : ContractCreation.Request)
    (check : Option Authorize) : Except Trap GuestLedger.State := do
  match check with
  | none => return { state with auth := ← CreationAuth.authorize state.auth request }
  | some authorize =>
    let some deployer := request.deployer | return state
    let some signed := state.signedAuthorization | throw SignedAuthorization.internalError
    let frame := CreationAuth.frame request deployer
    let entered := { state with
      auth := state.auth.pushFrame frame
      signedAuthorization := some (signed.pushFrame frame) }
    authorize entered deployer .current

def stageCreation (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (request : ContractCreation.Request) (check : Option Authorize := none) :
    Except Trap (Auth.ContractId × GuestLedger.State) := do
  let authorized ← authorizeCreation state request check
  let some ledger := ctx.ledgerInfo | throw (.hostError 2 7)
  let refs := GuestExecutableStorage.effectiveReferences authorized.store authorized.contractTtl
  let (id, contractTtl) ← ContractCreation.stage ledger.networkId ctx.ttlContext refs request
  return (id, { authorized with contractTtl })

def constructorTrap (trap : Trap) : Trap :=
  if (GuestCall.recoveryCode trap).isSome then GuestCall.invalidAction else trap

def deploy (ctx : GuestLedger.Context) (runNested : Nested) (state : GuestLedger.State)
    (request : ContractCreation.Request) (check : Option Authorize := none) :
    Except Trap RuntimeVal × GuestLedger.State :=
  match stageCreation ctx state request check with
  | .error trap => (.error trap, state)
  | .ok (id, staged) =>
    let (entry, isConstructor) : GuestCall.Request × Bool := match request.preimage with
      | .fromAsset asset => (⟨id, "init_asset", [.bytes (ContractId.encodeAsset asset)]⟩, false)
      | .fromAddress .. => (⟨id, "__constructor", request.constructorArgs⟩, true)
    let (result, next) := runNested entry staged
    let restored := { state with prngBase := next.prngBase }
    match result with
    | .error trap => (.error (if isConstructor then constructorTrap trap else trap), restored)
    | .ok value =>
      if isConstructor && value != .void then (.error (.hostError 8 8), restored)
      else
        let finished := { next with auth := CreationAuth.finish next.auth request }
        let finished := if check.isSome && request.deployer.isSome then
          { finished with signedAuthorization := finished.signedAuthorization.map (·.popFrame) }
        else finished
        (.ok (.contractAddress id), finished)

private def invokeLifecycle (protocol : UInt32) (ctx : GuestLedger.Context) (runNested : Nested)
    (authorize : Authorize) :
    VM.Host GuestLedger.State := fun imported args memory state =>
  let (result, next) := if uploadImport imported then
    let uploaded : Except Trap (RuntimeVal × GuestLedger.State) := do
      let [.i64 bytes] := args.toList | throw .typeMismatch
      upload protocol ctx state (← GuestObjects.readBytesArgument state.objects bytes)
    match uploaded with
    | .error trap => (.error trap, state)
    | .ok (value, next) => (.ok value, next)
  else match ContractCreation.decode state.objects imported args with
    | .ok request => deploy ctx runNested state request (state.signedAuthorization.map (fun _ => authorize))
    | .error trap => (.error trap, state)
  match result with
  | .error trap => ⟨.error trap, memory, next⟩
  | .ok value =>
    match GuestInt256.encode state.objects value with
    | .error trap => ⟨.error trap, memory, state⟩
    | .ok (wire, objects) => ⟨.ok (some (.i64 wire)), memory, { next with objects }⟩

private abbrev Instantiated := Wasm.Module × VM.Instance × UInt32

private def ready (registry : Registry protocol) (ctx : GuestLedger.Context)
    (initial : GuestLedger.State) : Except Trap (Executable Instantiated) := do
  match ← resolve registry ctx initial with
  | .stellarAsset => return .stellarAsset
  | .wasm artifact =>
    let wasm := artifact.loaded.core
    link wasm
    let inst ← (VM.instantiate wasm).mapError vmTrap
    return .wasm (wasm, inst, artifact.loaded.interfaceVersion.protocol)

private inductive FrameMode where
  | contract
  | primaryAuth
  | delegatedAuth

private def FrameMode.authContext : FrameMode → DelegatedAccountAuth.Context
  | .contract => .contract
  | _ => .checkAuth

/-- Classic verification runs against the ledger state current at the delegated check. -/
abbrev ClassicCheck :=
  SacClassic.State → SacClassic.AccountId → DelegatedAccountAuth.Check → Except Trap RuntimeVal

private def invokeDelegated (runCheck : GuestDelegatedAccountAuth.CheckCallback GuestLedger.State)
    (authContext : DelegatedAccountAuth.Context) : VM.Host GuestLedger.State :=
  fun imported args memory state =>
  let reply := GuestDelegatedAccountAuth.invoke runCheck authContext imported args memory
    ⟨state.delegatedAuth, state.objects, state⟩
  { result := reply.result, memory := reply.memory
    state := { reply.state.extension with
      objects := reply.state.objects
      delegatedAuth := reply.state.auth } }

private def invokeSignedAuthorization (authorize : Authorize) (request : Except Trap GuestAuth.Request)
    (memory : Option Wasm.MemoryState) (state : GuestLedger.State) : VM.HostReply GuestLedger.State :=
  let result := do
    match ← request with
    | .require address args => authorize state address args
    | .addInvoker trees => do
      let some signed := state.signedAuthorization | throw SignedAuthorization.internalError
      return { state with signedAuthorization := some (← signed.addInvokerGrants trees) }
  match result with
  | .ok next => ⟨.ok (some (.i64 Value.fromVoid)), memory, next⟩
  | .error trap => ⟨.error trap, memory, state⟩

private def disabledAuthorization : Authorize := fun _ _ _ =>
  .error SignedAuthorization.internalError

/-- The import handler used by a linked Wasm frame, including the frame's
    exported-memory boundary. Reuse it when composing instruction proofs
    with linked child calls and ledger operations. -/
def wasmFrameHost (protocol : UInt32) (wasm : Wasm.Module) (ctx : GuestLedger.Context)
    (authContext : DelegatedAccountAuth.Context) (runChild : Nested) (authorize : Authorize)
    (runCheck : GuestDelegatedAccountAuth.CheckCallback GuestLedger.State) :
    VM.Host GuestLedger.State :=
  GuestBytes.withVisibleMemory wasm fun imported args memory state =>
    if GuestCall.supports imported then
      GuestCall.invokeKeepingState (·.objects) (fun next objects => { next with objects })
        runChild imported args memory state
    else if ContractCreation.supports imported || uploadImport imported then
      invokeLifecycle protocol ctx runChild authorize imported args memory state
    else if GuestDelegatedAccountAuth.supports imported then
      invokeDelegated runCheck authContext imported args memory state
    else if let some request := state.signedAuthorization.bind (fun _ =>
        GuestAuth.decodeRequest state.objects imported args) then
      invokeSignedAuthorization authorize request memory state
    else GuestLedger.invoke ctx imported args memory state

private def runWasmFrame (protocol : UInt32) (wasm : Wasm.Module) (inst : VM.Instance)
    (ctx : GuestLedger.Context)
    (fuel : Nat) (name : String) (argv : Array Wasm.Value) (initial : GuestLedger.State)
    (mode : FrameMode) (runChild : Nested) (authorize : Authorize)
    (runCheck : GuestDelegatedAccountAuth.CheckCallback GuestLedger.State) :
    Except Trap RuntimeVal × GuestLedger.State :=
  if name = "__constructor" && argv.isEmpty && !(wasm.exports.any (·.name == name)) then
    (.ok .void, initial)
  else match checkExport wasm name argv.size with
  | .error trap => (.error trap, initial)
  | .ok () =>
    let callback := wasmFrameHost protocol wasm ctx mode.authContext runChild authorize runCheck
    let (result, next) := VM.runExportOnInstance wasm inst callback initial name argv fuel
    let value := (result.mapError vmTrap).bind fun returned =>
      (GuestLedger.finishInvocation returned next).map fun (invocation, _) => invocation.value
    (value, next)

private def stellarAssetAuthorize (authorize : Authorize) : StellarAsset.Authorize := fun state who =>
  if state.signedAuthorization.isNone then StellarAsset.authorize state who
  else match who with
    | .account id => authorize state (.account id) .current
    | .contract id => authorize state (.contract id) .current

private def runFrame (protocol : UInt32) (executable : Executable Instantiated) (ctx : GuestLedger.Context)
    (fuel : Nat) (name : String) (args : List RuntimeVal) (argv : Array Wasm.Value)
    (initial : GuestLedger.State)
    (mode : FrameMode) (runChild : Nested) (authorize : Authorize)
    (runCheck : GuestDelegatedAccountAuth.CheckCallback GuestLedger.State) :
    Except Trap RuntimeVal × GuestLedger.State :=
  match executable with
  | .wasm (wasm, inst, _) => runWasmFrame protocol wasm inst ctx fuel name argv initial mode runChild authorize runCheck
  | .stellarAsset =>
    match mode with
    | .contract =>
      match StellarAsset.invoke ctx initial name args (stellarAssetAuthorize authorize) with
      | .ok (value, next) => (.ok value, next)
      | .error trap => (.error trap, initial)
    | _ => (.error (.hostError 8 3), initial)

/-- Preserve the shared random stream and expire pending invoker grants when the child exits.
    The current account tracker is borrowed by authentication and excluded from the savepoint. -/
def rollbackChild (parent child : GuestLedger.State) : GuestLedger.State :=
  { parent with
    auth := parent.auth.afterFailedChild
    signedAuthorization := parent.signedAuthorization.map SignedAuthorization.State.afterFailedChild
    prngBase := child.prngBase
    delegatedAuth := child.delegatedAuth }

private def reentryBlocked (mode : FrameMode) (request : GuestCall.Request)
    (parent : GuestLedger.State) : Bool :=
  let frames := parent.auth.frames.filter (·.isContractCall)
  let relevant : List (Auth.Invocation RuntimeVal) := match mode with
    | .primaryAuth =>
      if frames.head?.any (·.contract == request.contractId) then [] else frames
    | _ => frames
  relevant.any (·.contract == request.contractId)

private def checkAuthReturn (mode : FrameMode) (value : RuntimeVal) : Except Trap RuntimeVal :=
  match mode with
  | .contract => .ok value
  | _ => if value = .void then .ok .void else .error GuestObjects.unexpectedType

private def classicContext (ctx : GuestLedger.Context) : Except Trap SacClassic.Context :=
  match ctx.classic with
  | some classic => .ok classic
  | none => .error (.hostError 3 7)

/-- Run the check with the borrowed manager installed, then resume that manager
    using the state after the authentication frame. -/
private def authenticate (ctx : GuestLedger.Context) (runCheckAuth : Nested) :
    SignedAuthorization.Authenticate GuestLedger.State := fun state request => do
  match request.address with
  | .account id =>
    ClassicAccountAuth.check (← classicContext ctx) state.effects.classic id request.payload request.signature
    return state
  | .contract id =>
    let delegates ← (request.signers.mapM DelegatedAccountAuth.Tracker.ofSigners)
      |>.mapError GuestDelegatedAccountAuth.errorTrap
    let payload := RuntimeVal.bytes request.payload
    let contexts := RuntimeVal.vector request.contexts
    let scope : DelegatedAccountAuth.Frame := ⟨payload, contexts, delegates⟩
    let initial := { state.effects with
      signedAuthorization := some (state.withEffects ())
      delegatedAuth := scope :: state.effects.delegatedAuth }
    let (result, next) := runCheckAuth ⟨id, "__check_auth", [payload, request.signature, contexts]⟩ initial
    let _ ← result
    let some signed := next.signedAuthorization | throw SignedAuthorization.internalError
    return signed.withEffects { next with delegatedAuth := state.effects.delegatedAuth }

private def authorizeFrame (ctx : GuestLedger.Context) (runCheckAuth : Nested) : Authorize :=
  fun state address args => do
    let some config := ctx.signedAuthorization | throw SignedAuthorization.internalError
    let some signed := state.signedAuthorization | throw SignedAuthorization.internalError
    let next ← SignedAuthorization.authorize config (authenticate ctx runCheckAuth)
      (signed.withEffects state) address args
    return { next.effects with signedAuthorization := some (next.withEffects ()) }

private def delegatedCheckCallback (classicCheck : ClassicCheck) (runCheckAuth : Nested) :
    GuestDelegatedAccountAuth.CheckCallback GuestLedger.State :=
  fun check frame state =>
    match check.target with
    | .classicAccount id => ⟨classicCheck state.classic id check, frame, state⟩
    | .customAccount id =>
      let entered := { state with delegatedAuth := frame :: state.delegatedAuth.drop 1 }
      let (result, next) := runCheckAuth ⟨id, "__check_auth", check.arguments⟩ entered
      ⟨result, next.delegatedAuth.head?.getD frame, next⟩

private def runChildFrame (registry : Registry protocol) (fuel : Nat)
    (classicCheck : ClassicCheck) : Nat → GuestLedger.Context → FrameMode →
    GuestCall.Request → GuestLedger.State → Except Trap RuntimeVal × GuestLedger.State
  | 0, _, _, _, parent => (.error .outOfFuel, parent)
  | depth + 1, ctx, mode, request, parent =>
    if reentryBlocked mode request parent then
      (.error GuestCall.invalidAction, parent)
    else
      let childContext := { ctx with storage := { ctx.storage with currentContract := request.contractId } }
      let prepared : Except Trap (Executable Instantiated × Array Wasm.Value × GuestObjects.Table) := do
        let executable ← ready registry childContext parent
        let (argv, objects) ← GuestLedger.encodeArgs request.args
        return (executable, argv, objects)
      match prepared with
      | .error trap => (.error trap, parent)
      | .ok (executable, argv, objects) =>
        let legacy := match executable with
          | .wasm (_, _, contractProtocol) =>
            request.functionName == "__constructor" && contractProtocol < 22
          | .stellarAsset => false
        if legacy then
          if request.args.isEmpty then (.ok .void, parent) else (.error GuestCall.invalidAction, parent)
        else
          let runNested := runChildFrame registry fuel classicCheck depth childContext .contract
          let runCheck := delegatedCheckCallback classicCheck
            (runChildFrame registry fuel classicCheck depth childContext .delegatedAuth)
          let authorize := authorizeFrame childContext
            (runChildFrame registry fuel classicCheck depth childContext .primaryAuth)
          let (value, child) := runFrame protocol executable childContext fuel request.functionName request.args argv
            (enterChild parent request objects) mode runNested authorize runCheck
          match value with
          | .error trap => (.error trap, rollbackChild parent child)
          | .ok result =>
            -- The native host has already committed this Wasm frame when it decodes Void.
            (checkAuthReturn mode result, leaveChild parent child request.contractId)

private def inactiveClassicCheck : ClassicCheck := fun _ _ _ =>
  .error (GuestDelegatedAccountAuth.errorTrap .authInternal)

private def inactiveDelegatedCheck :
    GuestDelegatedAccountAuth.CheckCallback GuestLedger.State := fun _ frame state =>
  ⟨.error (GuestDelegatedAccountAuth.errorTrap .authInternal), frame, state⟩

/-- The ordinary contract frame handler used by `runExport`. Nested calls
    run through the callback supplied by the linked registry. -/
def contractFrameHost (protocol : UInt32) (wasm : Wasm.Module) (ctx : GuestLedger.Context)
    (runChild : Nested) : VM.Host GuestLedger.State :=
  wasmFrameHost protocol wasm ctx .contract runChild disabledAuthorization inactiveDelegatedCheck

theorem contractFrameHost_call (protocol : UInt32) (wasm : Wasm.Module) (ctx : GuestLedger.Context)
    (runChild : Nested) (imported : Import) (args : Array Wasm.Value)
    (memory : Option Wasm.MemoryState) (state : GuestLedger.State)
    (memoryExported : wasm.exports.any (fun entry => entry.name == "memory" &&
      entry.kind == .memory && entry.index == 0) = true)
    (supported : GuestCall.supports imported = true) :
    contractFrameHost protocol wasm ctx runChild imported args memory state =
      GuestCall.invokeKeepingState (·.objects) (fun next objects => { next with objects })
        runChild imported args memory state := by
  simp [contractFrameHost, wasmFrameHost, GuestBytes.withVisibleMemory, memoryExported, supported]

/-- An ordinary visible-memory import has the base ledger handler's result
    and effects, regardless of the linked frame's authorization callbacks. -/
theorem wasmFrameHost_ledger (protocol : UInt32) (wasm : Wasm.Module)
    (ctx : GuestLedger.Context) (authContext : DelegatedAccountAuth.Context)
    (runChild : Nested) (authorize : Authorize)
    (runCheck : GuestDelegatedAccountAuth.CheckCallback GuestLedger.State) (imported : Import)
    (args : Array Wasm.Value) (memory : Option Wasm.MemoryState) (state : GuestLedger.State)
    (memoryExported : wasm.exports.any (fun entry => entry.name == "memory" &&
      entry.kind == .memory && entry.index == 0) = true)
    (call : GuestCall.supports imported = false)
    (creation : ContractCreation.supports imported = false)
    (upload : imported.moduleName ≠ "l" ∨ imported.fieldName ≠ "5")
    (delegated : GuestDelegatedAccountAuth.supports imported = false)
    (signedRequest : state.signedAuthorization.bind (fun _ =>
      GuestAuth.decodeRequest state.objects imported args) = none) :
    wasmFrameHost protocol wasm ctx authContext runChild authorize runCheck imported args memory state =
      GuestLedger.invoke ctx imported args memory state := by
  have noUpload : uploadImport imported = false := by
    rcases upload with differentModule | differentName
    · simp [uploadImport, differentModule]
    · simp [uploadImport, differentName]
  simp [wasmFrameHost, GuestBytes.withVisibleMemory, memoryExported, call,
    creation, noUpload, delegated, signedRequest]

/-- A visible-memory import routed to the base ledger handler has precisely
    that handler's result and effects. -/
theorem contractFrameHost_ledger (protocol : UInt32) (wasm : Wasm.Module)
    (ctx : GuestLedger.Context) (runChild : Nested) (imported : Import)
    (args : Array Wasm.Value) (memory : Option Wasm.MemoryState) (state : GuestLedger.State)
    (memoryExported : wasm.exports.any (fun entry => entry.name == "memory" &&
      entry.kind == .memory && entry.index == 0) = true)
    (call : GuestCall.supports imported = false)
    (creation : ContractCreation.supports imported = false)
    (upload : imported.moduleName ≠ "l" ∨ imported.fieldName ≠ "5")
    (delegated : GuestDelegatedAccountAuth.supports imported = false)
    (signedRequest : state.signedAuthorization.bind (fun _ =>
      GuestAuth.decodeRequest state.objects imported args) = none) :
    contractFrameHost protocol wasm ctx runChild imported args memory state =
      GuestLedger.invoke ctx imported args memory state :=
  wasmFrameHost_ledger protocol wasm ctx .contract runChild disabledAuthorization
    inactiveDelegatedCheck imported args memory state memoryExported call creation upload
    delegated signedRequest

def runChild (registry : Registry protocol) (ctx : GuestLedger.Context) (fuel depth : Nat) :
    Nested :=
  runChildFrame registry fuel inactiveClassicCheck depth ctx .contract

/-- The import handler for an ordinary Wasm child entered by `runChild`.
    Pass the child's context and its remaining allowance for nested calls. -/
def wasmChildFrameHost (registry : Registry protocol) (wasm : Wasm.Module)
    (ctx : GuestLedger.Context) (fuel depth : Nat) : VM.Host GuestLedger.State :=
  wasmFrameHost protocol wasm ctx .contract (runChild registry ctx fuel depth)
    (authorizeFrame ctx (runChildFrame registry fuel inactiveClassicCheck depth ctx .primaryAuth))
    (delegatedCheckCallback inactiveClassicCheck
      (runChildFrame registry fuel inactiveClassicCheck depth ctx .delegatedAuth))

/-- An admitted non-constructor child runs the resolved Wasm in its own frame.
    A successful, decoded return commits the child state to the caller. A
    VM trap or return-decoding error rolls back from the caller's savepoint. -/
theorem runChild_resolvedWasm (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (request : GuestCall.Request) (parent : GuestLedger.State)
    (artifact : Artifact protocol) (instanceState : VM.Instance)
    (argv : Array Wasm.Value) (objects : GuestObjects.Table)
    (available : parent.auth.frames.any
      (fun frame => frame.isContractCall && frame.contract == request.contractId) = false)
    (resolved : resolve registry
      { ctx with storage := { ctx.storage with currentContract := request.contractId } }
      parent = .ok (.wasm artifact))
    (linked : link artifact.loaded.core = .ok ())
    (instantiated : VM.instantiate artifact.loaded.core = .ok instanceState)
    (encoded : GuestLedger.encodeArgs request.args = .ok (argv, objects))
    (ordinary : request.functionName ≠ "__constructor")
    (checked : checkExport artifact.loaded.core request.functionName argv.size = .ok ()) :
    let childContext := { ctx with storage := { ctx.storage with currentContract := request.contractId } }
    let initial := enterChild parent request objects
    let (result, next) := VM.runExportOnInstance artifact.loaded.core instanceState
      (wasmChildFrameHost registry artifact.loaded.core childContext fuel depth)
      initial request.functionName argv fuel
    let returned := (result.mapError vmTrap).bind fun wire =>
      (GuestLedger.finishInvocation wire next).map fun (invocation, _) => invocation.value
    runChild registry ctx fuel (depth + 1) request parent =
      match returned with
      | .error trap => (.error trap, rollbackChild parent next)
      | .ok value => (.ok value, leaveChild parent next request.contractId) := by
  have ordinaryFlag : (request.functionName == "__constructor") = false :=
    beq_eq_false_iff_ne.mpr ordinary
  simp only [runChild, runChildFrame, reentryBlocked, ready, List.any_filter, available,
    Bool.false_eq_true, ↓reduceIte, resolved, linked, instantiated, encoded,
    Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure, runFrame,
    runWasmFrame, ordinary, ordinaryFlag, decide_false, Bool.false_and, checked, FrameMode.authContext,
    wasmChildFrameHost, checkAuthReturn]

/-- The authorization callback used by a native asset child. The context is the
    child's context, and depth is the remaining allowance for its nested checks. -/
def stellarAssetChildAuthorize (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) : StellarAsset.Authorize :=
  stellarAssetAuthorize (authorizeFrame ctx
    (runChildFrame registry fuel inactiveClassicCheck depth ctx .primaryAuth))

theorem stellarAssetChildAuthorize_unsigned (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (state : GuestLedger.State) (who : StellarAsset.Address)
    (unsigned : state.signedAuthorization = none) :
    stellarAssetChildAuthorize registry ctx fuel depth state who = StellarAsset.authorize state who := by
  simp [stellarAssetChildAuthorize, stellarAssetAuthorize, unsigned]

/-- A resolved native asset call runs the asset handler on the entered child
    frame. A successful return commits that child's state. A handler error
    rolls back from the entry savepoint. -/
theorem runChild_resolvedStellarAsset (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (request : GuestCall.Request) (parent : GuestLedger.State)
    (argv : Array Wasm.Value) (objects : GuestObjects.Table)
    (available : parent.auth.frames.any
      (fun frame => frame.isContractCall && frame.contract == request.contractId) = false)
    (resolved : resolve registry
      { ctx with storage := { ctx.storage with currentContract := request.contractId } }
      parent = .ok .stellarAsset)
    (encoded : GuestLedger.encodeArgs request.args = .ok (argv, objects)) :
    let childContext := { ctx with storage := { ctx.storage with currentContract := request.contractId } }
    let initial := enterChild parent request objects
    runChild registry ctx fuel (depth + 1) request parent =
      match StellarAsset.invoke childContext initial request.functionName request.args
          (stellarAssetChildAuthorize registry childContext fuel depth) with
      | .ok (value, next) => (.ok value, leaveChild parent next request.contractId)
      | .error trap => (.error trap, rollbackChild parent initial) := by
  simp only [runChild, runChildFrame, reentryBlocked, ready, List.any_filter, available, Bool.false_eq_true,
    ↓reduceIte, resolved, encoded, Bind.bind, Except.bind, Pure.pure, Except.pure, runFrame,
    stellarAssetChildAuthorize]
  generalize StellarAsset.invoke _ _ _ _ _ = outcome
  cases outcome with
  | error trap => rfl
  | ok receipt => cases receipt; rfl

/-- Decoded inputs from the authentication pipeline. Signature payload derivation,
    credential matching, and nonce consumption are performed by the caller. -/
structure CheckAuthRequest where
  account : Auth.ContractId
  payload : BitVec 256
  signature : RuntimeVal
  context : List RuntimeVal
  signers : Option (List DelegatedAccountAuth.Signer) := none

/-- Call a custom account's reserved export in an authentication scope. The pending
    authorization caller owns the savepoint for the whole operation. -/
def runCheckAuthFrame (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (classicCheck : ClassicCheck) (parent : GuestLedger.State)
    (request : CheckAuthRequest) : Except Trap RuntimeVal × GuestLedger.State :=
  let tracker := request.signers.mapM DelegatedAccountAuth.Tracker.ofSigners
  match tracker with
  | .error error => (.error (GuestDelegatedAccountAuth.errorTrap error), parent)
  | .ok tracker =>
    let payload := RuntimeVal.bytes (Int256Codec.u256_val_to_be_bytes request.payload)
    let context := RuntimeVal.vector request.context
    let scope : DelegatedAccountAuth.Frame := ⟨payload, context, tracker⟩
    let initial := { parent with delegatedAuth := scope :: parent.delegatedAuth }
    let execution := runChildFrame registry fuel classicCheck depth ctx .primaryAuth
      ⟨request.account, "__check_auth", [payload, request.signature, context]⟩ initial
    (execution.1, { execution.2 with delegatedAuth := parent.delegatedAuth })

private def commit (value : RuntimeVal) (state : GuestLedger.State) :
    GuestLedger.Invocation × GuestLedger.LedgerState :=
  (⟨value, state.events⟩, ⟨GuestLedger.commitStorageFrame state.store, state.contractTtl, state.classic⟩)

def runExport (registry : Registry protocol) (ctx : GuestLedger.Context) (fuel maxChildDepth : Nat)
    (ledger : GuestLedger.LedgerState) (request : GuestLedger.Request) :
    Except Trap (GuestLedger.Invocation × GuestLedger.LedgerState) := do
  let _ ← SymbolCodec.validateObject request.functionName.toUTF8
  if request.functionName.startsWith "__" then throw GuestCall.invalidAction
  let (argv, initial) ← GuestLedger.prepare ctx ledger.store request ledger.contractTtl ledger.classic
  let executable ← ready registry ctx initial
  let (result, next) := runFrame protocol executable ctx fuel request.functionName request.args argv initial
    .contract (runChild registry ctx fuel maxChildDepth) disabledAuthorization inactiveDelegatedCheck
  let value ← result
  return commit value next

/-- A public Wasm invocation with checked preparation, resolution and ABI
    commits the result of the same VM execution used in instruction proofs. -/
theorem runExport_resolvedWasm (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel maxChildDepth : Nat) (ledger : GuestLedger.LedgerState) (request : GuestLedger.Request)
    (artifact : Artifact protocol) (argv : Array Wasm.Value) (initial : GuestLedger.State)
    (instanceState : VM.Instance) (symbol : ByteArray)
    (validName : SymbolCodec.validateObject request.functionName.toUTF8 = .ok symbol)
    (publicName : request.functionName.startsWith "__" = false)
    (prepared : GuestLedger.prepare ctx ledger.store request ledger.contractTtl ledger.classic =
      .ok (argv, initial))
    (resolved : resolve registry ctx initial = .ok (.wasm artifact))
    (linked : link artifact.loaded.core = .ok ())
    (instantiated : VM.instantiate artifact.loaded.core = .ok instanceState)
    (checked : checkExport artifact.loaded.core request.functionName argv.size = .ok ()) :
    let wasm := artifact.loaded.core
    let callback := contractFrameHost protocol wasm ctx (runChild registry ctx fuel maxChildDepth)
    let (result, next) := VM.runExportOnInstance wasm instanceState callback initial
      request.functionName argv fuel
    runExport registry ctx fuel maxChildDepth ledger request =
      (result.mapError vmTrap).bind fun returned =>
        GuestLedger.finishInvocation returned next := by
  have ordinary : request.functionName ≠ "__constructor" := by
    intro name
    rw [name] at publicName
    rw [String.startsWith_string_eq_false_iff] at publicName
    exact publicName (by decide)
  let execution := VM.runExportOnInstance artifact.loaded.core instanceState
    (contractFrameHost protocol artifact.loaded.core ctx (runChild registry ctx fuel maxChildDepth))
    initial request.functionName argv fuel
  change runExport registry ctx fuel maxChildDepth ledger request =
    (execution.1.mapError vmTrap).bind fun returned => GuestLedger.finishInvocation returned execution.2
  simp only [runExport, validName, publicName, prepared, ready, resolved, linked, instantiated,
    runFrame, runWasmFrame, decide_eq_false ordinary, checked, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, Bind.bind,
    Except.bind, Except.mapError, Pure.pure, Except.pure, FrameMode.authContext]
  have callback :
      wasmFrameHost protocol artifact.loaded.core ctx .contract
        (runChild registry ctx fuel maxChildDepth) disabledAuthorization inactiveDelegatedCheck =
      contractFrameHost protocol artifact.loaded.core ctx (runChild registry ctx fuel maxChildDepth) := rfl
  rw [callback]
  dsimp only [execution]
  generalize VM.runExportOnInstance artifact.loaded.core instanceState
    (contractFrameHost protocol artifact.loaded.core ctx (runChild registry ctx fuel maxChildDepth))
    initial request.functionName argv fuel = outcome
  obtain ⟨result, next⟩ := outcome
  cases result with
  | error _ => rfl
  | ok result =>
    cases result with
    | none => rfl
    | some value =>
      cases value with
      | i32 _ => rfl
      | i64 wire =>
        cases decoded : GuestInt256.decode next.objects wire with
        | error _ =>
          simp [GuestLedger.finishInvocation, decoded, Bind.bind, Except.bind, Except.map]
        | ok value =>
          cases valid : GuestError.checkReturn value with
          | error _ =>
            simp [GuestLedger.finishInvocation, decoded, valid, Bind.bind, Except.bind, Except.map]
          | ok _ =>
            cases clean : next.inadmissibleInstanceKeys.isEmpty <;>
              simp [GuestLedger.finishInvocation, decoded, valid, clean, commit, Bind.bind,
                Except.bind, Except.map, Pure.pure, Except.pure] <;> rfl

/-- A terminal trace for the resolved and checked defined export determines both
    its linked return and the outer transaction. Only a decoded, admissible
    return commits the final frame; either the VM or the finish step can fail. -/
theorem runExport_terminates (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel maxChildDepth : Nat) (ledger : GuestLedger.LedgerState) (request : GuestLedger.Request)
    (artifact : Artifact protocol) (argv : Array Wasm.Value) (initial : GuestLedger.State)
    (instanceState : VM.Instance) (symbol : ByteArray)
    (entry : Export) (signature : FuncType) (function : Function)
    (count : Nat) (result : VM.Result) (final : VM.State GuestLedger.State)
    (validName : SymbolCodec.validateObject request.functionName.toUTF8 = .ok symbol)
    (publicName : request.functionName.startsWith "__" = false)
    (prepared : GuestLedger.prepare ctx ledger.store request ledger.contractTtl ledger.classic =
      .ok (argv, initial))
    (resolved : resolve registry ctx initial = .ok (.wasm artifact))
    (linked : link artifact.loaded.core = .ok ())
    (instantiated : VM.instantiate artifact.loaded.core = .ok instanceState)
    (checked : checkExport artifact.loaded.core request.functionName argv.size = .ok ())
    (foundExport : (artifact.loaded.core.exports.find? fun item =>
      item.name = request.functionName && item.kind = .func) = some entry)
    (foundType : VM.functionType artifact.loaded.core entry.index = .ok signature)
    (argumentTypes : argv.map Wasm.Value.type = signature.params)
    (defined : artifact.loaded.core.imports.size ≤ entry.index)
    (foundFunction : artifact.loaded.core.functions[entry.index - artifact.loaded.core.imports.size]? =
      some function)
    (capacity : function.locals.foldl (fun n (length, _) => n + length) argv.size ≤
      ({} : VM.LimitsConfig).locals)
    (execution :
      let wasm := artifact.loaded.core
      let host := contractFrameHost protocol wasm ctx (runChild registry ctx fuel maxChildDepth)
      let locals := function.locals.foldl (fun acc (length, kind) =>
        acc ++ Array.replicate length kind.zero) argv
      VM.Terminates (VM.step wasm host {})
        { frame := { result := signature.result, locals, code := function.body }
          callers := [{ result := signature.result }]
          inst := instanceState
          host := initial } count result final)
    (enough : count ≤ fuel) :
    let finished := (result.mapError vmTrap).bind fun returned =>
      GuestLedger.finishInvocation returned final.host
    runExport registry ctx fuel maxChildDepth ledger request = finished ∧
      Transaction.step (runExport registry ctx fuel maxChildDepth) ledger request =
        match finished with
        | .ok (value, next) => (.ok value, next)
        | .error trap => (.error trap, ledger) := by
  let wasm := artifact.loaded.core
  let host := contractFrameHost protocol wasm ctx (runChild registry ctx fuel maxChildDepth)
  have terminal := execution.run_eq enough
  have atExport := VM.runExportOnInstance_defined wasm host initial request.functionName argv fuel
    {} entry signature function instanceState foundExport foundType argumentTypes defined foundFunction capacity
  dsimp only at atExport
  rw [terminal] at atExport
  have linkedRun := runExport_resolvedWasm registry ctx fuel maxChildDepth ledger request artifact argv
    initial instanceState symbol validName publicName prepared resolved linked instantiated checked
  dsimp only at linkedRun
  rw [atExport] at linkedRun
  dsimp only at linkedRun
  refine ⟨linkedRun, ?_⟩
  cases outcome : (result.mapError vmTrap).bind
      (fun returned => GuestLedger.finishInvocation returned final.host) with
  | error trap => exact Transaction.step_error _ _ _ trap (linkedRun.trans outcome)
  | ok receipt =>
    obtain ⟨invocation, next⟩ := receipt
    exact Transaction.step_ok _ _ _ _ invocation (linkedRun.trans outcome)

def run (registry : Registry protocol) (ctx : GuestLedger.Context) (ledger : GuestLedger.LedgerState)
    (requests : List GuestLedger.Request) (fuel : Nat := 10000) (maxChildDepth : Nat := 32) :
    List (Except Trap GuestLedger.Invocation) × GuestLedger.LedgerState :=
  Transaction.run (runExport registry ctx fuel maxChildDepth) ledger requests

/-- Decoded operations accepted by the host entry point. Each operation starts a
    fresh runtime with its own authorization trackers and base PRNG. -/
inductive HostFunction where
  | invokeContract (address : StrKey.Address) (request : GuestLedger.Request)
  | createContract (preimage : ContractId.Preimage) (executable : ContractTtl.Executable)
      (grants : List (Auth.Tree RuntimeVal))
  | createContractV2 (request : ContractCreation.Request) (grants : List (Auth.Tree RuntimeVal))
  | uploadContractWasm (bytes : ByteArray)

private def startHostFunction (ctx : GuestLedger.Context) (ledger : GuestLedger.LedgerState)
    (grants : List (Auth.Tree RuntimeVal)) : GuestLedger.State :=
  { store := GuestLedger.startStorageFrame ledger.store
    auth := SourceAccountAuth.State.ofGrants ctx.source grants
    objects := #[]
    contractTtl := ledger.contractTtl
    events := #[]
    prngBase := ctx.initialPrng
    prngFrame := none
    classic := ledger.classic }

structure SignedRequest where
  contractId : Auth.ContractId
  functionName : String
  args : List RuntimeVal
  grants : List SignedAuthorization.Grant

structure SignedLedger where
  ledger : GuestLedger.LedgerState
  nonces : AuthNonce.State

private def startSigned (ctx : GuestLedger.Context) (ledger : SignedLedger)
    (grants : List SignedAuthorization.Grant) : Except Trap GuestLedger.State := do
  let signed ← SignedAuthorization.State.ofGrants ctx.source grants ledger.nonces ()
  return { (startHostFunction ctx ledger.ledger []) with signedAuthorization := some signed }

private def commitSigned (result : Except Trap RuntimeVal) (next : GuestLedger.State) :
    Except Trap (GuestLedger.Invocation × SignedLedger) := do
  let (invocation, ledger) := commit (← result) next
  let some signed := next.signedAuthorization | throw SignedAuthorization.internalError
  return (invocation, ⟨ledger, signed.nonces⟩)

private def checkDelegatedClassic (ctx : GuestLedger.Context) : ClassicCheck := fun state id check => do
  ClassicAccountAuth.delegated (← classicContext ctx) state id check

/-- Execute an ordinary contract invocation with ordered source and signed
    authorization entries. Commit account effects and replay protection together. -/
def runSignedExport (registry : Registry protocol) (ctx : GuestLedger.Context)
    (authorization : SignedAuthorization.Context) (fuel maxChildDepth : Nat)
    (ledger : SignedLedger) (request : SignedRequest) :
    Except Trap (GuestLedger.Invocation × SignedLedger) := do
  let _ ← SymbolCodec.validateObject request.functionName.toUTF8
  if request.functionName.startsWith "__" then throw GuestCall.invalidAction
  let initial ← startSigned ctx ledger request.grants
  let (result, next) := runChildFrame registry fuel (checkDelegatedClassic ctx) (maxChildDepth + 1)
    { ctx with signedAuthorization := some authorization } .contract
    ⟨request.contractId, request.functionName, request.args⟩ initial
  commitSigned result next

/-- Execute decoded CreateContractV2, including the signed creation frame and
    any authorizations required by the constructor. -/
def runSignedCreation (registry : Registry protocol) (ctx : GuestLedger.Context)
    (authorization : SignedAuthorization.Context) (fuel maxChildDepth : Nat) (ledger : SignedLedger)
    (request : ContractCreation.Request) (grants : List SignedAuthorization.Grant) :
    Except Trap (GuestLedger.Invocation × SignedLedger) := do
  let initial ← startSigned ctx ledger grants
  let ctx := { ctx with signedAuthorization := some authorization }
  let runFrame := runChildFrame registry fuel (checkDelegatedClassic ctx) maxChildDepth ctx
  let authorize := authorizeFrame ctx (runFrame .primaryAuth)
  let (result, next) := deploy ctx (runFrame .contract) initial request (some authorize)
  commitSigned result next

/-- Execute decoded account authentication as a transaction over the supplied ledger. -/
def runCheckAuth (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (classicCheck : ClassicCheck) (ledger : GuestLedger.LedgerState)
    (request : CheckAuthRequest) : Except Trap (GuestLedger.Invocation × GuestLedger.LedgerState) := do
  let (result, next) := runCheckAuthFrame registry ctx fuel depth classicCheck
    (startHostFunction ctx ledger []) request
  return commit (← result) next

private def runCreation (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel maxChildDepth : Nat) (ledger : GuestLedger.LedgerState)
    (request : ContractCreation.Request) (grants : List (Auth.Tree RuntimeVal)) :
    Except Trap (GuestLedger.Invocation × GuestLedger.LedgerState) := do
  let (result, next) := deploy ctx (runChild registry ctx fuel maxChildDepth)
    (startHostFunction ctx ledger grants) request
  return commit (← result) next

def runHostFunction (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel maxChildDepth : Nat) (ledger : GuestLedger.LedgerState) :
    HostFunction → Except Trap (GuestLedger.Invocation × GuestLedger.LedgerState)
  | .invokeContract (.account _) _ => .error (.hostError 8 8)
  | .invokeContract (.contract id) request =>
    runExport registry { ctx with storage := { ctx.storage with currentContract := id } }
      fuel maxChildDepth ledger request
  | .createContract preimage executable grants =>
    runCreation registry ctx fuel maxChildDepth ledger ⟨preimage, executable, []⟩ grants
  | .createContractV2 request grants => runCreation registry ctx fuel maxChildDepth ledger request grants
  | .uploadContractWasm bytes => do
    let (value, next) ← upload protocol ctx (startHostFunction ctx ledger []) bytes
    return commit value next

def runHostFunctions (registry : Registry protocol) (ctx : GuestLedger.Context)
    (ledger : GuestLedger.LedgerState) (operations : List HostFunction)
    (fuel : Nat := 10000) (maxChildDepth : Nat := 32) :
    List (Except Trap GuestLedger.Invocation) × GuestLedger.LedgerState :=
  Transaction.run (runHostFunction registry ctx fuel maxChildDepth) ledger operations

theorem invoke_contract_dispatch (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (ledger : GuestLedger.LedgerState) (id : Auth.ContractId)
    (request : GuestLedger.Request) :
    runHostFunction registry ctx fuel depth ledger (.invokeContract (.contract id) request) =
      runExport registry { ctx with storage := { ctx.storage with currentContract := id } }
        fuel depth ledger request := rfl

theorem invoke_account_rejected (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (ledger : GuestLedger.LedgerState) (id : Auth.ContractId)
    (request : GuestLedger.Request) :
    runHostFunction registry ctx fuel depth ledger (.invokeContract (.account id) request) =
      .error (.hostError 8 8) := rfl

theorem legacy_create_has_no_constructor_args (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (ledger : GuestLedger.LedgerState) (preimage : ContractId.Preimage)
    (executable : ContractTtl.Executable) (grants : List (Auth.Tree RuntimeVal)) :
    runHostFunction registry ctx fuel depth ledger (.createContract preimage executable grants) =
      runHostFunction registry ctx fuel depth ledger
        (.createContractV2 ⟨preimage, executable, []⟩ grants) := rfl

theorem successful_constructor_commits (ctx : GuestLedger.Context) (runNested : Nested)
    (state staged next : GuestLedger.State) (request : ContractCreation.Request)
    (id : Auth.ContractId) (deployer : StrKey.Address) (salt : BitVec 256)
    (preimage : request.preimage = .fromAddress deployer salt)
    (prepared : stageCreation ctx state request = .ok (id, staged))
    (succeeded : runNested ⟨id, "__constructor", request.constructorArgs⟩ staged = (.ok .void, next)) :
    deploy ctx runNested state request =
      (.ok (.contractAddress id), { next with auth := CreationAuth.finish next.auth request }) := by
  simp [deploy, prepared, preimage, succeeded]

theorem successful_upload_host_function (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (ledger : GuestLedger.LedgerState) (bytes : ByteArray)
    (hash : ContractTtl.Hash) (ttl : ContractTtl.State)
    (uploaded : WasmUpload.upload link protocol ctx.ttlContext ledger.contractTtl bytes =
      .ok (hash, ttl)) :
    runHostFunction registry ctx fuel depth ledger (.uploadContractWasm bytes) =
      .ok (⟨.bytes (Int256Codec.u256_val_to_be_bytes hash), #[]⟩, { ledger with contractTtl := ttl }) := by
  simp [runHostFunction, upload, startHostFunction, uploaded, commit,
    GuestLedger.commit_untouched_storage, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem failed_constructor_restores_state (ctx : GuestLedger.Context) (runNested : Nested)
    (state staged : GuestLedger.State) (request : ContractCreation.Request)
    (id : Auth.ContractId) (deployer : StrKey.Address) (salt : BitVec 256) (failure : Trap)
    (next : GuestLedger.State)
    (preimage : request.preimage = .fromAddress deployer salt)
    (prepared : stageCreation ctx state request = .ok (id, staged))
    (failed : runNested ⟨id, "__constructor", request.constructorArgs⟩ staged = (.error failure, next)) :
    deploy ctx runNested state request =
      (.error (constructorTrap failure), { state with prngBase := next.prngBase }) := by
  simp [deploy, prepared, preimage, failed]

theorem failed_host_function_preserves_ledger (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (ledger : GuestLedger.LedgerState) (operation : HostFunction) (failure : Trap)
    (failed : runHostFunction registry ctx fuel depth ledger operation = .error failure) :
    Transaction.step (runHostFunction registry ctx fuel depth) ledger operation =
      (.error failure, ledger) :=
  Transaction.step_error _ _ _ _ failed

theorem reentry_rejected (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (request : GuestCall.Request) (parent : GuestLedger.State)
    (active : parent.auth.frames.any
      (fun frame => frame.isContractCall && frame.contract == request.contractId) = true) :
    runChild registry ctx fuel (depth + 1) request parent = (.error GuestCall.invalidAction, parent) := by
  simp [runChild, runChildFrame, reentryBlocked, List.any_filter, active]

theorem delegated_reentry_rejected (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (classicCheck : ClassicCheck) (id : Auth.ContractId) (args : List RuntimeVal)
    (parent : GuestLedger.State)
    (active : parent.auth.frames.any (fun frame => frame.isContractCall && frame.contract == id) = true) :
    runChildFrame registry fuel classicCheck (depth + 1) ctx .delegatedAuth
        ⟨id, "__check_auth", args⟩ parent = (.error GuestCall.invalidAction, parent) := by
  simp [runChildFrame, reentryBlocked, List.any_filter, active]

theorem ordinary_frame_rejects_get_delegated_signers
    (runCheck : GuestDelegatedAccountAuth.CheckCallback GuestLedger.State)
    (state : GuestLedger.State) (memory : Option MemoryState) :
    invokeDelegated runCheck .contract ⟨"a", "9", 0⟩ #[] memory state =
      ⟨.error (.hostError 2 6), memory, state⟩ := by
  simp [invokeDelegated,
    GuestDelegatedAccountAuth.get_signers_non_auth_contract]

theorem rollbackChild_keeps_borrowed_auth (parent child : GuestLedger.State) :
    (rollbackChild parent child).delegatedAuth = child.delegatedAuth := rfl

theorem runCheckAuthFrame_restores_scope (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (classicCheck : ClassicCheck) (parent : GuestLedger.State)
    (request : CheckAuthRequest) :
    (runCheckAuthFrame registry ctx fuel depth classicCheck parent request).2.delegatedAuth =
      parent.delegatedAuth := by
  unfold runCheckAuthFrame
  cases request.signers.mapM DelegatedAccountAuth.Tracker.ofSigners <;> rfl

theorem failed_check_auth_preserves_ledger (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (classicCheck : ClassicCheck) (ledger : GuestLedger.LedgerState)
    (request : CheckAuthRequest) (trap : Trap)
    (failed : runCheckAuth registry ctx fuel depth classicCheck ledger request = .error trap) :
    Transaction.step (runCheckAuth registry ctx fuel depth classicCheck) ledger request =
      (.error trap, ledger) :=
  Transaction.step_error _ _ _ _ failed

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

theorem external_reserved_export_rejected (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel depth : Nat) (ledger : GuestLedger.LedgerState) (request : GuestLedger.Request)
    (reserved : request.functionName.startsWith "__" = true)
    {bytes : ByteArray} (valid : SymbolCodec.validateObject request.functionName.toUTF8 = .ok bytes) :
    runExport registry ctx fuel depth ledger request = .error GuestCall.invalidAction := by
  change SymbolCodec.validateObject request.functionName.toByteArray = .ok bytes at valid
  simp [runExport, valid, reserved, Bind.bind, Except.bind]
  rfl

theorem failed_export_rolls_back (registry : Registry protocol) (ctx : GuestLedger.Context)
    (fuel maxChildDepth : Nat) (ledger : GuestLedger.LedgerState) (request : GuestLedger.Request)
    (trap : Trap) (failed : runExport registry ctx fuel maxChildDepth ledger request = .error trap) :
    Transaction.step (runExport registry ctx fuel maxChildDepth) ledger request =
      (.error trap, ledger) :=
  Transaction.step_error _ _ _ _ failed

/-- A successful host entry commits the ledger it returns. A failure keeps the entry ledger. -/
private theorem host_entry_commits_or_preserves
    (registry : Registry protocol) (ctx : GuestLedger.Context) (fuel depth : Nat)
    (ledger : GuestLedger.LedgerState) (operation : HostFunction) :
    Transaction.step (runHostFunction registry ctx fuel depth) ledger operation =
      match runHostFunction registry ctx fuel depth ledger operation with
      | .ok (invocation, next) => (.ok invocation, next)
      | .error trap => (.error trap, ledger) := by
  cases outcome : runHostFunction registry ctx fuel depth ledger operation with
  | ok pair =>
    cases pair
    simp [Transaction.step, outcome]
  | error _ =>
    simp [Transaction.step, outcome]

theorem invoke_contract_commits_or_preserves (registry : Registry protocol)
    (ctx : GuestLedger.Context) (fuel depth : Nat) (ledger : GuestLedger.LedgerState)
    (address : StrKey.Address) (request : GuestLedger.Request) :
    Transaction.step (runHostFunction registry ctx fuel depth) ledger
        (.invokeContract address request) =
      match runHostFunction registry ctx fuel depth ledger (.invokeContract address request) with
      | .ok (invocation, next) => (.ok invocation, next)
      | .error trap => (.error trap, ledger) :=
  host_entry_commits_or_preserves registry ctx fuel depth ledger
    (.invokeContract address request)

theorem create_contract_commits_or_preserves (registry : Registry protocol)
    (ctx : GuestLedger.Context) (fuel depth : Nat) (ledger : GuestLedger.LedgerState)
    (preimage : ContractId.Preimage) (executable : ContractTtl.Executable)
    (grants : List (Auth.Tree RuntimeVal)) :
    Transaction.step (runHostFunction registry ctx fuel depth) ledger
        (.createContract preimage executable grants) =
      match runHostFunction registry ctx fuel depth ledger
          (.createContract preimage executable grants) with
      | .ok (invocation, next) => (.ok invocation, next)
      | .error trap => (.error trap, ledger) :=
  host_entry_commits_or_preserves registry ctx fuel depth ledger
    (.createContract preimage executable grants)

theorem create_contract_v2_commits_or_preserves (registry : Registry protocol)
    (ctx : GuestLedger.Context) (fuel depth : Nat) (ledger : GuestLedger.LedgerState)
    (request : ContractCreation.Request) (grants : List (Auth.Tree RuntimeVal)) :
    Transaction.step (runHostFunction registry ctx fuel depth) ledger
        (.createContractV2 request grants) =
      match runHostFunction registry ctx fuel depth ledger (.createContractV2 request grants) with
      | .ok (invocation, next) => (.ok invocation, next)
      | .error trap => (.error trap, ledger) :=
  host_entry_commits_or_preserves registry ctx fuel depth ledger
    (.createContractV2 request grants)

theorem upload_contract_wasm_commits_or_preserves (registry : Registry protocol)
    (ctx : GuestLedger.Context) (fuel depth : Nat) (ledger : GuestLedger.LedgerState)
    (bytes : ByteArray) :
    Transaction.step (runHostFunction registry ctx fuel depth) ledger
        (.uploadContractWasm bytes) =
      match runHostFunction registry ctx fuel depth ledger (.uploadContractWasm bytes) with
      | .ok (invocation, next) => (.ok invocation, next)
      | .error trap => (.error trap, ledger) :=
  host_entry_commits_or_preserves registry ctx fuel depth ledger (.uploadContractWasm bytes)

end SorobanLean.Host.LinkedLedger
