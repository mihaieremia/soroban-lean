import SorobanLean.SDK.LedgerBindings
import SorobanLean.SDK.Invocation

/-!
Protocol 30 ledger lifecycle at the decoded boundary (soroban-env-host
30.0.0, host/lifecycle.rs). State transitions retain successful effects.
An error discards tentative writes, assuming enclosing frame rollback.
Failed diagnostics, metering, signatures outside default authentication,
XDR marshalling of already-decoded arguments and object identity are excluded.
Constructor, asset and custom account code require supplied dispatch bodies.
-/

namespace SorobanLean.SDK.LifecycleBindings
open SorobanLean.Host LedgerState LedgerBindings

/-- Dispatch must resolve the given contract, method and arguments, including
    missing-constructor policy. Only contracts supporting constructors (22+)
    are in the Wasm creation domain. The callback runs under a pushed frame. -/
abbrev Dispatch := Context → Auth.Invocation RuntimeVal → Invocation.Action RuntimeVal

def nested (mode : ReentryMode) (run : Dispatch) (ctx : Context) (state : State)
    (target : Auth.Invocation RuntimeVal) : Except HostError (RuntimeVal × State) :=
  let action : Invocation.Action RuntimeVal := match mode with
    | .prohibited => Invocation.invoke ctx target (fun child => run child target)
    | .selfAllowed => call .selfAllowed target.contract target.function target.args
        (run (ctx.forContract target.contract) target)
  match action.run state with
  | (.error e, _) => .error e
  | (.ok v, next) => .ok (v, next)

/-- The authentication context is the decoded current frame classification.
    A successful custom check must leave the delegation stack balanced. -/
def delegateAccountAuth (run : Dispatch) (ctx : Context) (state : State)
    (frame : DelegatedAccountAuth.Context) (who : StrKey.Address) : Except HostError State := do
  let (request, entered) ← (DelegatedAccountAuth.enterDelegation frame state.delegatedAuth.head?
    (AddressBindings.addressValue who)).mapError ofDelegatedAuthError
  let pending := {state with delegatedAuth := entered :: state.delegatedAuth.drop 1}
  let (value, checked) ← match request.target with
    | .classicAccount id => do
      let classic := ctx.classic.getD {sequence := ctx.time.sequence}
      pure (← ClassicAccountAuth.delegated classic state.classic id request, pending)
    | .customAccount id => nested .selfAllowed run ctx pending ⟨id, "__check_auth", request.arguments⟩
  let .void := value | throw HostError.unexpectedType
  let top :: rest := checked.delegatedAuth | throw Auth.internalError
  let done ← top.finishDelegation.mapError ofDelegatedAuthError
  return {checked with delegatedAuth := done :: rest}

private def ctorError (e : HostError) : HostError :=
  if e.recoveryCode.isSome then .hostError 2 6 else e

/-- Keep the creation frame active until initialization completes. -/
def create (run : Dispatch) (ctx : Context) (state : State) (request : ContractCreation.Request) :
    Except HostError (StrKey.Address × State) := do
  let authed ← authorizeCreation ctx state request
  let (id, staged) ← stageContractCreation ctx authed request
  let initialized ← match request.preimage with
    | .fromAsset a => do
      let (_, next) ← nested .prohibited run ctx staged ⟨id, "init_asset", [.bytes (ContractId.encodeAsset a)]⟩
      pure next
    | .fromAddress .. => do
      let (value, next) ← (nested .prohibited run ctx staged
        ⟨id, "__constructor", request.constructorArgs⟩).mapError ctorError
      let .void := value | throw HostError.unexpectedType
      pure next
  return (.contract id, finishCreation initialized request)

def createContractWithConstructor (run : Dispatch) (ctx : Context) (state : State)
    (deployer : StrKey.Address) (hash salt : ByteArray) (args : List RuntimeVal) :
    Except HostError (StrKey.Address × State) := do
  let wasm ← hash32 hash
  create run ctx state ⟨.fromAddress deployer (← hash32 salt), .wasm wasm, args⟩

def createContract (run : Dispatch) (ctx : Context) (state : State)
    (deployer : StrKey.Address) (hash salt : ByteArray) : Except HostError (StrKey.Address × State) :=
  createContractWithConstructor run ctx state deployer hash salt []

def createExternalRefContract (run : Dispatch) (ctx : Context) (state : State)
    (deployer owner : StrKey.Address) (tag salt : ByteArray) (args : List RuntimeVal) :
    Except HostError (StrKey.Address × State) := do
  let ref : ContractTtl.RefKey := ⟨AddressBindings.addressValue owner, tag⟩
  create run ctx state ⟨.fromAddress deployer (← hash32 salt), .externalRef ref, args⟩

def createAssetContract (run : Dispatch) (ctx : Context) (state : State) (serialized : ByteArray) :
    Except HostError (StrKey.Address × State) := do
  let asset ← (ContractId.decodeAsset serialized).mapError HostError.ofXdrError
  create run ctx state ⟨.fromAsset asset, .stellarAsset, []⟩

/-- Code-entry extension metadata is external to the shared TTL projection.
    The supplied validator must parse and link the exact bytes for the network
    and return the derived metering extension. The old extension table must
    agree with the live code entries. No Wasm validation theorem is implied. -/
def uploadWasm {Ext : Type} [DecidableEq Ext] (validate : ByteArray → Except HostError Ext)
    (ctx : Context) (state : State) (old : ContractTtl.Hash → Option Ext) (wasm : ByteArray) :
    Except HostError (ByteArray × State × (ContractTtl.Hash → Option Ext)) := do
  if wasm.size ≥ 2^32 then throw (.hostError 8 5)
  let ext ← validate wasm
  let digest := Sha256.digest wasm
  let hash := BitVec.ofNat 256 (Endian.readBE digest)
  let key := ContractTtl.Key.code hash
  let present ← (Host.Storage.hasContractData ctx.ttlContext state.contractTtl
    .persistent key).mapError HostError.ofStorageError
  if present && old hash == some ext then return (digest, state, old)
  let slot := ContractTtl.slot key
  (Host.Storage.enforce ctx.ttlContext slot .readWrite).mapError HostError.ofStorageError
  let next := Host.Storage.updateSlot state.contractTtl slot
    (some ⟨.wasmBytes wasm, some ctx.ttlContext.persistentMinLiveUntil⟩)
  return (digest, {state with contractTtl := next}, fun id => if id = hash then some ext else old id)

private def update (ctx : Context) (state : State) (exec : ContractTtl.Executable) :
    Except HostError State := do
  let refs := effectiveReferences state.store state.contractTtl
  unless ← ContractCreation.executablePresent ctx.ttlContext refs exec do throw (.hostError 3 3)
  let old ← (ContractTtl.loadInstance ctx.ttlContext refs ctx.contractId).mapError
    HostError.ofContractTtlError
  let topics := [.symbol "executable_update".toUTF8, ContractCreation.executableValue old,
    ContractCreation.executableValue exec]
  let events := Host.Events.recordSystem state.events ctx.contractId topics (.vector [])
  let contractTtl ← (Host.Storage.putContractData ctx.ttlContext refs .persistent
    (.instance ctx.contractId) (.instance exec)).mapError HostError.ofStorageError
  return {state with events, contractTtl}

def updateCurrentContractWasm (ctx : Context) (state : State) (hash : ByteArray) :
    Except HostError State := do
  update ctx state (.wasm (← hash32 hash))

def updateCurrentContractExecutableRef (ctx : Context) (state : State)
    (owner : StrKey.Address) (tag : ByteArray) : Except HostError State :=
  update ctx state (.externalRef ⟨AddressBindings.addressValue owner, tag⟩)

/-- A constructor body that returns void commits its effects after unwinding the
    constructor and creation frames. The body runs in the new contract's namespace. -/
theorem constructor_success (run : Dispatch) (ctx : Context) (state authed staged finished : State)
    (request : ContractCreation.Request) (deployer : StrKey.Address) (salt id : ContractTtl.Hash)
    (kind : request.preimage = .fromAddress deployer salt)
    (authorized : authorizeCreation ctx state request = .ok authed)
    (written : stageContractCreation ctx authed request = .ok (id, staged))
    (allowed : checkReentry .prohibited staged.activeFrames id = .ok ())
    (body : let target : Auth.Invocation RuntimeVal := ⟨id, "__constructor", request.constructorArgs⟩
            (run (ctx.forContract id) target).run (pushAuthFrame target staged) =
              (.ok .void, finished)) :
    create run ctx state request = .ok (.contract id, popAuthFrame (popAuthFrame finished)) := by
  have invoked := Invocation.invoke_success (ctx := ctx)
    (target := ⟨id, "__constructor", request.constructorArgs⟩)
    (body := fun child => run child ⟨id, "__constructor", request.constructorArgs⟩)
    (finished := finished) (state := staged) (value := .void) allowed body
  simp [create, authorized, written, kind, nested, invoked, Bind.bind, Except.bind, Except.mapError,
    Pure.pure, Except.pure, finishCreation, ContractCreation.Request.deployer]

theorem constructor_error (run : Dispatch) (ctx : Context) (state authed staged : State)
    (request : ContractCreation.Request) (deployer : StrKey.Address) (salt id : ContractTtl.Hash)
    (err : HostError) (recoverable : err.recoveryCode.isSome = true)
    (kind : request.preimage = .fromAddress deployer salt)
    (authorized : authorizeCreation ctx state request = .ok authed)
    (written : stageContractCreation ctx authed request = .ok (id, staged))
    (failed : nested .prohibited run ctx staged ⟨id, "__constructor", request.constructorArgs⟩ =
      .error err) : create run ctx state request = .error (.hostError 2 6) := by
  simp [create, authorized, written, kind, failed, Bind.bind, Except.bind, Except.mapError,
    ctorError, recoverable]

theorem rejected_upload {Ext : Type} [DecidableEq Ext] (validate : ByteArray → Except HostError Ext)
    (ctx : Context) (state : State) (old : ContractTtl.Hash → Option Ext) (wasm : ByteArray)
    (err : HostError) (fits : wasm.size < 2^32) (bad : validate wasm = .error err) :
    uploadWasm validate ctx state old wasm = .error err := by
  simp [uploadWasm, Nat.not_le.mpr fits, bad, Bind.bind, Except.bind]

end SorobanLean.SDK.LifecycleBindings
#assert_module_standard_axioms
