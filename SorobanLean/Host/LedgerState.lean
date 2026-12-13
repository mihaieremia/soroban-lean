import SorobanLean.Host.AddressExecutable
import SorobanLean.Host.Events
import SorobanLean.Host.SacClassic
import SorobanLean.Host.SignedAuthorization
import SorobanLean.Host.Transaction

namespace SorobanLean.Host.LedgerState

abbrev Store := Storage.State Auth.ContractId RuntimeVal RuntimeVal
abbrev StorageContext := Storage.Context Auth.ContractId RuntimeVal

def defaultTime : Storage.LedgerTime := { sequence := 0, maxLiveUntil := 6311999 }

def nonceContract : StrKey.Address → Auth.ContractId | .account id => id | .contract id => id

def nonceKeyVal (key : AuthNonce.Key) : RuntimeVal :=
  .vector [.symbol "LedgerKeyNonce".toUTF8,
    (match key.address with | .account id => .address id | .contract id => .contractAddress id),
    .u64 key.nonce]

def nonceSlot (key : AuthNonce.Key) : Storage.Slot Auth.ContractId RuntimeVal :=
  ⟨nonceContract key.address, .temporary, nonceKeyVal key⟩

theorem nonceSlot_durability (key : AuthNonce.Key) : (nonceSlot key).durability = .temporary := rfl

theorem nonceSlot_injective {k₁ k₂ : AuthNonce.Key} (h : nonceSlot k₁ = nonceSlot k₂) : k₁ = k₂ := by
  rcases k₁ with ⟨a₁, n₁⟩; rcases k₂ with ⟨a₂, n₂⟩
  cases a₁ <;> cases a₂ <;> simp [nonceSlot, nonceKeyVal, nonceContract] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> rfl

structure Context where
  storage : StorageContext
  time : Storage.LedgerTime := defaultTime
  source : SourceAccountAuth.Account
  ttlContext : ContractTtl.Context := {
    currentContract := ()
    footprint := fun _ => none
    temporaryMinLiveUntil := 0
    persistentMinLiveUntil := 0
  }
  /-- Ledger metadata for getters. Construct via `Context.ofLedgerInfo` so time and TTL bounds match. -/
  ledgerInfo : Option LedgerContext.Info := none
  executableAccounts : AddressExecutable.Accounts := fun _ => .ok false
  classic : Option SacClassic.Context := none
  signedAuthorization : Option SignedAuthorization.Context := none

def Context.contractId (ctx : Context) : Auth.ContractId := ctx.storage.currentContract

def Context.Consistent (ctx : Context) : Prop :=
  ctx.ttlContext.temporaryMinLiveUntil = ctx.storage.temporaryMinLiveUntil ∧
  ctx.ttlContext.persistentMinLiveUntil = ctx.storage.persistentMinLiveUntil ∧
  (∀ info, ctx.ledgerInfo = some info →
    ctx.time.sequence = ⟨info.sequence⟩ ∧
    LedgerContext.checkedLiveUntilLedger info.sequence info.maxEntryTtl =
      some ctx.time.maxLiveUntil.toBitVec) ∧
  (∀ sa, ctx.signedAuthorization = some sa →
    sa.time = ctx.time ∧
    sa.nonceContext.temporaryMinLiveUntil = ctx.storage.temporaryMinLiveUntil ∧
    (∀ info, ctx.ledgerInfo = some info → sa.network = info.networkId)) ∧
  (∀ cc, ctx.classic = some cc → cc.sequence = ctx.time.sequence)

/-- Construct a coupled `LedgerState.Context` from `LedgerContext.Info` so `time`,
`ttlContext`, `classic`, `signedAuthorization`, and `ledgerInfo` cannot drift. -/
def Context.ofLedgerInfo (info : LedgerContext.Info) (currentContract : Auth.ContractId)
    (source : SourceAccountAuth.Account)
    (footprint : Storage.Slot Auth.ContractId RuntimeVal → Option Storage.Access := fun _ => none)
    (ttlFootprint : ContractTtl.Slot → Option Storage.Access := fun _ => none)
    (temporaryMinLiveUntil persistentMinLiveUntil : UInt32 := ⟨info.sequence⟩)
    (executableAccounts : AddressExecutable.Accounts := fun _ => .ok false)
    (classic : Option SacClassic.Context := none)
    (withSignedAuth : Bool := true) : Except HostError Context := do
  let some deadline := LedgerContext.checkedLiveUntilLedger info.sequence info.maxEntryTtl
    | throw (.hostError 2 7)
  let time : Storage.LedgerTime := { sequence := ⟨info.sequence⟩, maxLiveUntil := ⟨deadline⟩ }
  let storage : StorageContext :=
    { currentContract, footprint, temporaryMinLiveUntil, persistentMinLiveUntil }
  let ttlContext : ContractTtl.Context :=
    { currentContract := (), footprint := ttlFootprint, temporaryMinLiveUntil, persistentMinLiveUntil }
  let nonceContext : AuthNonce.Context := {
    currentContract := (), footprint := fun s => footprint (nonceSlot s.key),
    temporaryMinLiveUntil, persistentMinLiveUntil
  }
  let signedAuthorization := if withSignedAuth then some { network := info.networkId, time, nonceContext } else none
  let classic := classic.map fun c => { c with sequence := ⟨info.sequence⟩ }
  return { storage, time, source, ttlContext, ledgerInfo := some info, executableAccounts, classic, signedAuthorization }

theorem Context.ofLedgerInfo_consistent (info : LedgerContext.Info)
    (currentContract : Auth.ContractId) (source : SourceAccountAuth.Account)
    (footprint : Storage.Slot Auth.ContractId RuntimeVal → Option Storage.Access)
    (ttlFootprint : ContractTtl.Slot → Option Storage.Access)
    (tempMin persMin : UInt32) (executableAccounts : AddressExecutable.Accounts)
    (classic : Option SacClassic.Context) (withSignedAuth : Bool)
    {ctx : Context}
    (ok : Context.ofLedgerInfo info currentContract source footprint ttlFootprint
      tempMin persMin executableAccounts classic withSignedAuth = .ok ctx) :
    ctx.Consistent := by
  unfold Context.ofLedgerInfo at ok
  cases hDead : LedgerContext.checkedLiveUntilLedger info.sequence info.maxEntryTtl with
  | none => simp [hDead, throw, throwThe, MonadExceptOf.throw] at ok
  | some deadline =>
    simp only [hDead, Pure.pure, Except.pure, Except.ok.injEq] at ok; subst ctx
    refine ⟨rfl, rfl, fun i hi => by cases hi; exact ⟨rfl, hDead⟩, fun sa hsa => ?_, fun cc hcc => ?_⟩
    · cases withSignedAuth <;> simp at hsa; subst sa; exact ⟨rfl, rfl, fun i hi => by cases hi; rfl⟩
    · cases classic <;> simp at hcc; cases hcc; rfl

def Context.networkId (ctx : Context) : Except HostError ContractId.NetworkId :=
  match ctx.ledgerInfo, ctx.signedAuthorization with
  | some info, _ => .ok info.networkId
  | none, some sa => .ok sa.network
  | none, none => .error (.hostError 2 7)

structure State where
  store : Store
  auth : SourceAccountAuth.State
  contractTtl : ContractTtl.State
  events : Events.Buffer
  classic : SacClassic.State := {}
  delegatedAuth : DelegatedAccountAuth.Stack := []
  signedAuthorization : Option (SignedAuthorization.State Unit) := none

def ofAuthError : SourceAccountAuth.Error → HostError
  | .invalidAction => .hostError 9 6 | .internalError => .hostError 2 7

def ofDelegatedAuthError : DelegatedAccountAuth.Error → HostError := DelegatedAccountAuth.Error.toHostError

def refOfSlot (slot : Storage.Slot ContractTtl.Hash RuntimeVal) : Option ContractTtl.RefKey :=
  match slot.durability, slot.key with
  | .persistent, .executableTag tag => some ⟨.contractAddress slot.contract, tag⟩
  | _, _ => none

def slotOfRef (reference : ContractTtl.RefKey) :
    Option (Storage.Slot ContractTtl.Hash RuntimeVal) :=
  match reference.owner with
  | .contractAddress contract => some ⟨contract, .persistent, .executableTag reference.tag⟩
  | _ => none

/-- The shared reference entry is visible to storage under its owner's persistent tag key. -/
def projectStorage (ledger : ContractTtl.State) (store : Store) : Store :=
  fun slot =>
    match refOfSlot slot with
    | none => store slot
    | some reference =>
      match ledger (ContractTtl.slot (.reference reference)) with
      | some ⟨.reference bytes, ttl⟩ => some ⟨.bytes bytes, ttl⟩
      | _ => store slot

private def encodePayload : RuntimeVal → ContractTtl.Payload
  | .bytes bytes => .reference bytes | _ => .other

/-- Reconcile the reference view after a successful operation. -/
def projectReferences (store : Store) (ledger : ContractTtl.State) : ContractTtl.State :=
  fun slot =>
    match slot.durability, slot.key with
    | .persistent, .reference reference =>
      match slotOfRef reference with
      | some dataSlot =>
        match store dataSlot with
        | some entry => some ⟨encodePayload entry.value, entry.liveUntilLedger⟩
        | none => ledger slot
      | none => ledger slot
    | _, _ => ledger slot

def effectiveReferences (store : Store) (ledger : ContractTtl.State) : ContractTtl.State :=
  projectReferences (projectStorage ledger store) ledger

/-! ## Unified Storage, TTL, and Contract Creation Staging -/

def putContractData (ctx : Context) (state : State) (durability : Storage.Durability)
    (key value : RuntimeVal) : Except HostError State := do
  let store ← (ContractTtl.putContractDataVal ctx.storage state.store ctx.ttlContext
    state.contractTtl durability key value).mapError HostError.ofContractTtlError
  return { state with store, contractTtl := projectReferences store state.contractTtl }

def delContractData (ctx : Context) (state : State) (durability : Storage.Durability)
    (key : RuntimeVal) : Except HostError State := do
  let store ← (ContractTtl.delContractDataVal ctx.storage state.store durability key).mapError
    HostError.ofContractTtlError
  return { state with store }

def extendInstanceTtl (ctx : Context) (state : State) (contractId : Auth.ContractId)
    (threshold target : UInt32) : Except HostError State := do
  let refs := effectiveReferences state.store state.contractTtl
  let contractTtl ← (ContractTtl.extendBoth ctx.ttlContext refs ctx.time contractId
    threshold target).mapError HostError.ofContractTtlError
  return { state with contractTtl, store := projectStorage contractTtl state.store }

def extendInstanceTtlV2 (ctx : Context) (state : State) (contractId : Auth.ContractId)
    (scope : ContractTtl.Scope) (target minExtension maxExtension : UInt32) :
    Except HostError State := do
  let refs := effectiveReferences state.store state.contractTtl
  let contractTtl ← (ContractTtl.extendV2 ctx.ttlContext refs ctx.time contractId
    scope target minExtension maxExtension).mapError HostError.ofContractTtlError
  return { state with contractTtl, store := projectStorage contractTtl state.store }

def stageContractCreation (ctx : Context) (state : State) (request : ContractCreation.Request) :
    Except HostError (ContractTtl.Hash × State) := do
  let network ← ctx.networkId
  let refs := effectiveReferences state.store state.contractTtl
  let (id, contractTtl) ← ContractCreation.stage network ctx.ttlContext refs request
  return (id, { state with contractTtl })

theorem stageContractCreation_preserves_other_instances (ctx : Context) (state next : State)
    (request : ContractCreation.Request) (id otherId : ContractTtl.Hash)
    (unrelated : otherId ≠ id)
    (ok : stageContractCreation ctx state request = .ok (id, next)) :
    next.contractTtl (ContractTtl.slot (.instance otherId)) =
      (effectiveReferences state.store state.contractTtl) (ContractTtl.slot (.instance otherId)) := by
  obtain ⟨net, _, ok⟩ := successfulBind ok
  obtain ⟨⟨_, _⟩, hStage, hDone⟩ := successfulBind ok
  cases hDone
  exact ContractCreation.stage_preserves_other_instances net ctx.ttlContext _ _ request _ otherId unrelated hStage

/-! ## Unified Authorization Dispatch -/

structure AuthEffects where
  store : Store
  classic : SacClassic.State
  delegatedAuth : DelegatedAccountAuth.Stack
  contractTtl : ContractTtl.State
  events : Events.Buffer

abbrev AccountAuth := SignedAuthorization.Authenticate AuthEffects

def defaultAccountAuth (ctx : Context) : AccountAuth := fun saState check =>
  match check.address with
  | .account id => do
    let classicCtx := ctx.classic.getD { sequence := ctx.time.sequence }
    ClassicAccountAuth.check classicCtx saState.effects.classic id check.payload check.signature
    return saState
  | .contract _ => throw Auth.invalidAction

private def packEffects (state : State) : AuthEffects :=
  ⟨state.store, state.classic, state.delegatedAuth, state.contractTtl, state.events⟩

private def unpackState (base : State) (sa : SignedAuthorization.State AuthEffects)
    (store : Store := sa.effects.store) : State :=
  { base with
    store
    classic := sa.effects.classic
    delegatedAuth := sa.effects.delegatedAuth
    contractTtl := sa.effects.contractTtl
    events := sa.effects.events
    signedAuthorization := some (sa.withEffects ()) }

private def authorizeSource (state : State) (address : StrKey.Address) (args : Auth.Args RuntimeVal) :
    Except HostError State :=
  let auth := match address with
    | .account id => SourceAccountAuth.authorize state.auth id args
    | .contract id => SourceAccountAuth.authorizeContract state.auth id args
  (auth.mapError ofAuthError).map fun auth => { state with auth }

/-- Unified host authorization dispatch (`authorize_address`), routing through
`SignedAuthorization` (with temporary `LedgerKeyNonce` storage sync) when `signedAuthorization`
is present, or falling back to `SourceAccountAuth` when `none`. -/
def authorizeAddress (ctx : Context) (state : State) (address : StrKey.Address)
    (args : Auth.Args RuntimeVal := .current)
    (authenticate : Option AccountAuth := none) : Except HostError State :=
  match state.signedAuthorization with
  | none =>
    let auth := match address with
      | .account id => SourceAccountAuth.authorize state.auth id args
      | .contract id => SourceAccountAuth.authorizeContract state.auth id args
    (auth.mapError ofAuthError).map fun auth => { state with auth }
  | some sa => do
    let some saCtx := ctx.signedAuthorization | throw (.hostError 2 7)
    let authFn := authenticate.getD (defaultAccountAuth ctx)
    let decision ← SignedAuthorization.authorizeBeforeNonce saCtx authFn (sa.withEffects (packEffects state))
      address args
    match decision with
    | .ready nextSa => return unpackState state nextSa
    | .consume nextSa index tracker key expiration =>
      let finishedSa ← SignedAuthorization.Decision.finish saCtx
        (.consume nextSa index tracker key expiration)
      let slot := nonceSlot key
      (Storage.enforce ctx.storage slot .readWrite).mapError HostError.ofStorageError
      if (finishedSa.effects.store slot).isSome then throw AuthNonce.existingNonce
      let store := Storage.updateSlot finishedSa.effects.store slot
        (some ⟨.void, some (max expiration ctx.storage.temporaryMinLiveUntil)⟩)
      return unpackState state finishedSa store

def authorizeAddressOpt (ctx : Option Context) (state : State) (address : StrKey.Address)
    (args : Auth.Args RuntimeVal := .current)
    (authenticate : Option AccountAuth := none) : Except HostError State :=
  match state.signedAuthorization, ctx with
  | none, _ =>
    let auth := match address with
      | .account id => SourceAccountAuth.authorize state.auth id args
      | .contract id => SourceAccountAuth.authorizeContract state.auth id args
    (auth.mapError ofAuthError).map fun auth => { state with auth }
  | some _, some c => authorizeAddress c state address args authenticate
  | some _, none => .error (.hostError 2 7)

def pushAuthFrame (invocation : Auth.Invocation RuntimeVal) (state : State) : State :=
  { state with
    auth := state.auth.pushFrame invocation
    signedAuthorization := state.signedAuthorization.map (·.pushFrame invocation) }

def popAuthFrame (state : State) : State :=
  { state with
    auth := state.auth.popFrame
    signedAuthorization := state.signedAuthorization.map SignedAuthorization.State.popFrame }

def State.activeFrames (state : State) : List (Auth.Invocation RuntimeVal) :=
  match state.signedAuthorization with
  | some sa => sa.frames
  | none => state.auth.frames

def authorizeCreation (ctx : Context) (state : State) (request : ContractCreation.Request)
    (authenticate : Option AccountAuth := none) : Except HostError State :=
  CreationAuth.authorizeWith pushAuthFrame
    (fun s who => authorizeAddress ctx s (.account who) .current authenticate)
    (fun s who => authorizeAddress ctx s (.contract who) .current authenticate)
    state request

def finishCreation (state : State) (request : ContractCreation.Request) : State :=
  if request.deployer.isSome then popAuthFrame state else state

def createContract (ctx : Context) (state : State) (request : ContractCreation.Request)
    (authenticate : Option AccountAuth := none) : Except HostError (ContractTtl.Hash × State) := do
  let authed ← authorizeCreation ctx state request authenticate
  let (id, staged) ← stageContractCreation ctx authed request
  return (id, finishCreation staged request)

/-! ## Cross-Contract Reentrancy, Calls, and Atomic Rollback -/

inductive ReentryMode where
  | prohibited
  | selfAllowed
  deriving DecidableEq, Repr

private def firstContractIndex (contractId : Auth.ContractId) :
    List (Auth.Invocation RuntimeVal) → Option Nat
  | [] => none
  | frame :: rest =>
    if frame.contract == contractId then some 0
    else (firstContractIndex contractId rest).map (· + 1)

/-- Reentry distance across active contract frames (ignoring `CreateContractHostFn` frames). -/
def reentryDistance (frames : List (Auth.Invocation RuntimeVal))
    (contractId : Auth.ContractId) : Option Nat :=
  firstContractIndex contractId (frames.filter Auth.Invocation.isContractCall)

def checkReentry (mode : ReentryMode) (frames : List (Auth.Invocation RuntimeVal))
    (contractId : Auth.ContractId) : Except HostError Unit :=
  match mode, reentryDistance frames contractId with
  | _, none => .ok ()
  | .selfAllowed, some 0 => .ok ()
  | _, some _ => .error (.hostError 2 6)

/-- Roll back child storage, TTL, classic state, delegated auth, and auth snapshot,
expire child-scoped invoker grants, and mark child events `inSuccessfulCall := false`. -/
def rollbackChild (savepoint failed : State) : State :=
  { savepoint with
    auth := savepoint.auth.afterFailedChild
    signedAuthorization := savepoint.signedAuthorization.map SignedAuthorization.State.afterFailedChild
    events := Events.Buffer.rollback failed.events savepoint.events.size }

def call (mode : ReentryMode) (calleeId : Auth.ContractId) (func : String)
    (args : List RuntimeVal) (body : ExceptT HostError (StateM State) RuntimeVal)
    (state : State) : Except HostError RuntimeVal × State :=
  match checkReentry mode state.activeFrames calleeId with
  | .error err => (.error err, state)
  | .ok () =>
    let pushed := pushAuthFrame ⟨calleeId, func, args⟩ state
    let (res, childState) := body.run pushed
    match res with
    | .ok val => (.ok val, popAuthFrame childState)
    | .error err => (.error err, rollbackChild state childState)

def tryCall (calleeId : Auth.ContractId) (func : String)
    (args : List RuntimeVal) (body : ExceptT HostError (StateM State) RuntimeVal)
    (state : State) : Except HostError RuntimeVal × State :=
  match call .prohibited calleeId func args body state with
  | (.ok val, next) => (.ok val, next)
  | (.error err, rolledBack) =>
    match HostError.recoveryCode err with
    | some scErr => (.ok (.error scErr), rolledBack)
    | none => (.error err, rolledBack)

def liftExcept {α : Type} (fn : State → Except HostError (α × State)) :
    ExceptT HostError (StateM State) α := fun state =>
  match fn state with
  | .ok (val, next) => (.ok val, next)
  | .error err => (.error err, state)

def runTx {β : Type} (body : ExceptT HostError (StateM State) β) (state : State) :
    Except HostError β × State :=
  match body.run state with
  | (.ok val, next) => (.ok val, next)
  | (.error err, failed) => (.error err, rollbackChild state failed)

/-- Execute a contract action atomically against `State`. On failure, all storage,
auth, TTL, event, and classic ledger changes roll back to the input state. -/
def runAtomic (invoke : State → α → Except HostError (β × State)) (state : State) (request : α) :
    Except HostError β × State :=
  Transaction.step invoke state request

theorem runAtomic_error {invoke : State → α → Except HostError (β × State)}
    {state : State} {request : α} {error : HostError}
    (failed : invoke state request = .error error) :
    runAtomic invoke state request = (.error error, state) :=
  Transaction.step_error invoke state request error failed

theorem runAtomic_ok {invoke : State → α → Except HostError (β × State)}
    {state next : State} {request : α} {value : β}
    (succeeded : invoke state request = .ok (value, next)) :
    runAtomic invoke state request = (.ok value, next) :=
  Transaction.step_ok invoke state next request value succeeded

/-- Execute a sequence of contract/adversarial invocations; any failing step rolls
back cleanly without disturbing state invariants proved across single steps. -/
def runSequence (invoke : State → α → Except HostError (β × State))
    (state : State) (requests : List α) : List (Except HostError β) × State :=
  Transaction.run invoke state requests

theorem runSequence_preserves (invoke : State → α → Except HostError (β × State))
    (invariant : State → Prop)
    (preserves : ∀ state request value next,
      invariant state → invoke state request = .ok (value, next) → invariant next)
    (state : State) (initial : invariant state) (requests : List α) :
    invariant (runSequence invoke state requests).2 :=
  Transaction.run_preserves invoke invariant preserves state initial requests

/-! ## Regression Theorems: Auth Unification, Storage/Creation Rollback, Reentrancy & Events -/

private theorem authorizeAddress_none {ctx state addr args auth} (h : state.signedAuthorization = none) :
    authorizeAddress ctx state addr args auth = authorizeSource state addr args := by
  unfold authorizeAddress authorizeSource; cases state; cases h; rfl

private theorem authorizeAddressOpt_none {ctx state addr args auth} (h : state.signedAuthorization = none) :
    authorizeAddressOpt ctx state addr args auth = authorizeSource state addr args := by
  unfold authorizeAddressOpt authorizeSource; cases state; cases h; cases ctx <;> rfl

private theorem authorizeSource_wrong_account {state : State} {who : SourceAccountAuth.Account}
    {args : Auth.Args RuntimeVal} (nonempty : state.auth.frames ≠ []) (wrong : who ≠ state.auth.source) :
    authorizeSource state (.account who) args = .error (.hostError 9 6) := by
  simp [authorizeSource, SourceAccountAuth.authorize_wrong_source nonempty wrong,
    Except.mapError, Except.map, ofAuthError]

theorem authorizeAddress_source_wrong_account (ctx : Context) (state : State)
    (who : SourceAccountAuth.Account) (args : Auth.Args RuntimeVal)
    (noSigned : state.signedAuthorization = none)
    (nonempty : state.auth.frames ≠ []) (wrong : who ≠ state.auth.source) :
    authorizeAddress ctx state (.account who) args = .error (.hostError 9 6) :=
  (authorizeAddress_none noSigned).trans (authorizeSource_wrong_account nonempty wrong)

theorem authorizeAddressOpt_source_wrong_account (ctx : Option Context) (state : State)
    (who : SourceAccountAuth.Account) (args : Auth.Args RuntimeVal)
    (noSigned : state.signedAuthorization = none)
    (nonempty : state.auth.frames ≠ []) (wrong : who ≠ state.auth.source) :
    authorizeAddressOpt ctx state (.account who) args = .error (.hostError 9 6) :=
  (authorizeAddressOpt_none noSigned).trans (authorizeSource_wrong_account nonempty wrong)

private theorem authorizeSource_preserves_fields {state next : State} {addr : StrKey.Address}
    {args : Auth.Args RuntimeVal} (ok : authorizeSource state addr args = .ok next) :
    next.store = state.store ∧ next.classic = state.classic ∧ next.events = state.events := by
  obtain ⟨_, _, rfl⟩ := map_eq_ok ok; exact ⟨rfl, rfl, rfl⟩

theorem authorizeAddress_source_preserves_store {ctx : Context} {state next : State}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal} {authenticate : Option AccountAuth}
    (noSigned : state.signedAuthorization = none)
    (ok : authorizeAddress ctx state addr args authenticate = .ok next) :
    next.store = state.store :=
  (authorizeSource_preserves_fields (authorizeAddress_none noSigned ▸ ok)).1

theorem authorizeAddressOpt_source_preserves_store {ctx : Option Context} {state next : State}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal} {authenticate : Option AccountAuth}
    (noSigned : state.signedAuthorization = none)
    (ok : authorizeAddressOpt ctx state addr args authenticate = .ok next) :
    next.store = state.store :=
  (authorizeSource_preserves_fields (authorizeAddressOpt_none noSigned ▸ ok)).1

private theorem authorizeSource_frames {state next : State} {addr : StrKey.Address}
    {args : Auth.Args RuntimeVal} (noSigned : state.signedAuthorization = none)
    (ok : authorizeSource state addr args = .ok next) :
    next.activeFrames = state.activeFrames := by
  obtain ⟨auth, mapped, rfl⟩ := map_eq_ok ok
  have ran := mapError_eq_ok mapped
  simp only [State.activeFrames, noSigned]
  cases addr with
  | account id =>
    obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := SourceAccountAuth.authorize_consumes_first ran
    rfl
  | contract id =>
    change SourceAccountAuth.authorizeContract state.auth id args = .ok auth at ran
    unfold SourceAccountAuth.authorizeContract at ran
    split at ran
    · contradiction
    · split at ran <;> cases ran
      rfl

private theorem defaultAccountAuth_identity {ctx : Context}
    {pending checked : SignedAuthorization.State AuthEffects} {req : SignedAuthorization.Check}
    (hDef : defaultAccountAuth ctx pending req = .ok checked) :
    checked = pending := by
  cases hAddr : req.address with
  | contract _ => simp [defaultAccountAuth, hAddr, throw, throwThe, MonadExceptOf.throw] at hDef
  | account id =>
    simp only [defaultAccountAuth, hAddr, Bind.bind, Except.bind] at hDef
    cases hChk : ClassicAccountAuth.check (ctx.classic.getD { sequence := ctx.time.sequence })
        pending.effects.classic id req.payload req.signature <;>
      simp [hChk, Pure.pure, Except.pure] at hDef
    cases hDef; rfl

private theorem authorizeAddress_default_summary {ctx : Context} {state next : State}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    (ok : authorizeAddress ctx state addr args none = .ok next) :
    next.classic = state.classic ∧ next.events = state.events ∧ next.activeFrames = state.activeFrames ∧
      ∀ slot, (∀ key, slot ≠ nonceSlot key) → next.store slot = state.store slot := by
  cases hSA : state.signedAuthorization with
  | none =>
    obtain ⟨hStore, hClassic, hEvents⟩ := authorizeSource_preserves_fields (authorizeAddress_none hSA ▸ ok)
    exact ⟨hClassic, hEvents, authorizeSource_frames hSA (authorizeAddress_none hSA ▸ ok), fun slot _ => congrFun hStore slot⟩
  | some sa =>
    unfold authorizeAddress at ok; rw [hSA] at ok
    cases hCtx : ctx.signedAuthorization with
    | none => simp [hCtx, throw, throwThe, MonadExceptOf.throw] at ok
    | some saCtx =>
      simp only [hCtx, Option.getD, Bind.bind, Except.bind] at ok
      cases hDec : SignedAuthorization.authorizeBeforeNonce saCtx (defaultAccountAuth ctx)
          (sa.withEffects (packEffects state)) addr args with
      | error => simp [hDec] at ok
      | ok decision =>
        rw [hDec] at ok
        have preserveEff : ∀ {finalSa}, SignedAuthorization.Decision.finish saCtx decision = .ok finalSa →
            finalSa.effects = packEffects state ∧ finalSa.frames = sa.frames := fun {finalSa} hFin =>
          let hFull : SignedAuthorization.authorize saCtx (defaultAccountAuth ctx)
              (sa.withEffects (packEffects state)) addr args = .ok finalSa := by
            simp [SignedAuthorization.authorize, hDec, hFin, Bind.bind, Except.bind]
          ⟨SignedAuthorization.authorize_preserves_effects hFull (fun _ _ _ h =>
             congrArg SignedAuthorization.State.effects (defaultAccountAuth_identity h)),
           SignedAuthorization.authorize_preserves_frames hFull (fun _ _ _ h =>
             congrArg SignedAuthorization.State.frames (defaultAccountAuth_identity h))⟩
        cases decision with
        | ready nextSa =>
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at ok; subst next
          obtain ⟨hEff, hFrames⟩ := preserveEff (finalSa := nextSa) rfl
          simp [unpackState, hEff, packEffects, SignedAuthorization.State.withEffects,
            State.activeFrames, hFrames, hSA]
        | consume nextSa index tracker key expiration =>
          simp only at ok
          cases hFin : SignedAuthorization.Decision.finish saCtx (.consume nextSa index tracker key expiration) with
          | error => simp [hFin] at ok
          | ok finishedSa =>
            obtain ⟨hEff, hFrames⟩ := preserveEff hFin
            simp only [hFin, Except.mapError] at ok
            cases hEnf : Storage.enforce ctx.storage (nonceSlot key) .readWrite <;> simp [hEnf] at ok
            split at ok <;> simp [throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure] at ok
            subst next
            refine ⟨by simp [unpackState, hEff, packEffects, SignedAuthorization.State.withEffects],
              by simp [unpackState, hEff, packEffects, SignedAuthorization.State.withEffects],
              by simp [unpackState, State.activeFrames, hSA, SignedAuthorization.State.withEffects, hFrames],
              fun slot nonNonce => ?_⟩
            change Storage.updateSlot finishedSa.effects.store (nonceSlot key) _ slot = state.store slot
            rw [Storage.update_slot_other _ _ _ _ (nonNonce key), hEff]; rfl

theorem authorizeAddress_default_preserves {ctx : Context} {state next : State}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    (ok : authorizeAddress ctx state addr args none = .ok next) :
    next.classic = state.classic ∧
      ∀ slot, (∀ key, slot ≠ nonceSlot key) → next.store slot = state.store slot :=
  let h := authorizeAddress_default_summary ok; ⟨h.1, h.2.2.2⟩

theorem authorizeAddress_preserves_frames {ctx : Context} {state next : State}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    (ok : authorizeAddress ctx state addr args none = .ok next) :
    next.activeFrames = state.activeFrames :=
  (authorizeAddress_default_summary ok).2.2.1

theorem authorizeAddress_preserves_events {ctx : Context} {state next : State}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    (ok : authorizeAddress ctx state addr args none = .ok next) :
    next.events = state.events :=
  (authorizeAddress_default_summary ok).2.1

theorem authorizeAddress_preserves_non_nonce_slots {ctx : Context} {state next : State}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    (ok : authorizeAddress ctx state addr args none = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (nonNonce : ∀ key, slot ≠ nonceSlot key) :
    next.store slot = state.store slot :=
  (authorizeAddress_default_preserves ok).2 slot nonNonce

theorem authorizeAddressOpt_default_preserves {ctx : Option Context} {state next : State}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    (ok : authorizeAddressOpt ctx state addr args none = .ok next) :
    next.classic = state.classic ∧
      ∀ slot, (∀ key, slot ≠ nonceSlot key) → next.store slot = state.store slot := by
  cases hSA : state.signedAuthorization with
  | none =>
    obtain ⟨hStore, hClassic, _⟩ := authorizeSource_preserves_fields (authorizeAddressOpt_none hSA ▸ ok)
    exact ⟨hClassic, fun slot _ => congrFun hStore slot⟩
  | some sa =>
    cases ctx with
    | none => simp [authorizeAddressOpt, hSA] at ok
    | some c =>
      simp only [authorizeAddressOpt, hSA] at ok
      exact authorizeAddress_default_preserves ok

theorem authorizeAddressOpt_preserves_non_nonce_slots {ctx : Option Context} {state next : State}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    (ok : authorizeAddressOpt ctx state addr args none = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (nonNonce : ∀ key, slot ≠ nonceSlot key) :
    next.store slot = state.store slot :=
  (authorizeAddressOpt_default_preserves ok).2 slot nonNonce

/-! ### BUG-3.1 Regression: Failed Creation After Storage Write Restores Both `store` and `contractTtl` -/

def putAndStageContract (ctx : Context) (state : State) (durability : Storage.Durability)
    (request : RuntimeVal × RuntimeVal × ContractCreation.Request) :
    Except HostError (ContractTtl.Hash × State) := do
  let written ← putContractData ctx state durability request.1 request.2.1
  stageContractCreation ctx written request.2.2

theorem failed_creation_after_write_restores_both (ctx : Context) (state : State)
    (durability : Storage.Durability) (key value : RuntimeVal)
    (request : ContractCreation.Request) (err : HostError)
    (fails : putAndStageContract ctx state durability (key, value, request) = .error err) :
    runAtomic (fun s req => putAndStageContract ctx s durability req) state (key, value, request) =
        (.error err, state) ∧
      (runAtomic (fun s req => putAndStageContract ctx s durability req) state (key, value, request)).2.store =
        state.store ∧
      (runAtomic (fun s req => putAndStageContract ctx s durability req) state (key, value, request)).2.contractTtl =
        state.contractTtl := by
  have hAtom := runAtomic_error (invoke := fun s req => putAndStageContract ctx s durability req) fails
  refine ⟨hAtom, ?_, ?_⟩ <;> simp [hAtom]

/-! ### BUG-1.3 Regression: Signed-Auth Nonce Single Use, Explicit Args, and Rollback -/

theorem authorizeAddress_signed_consumes_nonce
    {ctx : Context} {saCtx : SignedAuthorization.Context}
    {state : State} {sa : SignedAuthorization.State Unit}
    {authFn : AccountAuth} {nextSa : SignedAuthorization.State AuthEffects}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    {index : Nat} {tracker : SignedAuthorization.Tracker}
    {key : AuthNonce.Key} {expiration : UInt32}
    (ctxSa : ctx.signedAuthorization = some saCtx)
    (stateSa : state.signedAuthorization = some sa)
    (beforeOk : SignedAuthorization.authorizeBeforeNonce saCtx authFn
      (sa.withEffects (packEffects state)) addr args =
      .ok (.consume nextSa index tracker key expiration))
    (timeLow : saCtx.time.sequence ≤ expiration)
    (timeHigh : expiration ≤ saCtx.time.maxLiveUntil)
    (nonceFootprint : Storage.enforce saCtx.nonceContext
      (saCtx.nonceContext.slot .temporary key) .readWrite = .ok ())
    (nonceAbsent : nextSa.nonces (saCtx.nonceContext.slot .temporary key) = none)
    (storeFootprint : Storage.enforce ctx.storage (nonceSlot key) .readWrite = .ok ())
    (storeAbsent : nextSa.effects.store (nonceSlot key) = none) :
    ∃ next finalSa,
      authorizeAddress ctx state addr args (some authFn) = .ok next ∧
      next.signedAuthorization = some finalSa ∧
      next.store (nonceSlot key) =
        some ⟨.void, some (max expiration ctx.storage.temporaryMinLiveUntil)⟩ ∧
      finalSa.nonces (saCtx.nonceContext.slot .temporary key) =
        some ⟨(), some (max expiration saCtx.nonceContext.temporaryMinLiveUntil)⟩ := by
  have hConsume := AuthNonce.consume_fresh saCtx.nonceContext saCtx.time nextSa.nonces key expiration
    timeLow timeHigh nonceAbsent nonceFootprint
  let finishedSa : SignedAuthorization.State AuthEffects := { nextSa with
    nonces := Storage.updateSlot nextSa.nonces (saCtx.nonceContext.slot .temporary key)
      (some ⟨(), some (max expiration saCtx.nonceContext.temporaryMinLiveUntil)⟩)
    trackers := nextSa.trackers.set index { tracker with verified := true } }
  have hFin : SignedAuthorization.Decision.finish saCtx (.consume nextSa index tracker key expiration) = .ok finishedSa := by
    simp [SignedAuthorization.Decision.finish, hConsume, Bind.bind, Except.bind, Pure.pure, Except.pure, finishedSa]
  refine ⟨unpackState state finishedSa (Storage.updateSlot finishedSa.effects.store (nonceSlot key)
    (some ⟨.void, some (max expiration ctx.storage.temporaryMinLiveUntil)⟩)), finishedSa.withEffects (), ?_, rfl, ?_, ?_⟩
  · simp [authorizeAddress, stateSa, ctxSa, beforeOk, hFin, storeFootprint, storeAbsent,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, finishedSa]
  · simp [unpackState, Storage.update_slot_same]
  · simp [finishedSa, SignedAuthorization.State.withEffects, Storage.update_slot_same]

theorem authorizeAddress_signed_replay_rejected
    {ctx : Context} {saCtx : SignedAuthorization.Context}
    {state : State} {sa : SignedAuthorization.State Unit}
    {authFn : AccountAuth} {nextSa : SignedAuthorization.State AuthEffects}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    {index : Nat} {tracker : SignedAuthorization.Tracker}
    {key : AuthNonce.Key} {expiration liveUntil : UInt32}
    (ctxSa : ctx.signedAuthorization = some saCtx)
    (stateSa : state.signedAuthorization = some sa)
    (beforeOk : SignedAuthorization.authorizeBeforeNonce saCtx authFn
      (sa.withEffects (packEffects state)) addr args =
      .ok (.consume nextSa index tracker key expiration))
    (timeLow : saCtx.time.sequence ≤ expiration)
    (timeHigh : expiration ≤ saCtx.time.maxLiveUntil)
    (nonceRead : Storage.enforce saCtx.nonceContext
      (saCtx.nonceContext.slot .temporary key) .readOnly = .ok ())
    (alreadyConsumed : nextSa.nonces (saCtx.nonceContext.slot .temporary key) =
      some ⟨(), some liveUntil⟩) :
    authorizeAddress ctx state addr args (some authFn) = .error AuthNonce.existingNonce := by
  simp [authorizeAddress, stateSa, ctxSa, beforeOk, SignedAuthorization.Decision.finish,
    AuthNonce.consume_replay saCtx.nonceContext saCtx.time nextSa.nonces key expiration
      liveUntil timeLow timeHigh alreadyConsumed nonceRead, Bind.bind, Except.bind]

theorem authorizeAddress_signed_store_replay_rejected
    {ctx : Context} {saCtx : SignedAuthorization.Context}
    {state : State} {sa : SignedAuthorization.State Unit}
    {authFn : AccountAuth} {nextSa finishedSa : SignedAuthorization.State AuthEffects}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    {index : Nat} {tracker : SignedAuthorization.Tracker}
    {key : AuthNonce.Key} {expiration : UInt32} {entry : Storage.Entry RuntimeVal}
    (ctxSa : ctx.signedAuthorization = some saCtx)
    (stateSa : state.signedAuthorization = some sa)
    (beforeOk : SignedAuthorization.authorizeBeforeNonce saCtx authFn
      (sa.withEffects (packEffects state)) addr args =
      .ok (.consume nextSa index tracker key expiration))
    (finishOk : SignedAuthorization.Decision.finish saCtx
      (.consume nextSa index tracker key expiration) = .ok finishedSa)
    (storeFootprint : Storage.enforce ctx.storage (nonceSlot key) .readWrite = .ok ())
    (presentInStore : finishedSa.effects.store (nonceSlot key) = some entry) :
    authorizeAddress ctx state addr args (some authFn) = .error AuthNonce.existingNonce := by
  simp [authorizeAddress, stateSa, ctxSa, beforeOk, finishOk, storeFootprint, presentInStore,
    Except.mapError, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem authorizeAddress_signed_consumed_then_replay_rejected
    {ctx : Context} {saCtx : SignedAuthorization.Context}
    {state : State} {sa saFresh : SignedAuthorization.State Unit}
    {authFn authFn2 : AccountAuth} {nextSa nextSa2 finishedSa2 : SignedAuthorization.State AuthEffects}
    {addr : StrKey.Address} {args : Auth.Args RuntimeVal}
    {index index2 : Nat} {tracker tracker2 : SignedAuthorization.Tracker}
    {key : AuthNonce.Key} {expiration expiration2 : UInt32}
    (ctxSa : ctx.signedAuthorization = some saCtx)
    (stateSa : state.signedAuthorization = some sa)
    (beforeOk : SignedAuthorization.authorizeBeforeNonce saCtx authFn
      (sa.withEffects (packEffects state)) addr args =
      .ok (.consume nextSa index tracker key expiration))
    (timeLow : saCtx.time.sequence ≤ expiration)
    (timeHigh : expiration ≤ saCtx.time.maxLiveUntil)
    (nonceFootprint : Storage.enforce saCtx.nonceContext
      (saCtx.nonceContext.slot .temporary key) .readWrite = .ok ())
    (nonceAbsent : nextSa.nonces (saCtx.nonceContext.slot .temporary key) = none)
    (storeFootprint : Storage.enforce ctx.storage (nonceSlot key) .readWrite = .ok ())
    (storeAbsent : nextSa.effects.store (nonceSlot key) = none) :
    ∃ next finalSa,
      authorizeAddress ctx state addr args (some authFn) = .ok next ∧
      next.signedAuthorization = some finalSa ∧
      next.store (nonceSlot key) =
        some ⟨.void, some (max expiration ctx.storage.temporaryMinLiveUntil)⟩ ∧
      (SignedAuthorization.authorizeBeforeNonce saCtx authFn2
          (saFresh.withEffects (packEffects { next with signedAuthorization := some saFresh })) addr args =
          .ok (.consume nextSa2 index2 tracker2 key expiration2) →
        SignedAuthorization.Decision.finish saCtx
          (.consume nextSa2 index2 tracker2 key expiration2) = .ok finishedSa2 →
        finishedSa2.effects.store = next.store →
        authorizeAddress ctx { next with signedAuthorization := some saFresh } addr args (some authFn2) =
          .error AuthNonce.existingNonce) := by
  obtain ⟨next, finalSa, hOk, hSa, hStore, _⟩ :=
    authorizeAddress_signed_consumes_nonce ctxSa stateSa beforeOk timeLow timeHigh
      nonceFootprint nonceAbsent storeFootprint storeAbsent
  exact ⟨next, finalSa, hOk, hSa, hStore, fun hB2 hF2 hPres =>
    authorizeAddress_signed_store_replay_rejected ctxSa rfl hB2 hF2 storeFootprint (hPres ▸ hStore)⟩

theorem authorizeAddress_source_explicit_args_enforced
    (ctx : Context) (state : State) (source who : SourceAccountAuth.Account)
    (invocation : Auth.Invocation RuntimeVal) (grant : Auth.Tree RuntimeVal)
    (values : List RuntimeVal)
    (noSigned : state.signedAuthorization = none)
    (started : state.auth = SourceAccountAuth.State.start source invocation [grant]) :
    authorizeAddress ctx state (.account who) (.explicit values) =
      if who = source ∧ grant.invocation = { invocation with args := values } then
        .ok { state with auth := ⟨source, [invocation], [⟨grant, [[]], [⟨invocation, some []⟩]⟩], []⟩ }
      else .error (.hostError 9 6) := by
  simp only [authorizeAddress, noSigned, started, SourceAccountAuth.authorize_single_grant,
    Auth.Invocation.withArgs]
  split <;> simp [*, Except.map, Except.mapError, ofAuthError]

theorem authorizeAddress_signed_explicit_args_enforced :
    let contractId : Auth.ContractId := 1#256
    let acct : BitVec 256 := 2#256
    let inv : Auth.Invocation RuntimeVal := ⟨contractId, "fn", []⟩
    let grantInv : AuthPayload.Invocation := .node (.contract (.contract contractId) "fn".toUTF8 []) []
    let cred : SignedAuthorization.AddressCredential :=
      ⟨.account acct, .withAddress, 42#64, 200, .vector [], none⟩
    let tracker : SignedAuthorization.Tracker :=
      ⟨⟨.address cred, grantInv⟩, { root := .node inv [], frames := [⟨inv, none⟩] }, false, false⟩
    let sa : SignedAuthorization.State Unit :=
      { source := acct, frames := [inv], trackers := [tracker], nonces := fun _ => none, effects := () }
    let saCtx : SignedAuthorization.Context :=
      { network := Vector.replicate 32 0, time := { sequence := 100, maxLiveUntil := 10000 },
        nonceContext := ⟨(), fun _ => some .readWrite, 100, 100⟩ }
    let ctx : Context :=
      { storage := ⟨contractId, fun _ => some .readWrite, 100, 100⟩,
        time := { sequence := 100, maxLiveUntil := 10000 },
        source := acct,
        signedAuthorization := some saCtx }
    let state : State :=
      { store := fun _ => none,
        auth := SourceAccountAuth.State.start acct inv [],
        contractTtl := fun _ => none,
        events := #[],
        signedAuthorization := some sa }
    authorizeAddress ctx state (.account acct) (.explicit [.u32 99#32]) (some fun s _ => .ok s) =
      .error (.hostError 9 6) := by
  rfl

theorem authorizeAddress_failed_rolls_back_nonce_and_store
    (ctx : Context) (state : State) (addr : StrKey.Address) (args : Auth.Args RuntimeVal)
    (authenticate : Option AccountAuth) (err : HostError)
    (failed : authorizeAddress ctx state addr args authenticate = .error err) :
    let invoke : State → StrKey.Address × Auth.Args RuntimeVal → Except HostError (Unit × State) :=
      fun s req => (authorizeAddress ctx s req.1 req.2 authenticate).map ((), ·)
    runAtomic invoke state (addr, args) = (.error err, state) ∧
      (runAtomic invoke state (addr, args)).2.store = state.store ∧
      (runAtomic invoke state (addr, args)).2.signedAuthorization = state.signedAuthorization := by
  intro invoke
  have hAtom := runAtomic_error (invoke := invoke) (state := state) (request := (addr, args))
    (error := err) (by simp [invoke, failed, Except.map])
  simp [hAtom]

/-! ### BUG-4.1 Regression: Reentrancy Guard, `tryCall` Rollback & Error Recovery -/

private theorem contractEvents_rollbackChild_append (state failed : State)
    (childEvs : List Events.ContractEvent) (hEv : failed.events = ⟨state.events.toList ++ childEvs⟩) :
    Events.Buffer.contractEvents (rollbackChild state failed).events = Events.Buffer.contractEvents state.events := by
  simp only [rollbackChild, hEv]
  rw [← show state.events.toList.length = state.events.size by simp]
  exact (Events.Buffer.contractEvents_rollback_append state.events.toList childEvs).trans (by cases state.events; rfl)

theorem reentry_A_B_A_prohibited_rollback
    (state : State) (contractA contractB : Auth.ContractId)
    (frameA : Auth.Invocation RuntimeVal) (rest : List (Auth.Invocation RuntimeVal))
    (funcA funcB : String) (argsA argsB : List RuntimeVal)
    (mutateB : State → State)
    (activeA : state.activeFrames = frameA :: rest)
    (isCallA : frameA.isContractCall = true)
    (isCallB : funcB ≠ Auth.creationFrameMarker)
    (idA : frameA.contract = contractA)
    (distinct : contractB ≠ contractA)
    (noB : reentryDistance (frameA :: rest) contractB = none)
    (preservesFrames : ∀ s, (mutateB s).activeFrames = s.activeFrames)
    (eventsB : ∀ s, ∃ childEvs, (mutateB s).events = ⟨s.events.toList ++ childEvs⟩) :
    let bodyB : ExceptT HostError (StateM State) RuntimeVal := fun s =>
      call .prohibited contractA funcA argsA (pure .void) (mutateB s)
    let (res, rolledBack) := call .prohibited contractB funcB argsB bodyB state
    res = .error (.hostError 2 6) ∧
      rolledBack.store = state.store ∧
      rolledBack.contractTtl = state.contractTtl ∧
      rolledBack.classic = state.classic ∧
      rolledBack.auth = state.auth.afterFailedChild ∧
      rolledBack.signedAuthorization = state.signedAuthorization.map SignedAuthorization.State.afterFailedChild ∧
      Events.Buffer.contractEvents rolledBack.events = Events.Buffer.contractEvents state.events := by
  have hOuter : checkReentry .prohibited state.activeFrames contractB = .ok () := by simp [checkReentry, activeA, noB]
  have hPushedFrames : (pushAuthFrame ⟨contractB, funcB, argsB⟩ state).activeFrames =
      ⟨contractB, funcB, argsB⟩ :: frameA :: rest := by
    cases hSA : state.signedAuthorization <;>
      simp [pushAuthFrame, State.activeFrames, hSA, SourceAccountAuth.State.pushFrame,
        SignedAuthorization.State.pushFrame, by simpa [State.activeFrames, hSA] using activeA]
  have hCallB : (⟨contractB, funcB, argsB⟩ : Auth.Invocation RuntimeVal).isContractCall = true := by
    simp [Auth.Invocation.isContractCall, isCallB]
  have hDistA : reentryDistance ((mutateB (pushAuthFrame ⟨contractB, funcB, argsB⟩ state)).activeFrames) contractA = some 1 := by
    rw [preservesFrames, hPushedFrames]
    simp [reentryDistance, List.filter, hCallB, isCallA, firstContractIndex, distinct, idA]
  have hInner : checkReentry .prohibited ((mutateB (pushAuthFrame ⟨contractB, funcB, argsB⟩ state)).activeFrames) contractA =
      .error (.hostError 2 6) := by simp [checkReentry, hDistA]
  obtain ⟨childEvs, hEvB⟩ := eventsB (pushAuthFrame ⟨contractB, funcB, argsB⟩ state)
  simp only [call, hOuter, ExceptT.run, hInner]
  exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, contractEvents_rollbackChild_append state _ childEvs hEvB⟩

theorem selfAllowed_immediate_ignores_create_contract_frame
    (contractA : Auth.ContractId) (createFrame frameA : Auth.Invocation RuntimeVal)
    (rest : List (Auth.Invocation RuntimeVal))
    (notContract : createFrame.isContractCall = false)
    (isCallA : frameA.isContractCall = true)
    (idA : frameA.contract = contractA) :
    reentryDistance (createFrame :: frameA :: rest) contractA = some 0 ∧
      checkReentry .selfAllowed (createFrame :: frameA :: rest) contractA = .ok () := by
  have hDist : reentryDistance (createFrame :: frameA :: rest) contractA = some 0 := by
    simp [reentryDistance, List.filter, notContract, isCallA, firstContractIndex, idA]
  exact ⟨hDist, by simp [checkReentry, hDist]⟩

theorem tryCall_recovers_and_rolls_back
    (state : State) (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (body : ExceptT HostError (StateM State) RuntimeVal)
    (err : HostError) (scErr : ScError) (failedState : State) (childEvs : List Events.ContractEvent)
    (allowed : checkReentry .prohibited state.activeFrames calleeId = .ok ())
    (bodyFails : body.run (pushAuthFrame ⟨calleeId, func, args⟩ state) = (.error err, failedState))
    (failedEvents : failedState.events = ⟨state.events.toList ++ childEvs⟩)
    (recoverable : HostError.recoveryCode err = some scErr) :
    let (res, rolledBack) := tryCall calleeId func args body state
    res = .ok (.error scErr) ∧
      rolledBack.store = state.store ∧
      rolledBack.contractTtl = state.contractTtl ∧
      rolledBack.classic = state.classic ∧
      rolledBack.auth = state.auth.afterFailedChild ∧
      rolledBack.signedAuthorization = state.signedAuthorization.map SignedAuthorization.State.afterFailedChild ∧
      Events.Buffer.contractEvents rolledBack.events = Events.Buffer.contractEvents state.events := by
  simp only [tryCall, call, allowed, bodyFails, recoverable]
  exact ⟨trivial, rfl, rfl, rfl, rfl, rfl, contractEvents_rollbackChild_append state failedState childEvs failedEvents⟩

theorem tryCall_nonrecoverable_propagates
    (state : State) (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (body : ExceptT HostError (StateM State) RuntimeVal)
    (err : HostError) (failedState : State)
    (allowed : checkReentry .prohibited state.activeFrames calleeId = .ok ())
    (bodyFails : body.run (pushAuthFrame ⟨calleeId, func, args⟩ state) = (.error err, failedState))
    (nonRecoverable : HostError.recoveryCode err = none) :
    tryCall calleeId func args body state = (.error err, rollbackChild state failedState) := by
  simp [tryCall, call, allowed, bodyFails, nonRecoverable]

end SorobanLean.Host.LedgerState
