import SorobanLean.Host.Invocation
import SorobanLean.SDK.Address
import SorobanLean.SDK.Events
import SorobanLean.SDK.StorageCodecs

namespace SorobanLean.SDK.Invocation

open SorobanLean.Host
open SorobanLean.Host.LedgerState

abbrev Action (α : Type) := ExceptT HostError (StateM State) α

/-- The caller supplies the dispatch relation. The callee sees its own
    storage namespace and the same ledger context. -/
def invoke (ctx : Context) (target : Auth.Invocation RuntimeVal)
    (body : Context → Action RuntimeVal) : Action RuntimeVal :=
  fun state => call .prohibited target.contract target.function target.args
    (body (ctx.forContract target.contract)) state

def tryInvoke (ctx : Context) (target : Auth.Invocation RuntimeVal)
    (body : Context → Action RuntimeVal) : Action RuntimeVal :=
  fun state => tryCall target.contract target.function target.args
    (body (ctx.forContract target.contract)) state

def requireAuth (ctx : Context) (who : StrKey.Address) : Action Unit :=
  LedgerState.liftExcept fun state => (Address.require_auth_address ctx state who).map ((), ·)

def publish (ctx : Context) (topics : List RuntimeVal) (data : RuntimeVal) : Action Unit :=
  fun s => (.ok (), {s with events := Events.publish s.events ctx.contractId topics data})

open StorageCodecs
variable {κ ν : Type}

def persistentGet (ctx : Context) (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) :
    Action (Option ν) :=
  LedgerState.liftExcept fun state => (ledgerGet ctx state .persistent kc vc key).map (·, state)

/-- Use the unified ledger path, including executable-reference validation
    and reference reconciliation, before committing a typed persistent write. -/
def persistentSet (ctx : Context) (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) (value : ν) :
    Action Unit :=
  LedgerState.liftExcept fun state =>
    (putContractData ctx state .persistent (kc.encode key) (vc.encode value)).map ((), ·)

theorem context_at_child (ctx : Context) (id : Auth.ContractId) (info : Ledger.Info)
    (consistent : ctx.Consistent) (loaded : ctx.ledgerInfo = some info)
    (protocol : info.protocolVersion = 30) :
    let child := ctx.forContract id
    child.Consistent ∧ Env.current_contract_address (some child.contractId) = .ok ⟨id⟩ ∧
    Ledger.protocol_version child.ledgerInfo = .ok 30 ∧
    Ledger.sequence child.ledgerInfo = .ok ctx.time.sequence ∧
    Ledger.timestamp child.ledgerInfo = .ok ⟨info.timestamp⟩ ∧
    Ledger.network_id child.ledgerInfo = .ok info.networkId ∧
    child.storage.footprint = ctx.storage.footprint := by
  refine ⟨consistent.forContract id, rfl, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp only [Context.forContract, loaded]
  · simp [Ledger.protocol_version, LedgerContext.getLedgerVersion, protocol, Except.map]
  · rw [(consistent.2.2.1 info loaded).1]; rfl
  · rfl
  · rfl

theorem persistent_after_auth (ctx : Context) (state next : State) (who : StrKey.Address)
    (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ)
    (ok : Address.require_auth_address ctx state who = .ok next) :
    ledgerGet ctx next .persistent kc vc key = ledgerGet ctx state .persistent kc vc key := by
  apply ledgerGet_congr_slot
  exact authorizeAddress_preserves_non_nonce_slots ok _ fun _ eq =>
    Host.Storage.Durability.noConfusion (congrArg Host.Storage.Slot.durability eq)

/-- Fresh entries receive the persistent minimum. Overwrites keep the old
    deadline. The frame condition includes other contracts and durabilities. -/
theorem persistent_write (ctx : Context) (state : State) (kc : KeyCodec κ) (vc : ValCodec ν)
    (key : κ) (value : ν)
    (valid : ContractTtl.validatePutContractData ctx.ttlContext state.contractTtl
      .persistent (kc.encode key) (vc.encode value) = .ok ())
    (access : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .persistent (kc.encode key)) .readWrite = .ok ()) :
    let slot := ctx.storage.slot .persistent (kc.encode key)
    ∃ next, (persistentSet ctx kc vc key value).run state = (.ok (), next) ∧
      (persistentGet ctx kc vc key).run next = (.ok (some value), next) ∧
      Host.Storage.ttlAt next.store slot =
        (state.store slot).elim (some ctx.storage.persistentMinLiveUntil) Host.Storage.Entry.liveUntilLedger ∧
      (∀ other, other ≠ slot → next.store other = state.store other) ∧
      next.auth = state.auth ∧ next.signedAuthorization = state.signedAuthorization ∧
      next.events = state.events ∧ next.contractTtl = projectReferences next.store state.contractTtl := by
  intro slot
  obtain ⟨after, saved, _⟩ := ledgerSet_ok_of_enforce ctx state .persistent kc vc key value access
  obtain ⟨store, raw, h⟩ := successfulBind saved
  cases h
  have put := mapError_eq_ok raw
  have effect := Host.Storage.put_contract_data_effect ctx.storage state.store store .persistent
    (kc.encode key) (vc.encode value) put
  have read := get_after_set_same ctx.storage state.store store .persistent kc vc key value put
  refine ⟨{state with store, contractTtl := projectReferences store state.contractTtl},
    ?_, ?_, effect.2.1, effect.2.2, rfl, rfl, rfl, rfl⟩
  · simp only [SDK.Storage.set_spec, toStorageCodec] at put
    simp [persistentSet, ExceptT.run, LedgerState.liftExcept, putContractData, ContractTtl.putContractDataVal,
      valid, put, Except.map, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · simp [persistentGet, ExceptT.run, LedgerState.liftExcept, ledgerGet, read, Except.map, Except.mapError]

variable {ctx : Context} {target : Auth.Invocation RuntimeVal} {body : Context → Action RuntimeVal}
  {state finished : State} {value : RuntimeVal} {err : HostError}

theorem require_direct_parent (ctx : Context) (state : State)
    (parent child : Auth.Invocation RuntimeVal) (rest : List (Auth.Invocation RuntimeVal))
    (unsigned : state.signedAuthorization = none)
    (active : state.auth.frames = parent :: rest) (contract : parent.isContractCall = true) :
    (requireAuth (ctx.forContract child.contract) (.contract parent.contract)).run
      (pushAuthFrame child state) = (.ok (), pushAuthFrame child state) := by
  simp [requireAuth, ExceptT.run, LedgerState.liftExcept, Address.require_auth_address,
    authorize_direct_parent ctx state parent child rest unsigned active contract, Except.map]

theorem invoke_success
    (allowed : checkReentry .prohibited state.activeFrames target.contract = .ok ())
    (ok : (body (ctx.forContract target.contract)).run (pushAuthFrame target state) =
      (.ok value, finished)) :
    (invoke ctx target body).run state = (.ok value, popAuthFrame finished) := by
  unfold invoke
  change call .prohibited _ _ _ _ _ = _
  simp only [call, allowed, ok]

theorem invoke_failure
    (allowed : checkReentry .prohibited state.activeFrames target.contract = .ok ())
    (fails : (body (ctx.forContract target.contract)).run (pushAuthFrame target state) =
      (.error err, finished))
    (events : finished.events = ⟨state.events.toList ++ tail⟩) :
    ∃ after, (invoke ctx target body).run state = (.error err, after) ∧ Rollback state after := by
  refine ⟨_, ?_, rollback_of_append state finished tail events⟩
  change call .prohibited _ _ _ _ _ = _
  simp only [call, allowed, fails]

theorem tryInvoke_recovered {code : ScError}
    (allowed : checkReentry .prohibited state.activeFrames target.contract = .ok ())
    (fails : (body (ctx.forContract target.contract)).run (pushAuthFrame target state) =
      (.error err, finished))
    (events : finished.events = ⟨state.events.toList ++ tail⟩)
    (recoverable : err.recoveryCode = some code) :
    ∃ after, (tryInvoke ctx target body).run state = (.ok (.error code), after) ∧
      Rollback state after := by
  refine ⟨_, ?_, rollback_of_append state finished tail events⟩
  change tryCall _ _ _ _ _ = _
  simp only [tryCall, call, allowed, fails, recoverable]

/-- A successful child only commits into its parent. If the parent's
    continuation fails, the transaction restores the pre-call ledger.
    The append premise excludes callbacks that replace the old event log. -/
theorem parent_failure_after_success (resume : RuntimeVal → Action α)
    (allowed : checkReentry .prohibited state.activeFrames target.contract = .ok ())
    (ok : (body (ctx.forContract target.contract)).run (pushAuthFrame target state) =
      (.ok value, finished))
    (fails : (resume value).run (popAuthFrame finished) = (.error err, failed))
    (events : failed.events = ⟨state.events.toList ++ tail⟩) :
    ∃ after, runTx (invoke ctx target body >>= resume) state = (.error err, after) ∧
      Rollback state after := by
  refine ⟨_, ?_, rollback_of_append state failed tail events⟩
  have success := invoke_success allowed ok
  have composed : (invoke ctx target body >>= resume).run state = (.error err, failed) := by
    rw [ExceptT.run_bind]
    change StateT.run _ state = _
    rw [StateT.run_bind]
    simp only [StateT.run, success, Bind.bind]
    exact fails
  rw [runTx, composed]

end SorobanLean.SDK.Invocation
#assert_module_standard_axioms
