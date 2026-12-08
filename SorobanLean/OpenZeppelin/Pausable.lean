import SorobanLean.Host.LedgerState
import SorobanLean.SDK.Events
import SorobanLean.SDK.Storage
import SorobanLean.ProofAudit

namespace SorobanLean.OpenZeppelin.Pausable

open SorobanLean.Host
open SorobanLean.SDK

/-!
Formal Soroban host/storage model of OpenZeppelin Stellar `0.8.0`
`stellar_contract_utils::pausable` (`PausableStorageKey::Paused` in `.instance` storage).
-/

/-- Contract and host errors matching `stellar_contract_utils::pausable::PausableError`
(`EnforcedPause = 1000`, `ExpectedPause = 1001`). -/
inductive Error where
  | enforcedPause
  | expectedPause
  | host (err : HostError)
  deriving DecidableEq, Repr

namespace Error

def toHostError : Error → HostError
  | .enforcedPause => .contractError 1000
  | .expectedPause => .contractError 1001
  | .host err => err

def ofSdkStorageError : Storage.Error HostError → Error
  | .host e => .host (HostError.ofStorageError e)
  | .conversion e => .host e

end Error

/-- `#[contracttype] pub enum PausableStorageKey { Paused }` XDR/RuntimeVal encoding. -/
def pausedKey : RuntimeVal :=
  .vector [.symbol "Paused".toUTF8]

abbrev pausedSlot (ctx : LedgerState.Context) : Storage.Slot Auth.ContractId RuntimeVal :=
  ctx.storage.slot .instance pausedKey

def pausedCodec : SDK.Storage.Codec Unit RuntimeVal Bool RuntimeVal HostError where
  encodeKey _ := pausedKey
  encodeValue b := .bool b
  decodeValue
    | .bool b => .ok b
    | _ => .error HostError.unexpectedType

theorem pausedCodec_roundtrip (b : Bool) :
    pausedCodec.decodeValue (pausedCodec.encodeValue b) = .ok b := rfl

/-! ## Core Operations (`paused`, `whenNotPaused`, `whenPaused`, `pause`, `unpause`) -/

/-- Returns `true` if the contract is paused and `false` otherwise
(`e.storage().instance().get(&PausableStorageKey::Paused).unwrap_or(false)`). -/
def paused (ctx : LedgerState.Context) (state : LedgerState.State) : Except Error Bool :=
  match (SDK.Storage.get ctx.storage state.store .instance pausedCodec ()).mapError
      Error.ofSdkStorageError with
  | .ok (some flag) => .ok flag
  | .ok none => .ok false
  | .error err => .error err

/-- Guard ensuring the contract is NOT paused (`#[when_not_paused]`). -/
def whenNotPaused (ctx : LedgerState.Context) (state : LedgerState.State) : Except Error Unit := do
  if ← paused ctx state then
    throw .enforcedPause

/-- Guard ensuring the contract IS paused (`#[when_paused]`). -/
def whenPaused (ctx : LedgerState.Context) (state : LedgerState.State) : Except Error Unit := do
  if !(← paused ctx state) then
    throw .expectedPause

/-- Triggers paused state (`pausable::pause`): fails with `.enforcedPause` if already paused,
otherwise writes `true` to `.instance` storage and emits `["paused"]`. -/
def pause (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error LedgerState.State := do
  whenNotPaused ctx state
  let store ← (SDK.Storage.set ctx.storage state.store .instance pausedCodec () true).mapError
    (fun e => Error.host (HostError.ofStorageError e))
  let events := SDK.Events.publish state.events ctx.contractId
    [.symbol "paused".toUTF8] (.map [])
  return { state with store, events }

/-- Triggers unpaused state (`pausable::unpause`): fails with `.expectedPause` if not paused,
otherwise writes `false` to `.instance` storage and emits `["unpaused"]`. -/
def unpause (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error LedgerState.State := do
  whenPaused ctx state
  let store ← (SDK.Storage.set ctx.storage state.store .instance pausedCodec () false).mapError
    (fun e => Error.host (HostError.ofStorageError e))
  let events := SDK.Events.publish state.events ctx.contractId
    [.symbol "unpaused".toUTF8] (.map [])
  return { state with store, events }

/-- Guard combinator modeling `#[when_not_paused]` wrapping a stateful contract body. -/
def withWhenNotPaused {α : Type} (ctx : LedgerState.Context) (state : LedgerState.State)
    (body : LedgerState.State → Except Error (α × LedgerState.State)) :
    Except Error (α × LedgerState.State) := do
  whenNotPaused ctx state
  body state

/-- Guard combinator modeling `#[when_paused]` wrapping a stateful contract body. -/
def withWhenPaused {α : Type} (ctx : LedgerState.Context) (state : LedgerState.State)
    (body : LedgerState.State → Except Error (α × LedgerState.State)) :
    Except Error (α × LedgerState.State) := do
  whenPaused ctx state
  body state

/-- Authorized entrypoint wrapper for `Pausable::pause(e, caller)`. -/
def authorizedPause (ctx : LedgerState.Context) (state : LedgerState.State)
    (caller : StrKey.Address) (args : Auth.Args RuntimeVal := .current)
    (authenticate : Option LedgerState.AccountAuth := none) :
    Except Error LedgerState.State := do
  let authed ← (LedgerState.authorizeAddress ctx state caller args authenticate).mapError .host
  pause ctx authed

/-- Authorized entrypoint wrapper for `Pausable::unpause(e, caller)`. -/
def authorizedUnpause (ctx : LedgerState.Context) (state : LedgerState.State)
    (caller : StrKey.Address) (args : Auth.Args RuntimeVal := .current)
    (authenticate : Option LedgerState.AccountAuth := none) :
    Except Error LedgerState.State := do
  let authed ← (LedgerState.authorizeAddress ctx state caller args authenticate).mapError .host
  unpause ctx authed

/-! ## Security, Guard & Frame-Preservation Theorems -/

theorem paused_default_false (ctx : LedgerState.Context) (state : LedgerState.State)
    (absent : Storage.valueAt state.store (pausedSlot ctx) = none) :
    paused ctx state = .ok false := by
  simp [paused, SDK.Storage.get_spec, pausedCodec, Storage.enforce_instance, absent, Except.mapError]

theorem pause_then_paused_true {ctx : LedgerState.Context} {state next : LedgerState.State}
    (ok : pause ctx state = .ok next) :
    paused ctx next = .ok true := by
  unfold pause at ok
  obtain ⟨_, _, ok⟩ := successfulBind ok
  obtain ⟨store, hset_err, hret⟩ := successfulBind ok
  have hset : SDK.Storage.set ctx.storage state.store .instance pausedCodec () true = .ok store :=
    mapError_eq_ok hset_err
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst next
  have hget := SDK.Storage.get_after_set ctx.storage state.store store .instance
    pausedCodec () true hset (pausedCodec_roundtrip true)
  simp [paused, hget, Except.mapError]

theorem pause_ok_of_unpaused {ctx : LedgerState.Context} {state : LedgerState.State}
    (hunpaused : paused ctx state = .ok false) :
    ∃ next, pause ctx state = .ok next ∧ paused ctx next = .ok true := by
  let ttl := (state.store (pausedSlot ctx)).elim
    (ctx.storage.ttlForNewEntry .instance) Storage.Entry.liveUntilLedger
  let store := Storage.updateSlot state.store (pausedSlot ctx) (some ⟨.bool true, ttl⟩)
  have hset : SDK.Storage.set ctx.storage state.store .instance pausedCodec () true = .ok store := by
    rw [SDK.Storage.set_spec, Storage.put_contract_data_spec]
    simp [pausedCodec, Storage.enforce_instance, store, ttl]
  let next : LedgerState.State :=
    { state with
      store
      events := SDK.Events.publish state.events ctx.contractId [.symbol "paused".toUTF8] (.map []) }
  have hpause : pause ctx state = .ok next := by
    simp [pause, whenNotPaused, hunpaused, hset, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure, next]
  exact ⟨next, hpause, pause_then_paused_true hpause⟩

theorem pause_twice_rejected {ctx : LedgerState.Context} {state : LedgerState.State}
    (hpaused : paused ctx state = .ok true) :
    pause ctx state = .error .enforcedPause := by
  simp [pause, whenNotPaused, hpaused, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem pause_then_pause_rejected {ctx : LedgerState.Context} {state next : LedgerState.State}
    (ok : pause ctx state = .ok next) :
    pause ctx next = .error .enforcedPause :=
  pause_twice_rejected (pause_then_paused_true ok)

theorem unpause_then_paused_false {ctx : LedgerState.Context} {state next : LedgerState.State}
    (ok : unpause ctx state = .ok next) :
    paused ctx next = .ok false := by
  unfold unpause at ok
  obtain ⟨_, _, ok⟩ := successfulBind ok
  obtain ⟨store, hset_err, hret⟩ := successfulBind ok
  have hset : SDK.Storage.set ctx.storage state.store .instance pausedCodec () false = .ok store :=
    mapError_eq_ok hset_err
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst next
  have hget := SDK.Storage.get_after_set ctx.storage state.store store .instance
    pausedCodec () false hset (pausedCodec_roundtrip false)
  simp [paused, hget, Except.mapError]

theorem unpause_ok_of_paused {ctx : LedgerState.Context} {state : LedgerState.State}
    (hpaused : paused ctx state = .ok true) :
    ∃ next, unpause ctx state = .ok next ∧ paused ctx next = .ok false := by
  let ttl := (state.store (pausedSlot ctx)).elim
    (ctx.storage.ttlForNewEntry .instance) Storage.Entry.liveUntilLedger
  let store := Storage.updateSlot state.store (pausedSlot ctx) (some ⟨.bool false, ttl⟩)
  have hset : SDK.Storage.set ctx.storage state.store .instance pausedCodec () false = .ok store := by
    rw [SDK.Storage.set_spec, Storage.put_contract_data_spec]
    simp [pausedCodec, Storage.enforce_instance, store, ttl]
  let next : LedgerState.State :=
    { state with
      store
      events := SDK.Events.publish state.events ctx.contractId [.symbol "unpaused".toUTF8] (.map []) }
  have hunpause : unpause ctx state = .ok next := by
    simp [unpause, whenPaused, hpaused, hset, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure, next]
  exact ⟨next, hunpause, unpause_then_paused_false hunpause⟩

theorem unpause_when_unpaused_rejected {ctx : LedgerState.Context} {state : LedgerState.State}
    (hunpaused : paused ctx state = .ok false) :
    unpause ctx state = .error .expectedPause := by
  simp [unpause, whenPaused, hunpaused, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem unpause_then_unpause_rejected {ctx : LedgerState.Context} {state next : LedgerState.State}
    (ok : unpause ctx state = .ok next) :
    unpause ctx next = .error .expectedPause :=
  unpause_when_unpaused_rejected (unpause_then_paused_false ok)

/-- `withWhenNotPaused` blocks execution when paused with ZERO state mutation
(both directly returning `.error .enforcedPause` and rolling back atomically under `LedgerState.runAtomic`). -/
theorem withWhenNotPaused_blocks_when_paused {α : Type}
    (ctx : LedgerState.Context) (state : LedgerState.State)
    (body : LedgerState.State → Except Error (α × LedgerState.State))
    (hpaused : paused ctx state = .ok true) :
    withWhenNotPaused ctx state body = .error .enforcedPause ∧
      LedgerState.runAtomic
        (fun s (_ : Unit) => (withWhenNotPaused ctx s body).mapError Error.toHostError)
        state () = (.error (.contractError 1000), state) := by
  have herr : withWhenNotPaused ctx state body = .error .enforcedPause := by
    simp [withWhenNotPaused, whenNotPaused, hpaused, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  refine ⟨herr, ?_⟩
  apply LedgerState.runAtomic_error
  simp [herr, Except.mapError, Error.toHostError]

theorem withWhenPaused_blocks_when_unpaused {α : Type}
    (ctx : LedgerState.Context) (state : LedgerState.State)
    (body : LedgerState.State → Except Error (α × LedgerState.State))
    (hunpaused : paused ctx state = .ok false) :
    withWhenPaused ctx state body = .error .expectedPause ∧
      LedgerState.runAtomic
        (fun s (_ : Unit) => (withWhenPaused ctx s body).mapError Error.toHostError)
        state () = (.error (.contractError 1001), state) := by
  have herr : withWhenPaused ctx state body = .error .expectedPause := by
    simp [withWhenPaused, whenPaused, hunpaused, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  refine ⟨herr, ?_⟩
  apply LedgerState.runAtomic_error
  simp [herr, Except.mapError, Error.toHostError]

/-- Storage frame preservation for `pause`: every slot other than `pausedSlot ctx`
(all `.persistent` and `.temporary` slots, all other contracts, and all other `.instance` keys)
plus `auth`, `contractTtl`, `classic`, `delegatedAuth`, and `signedAuthorization` are unchanged. -/
theorem pause_preserves_other_slots {ctx : LedgerState.Context} {state next : LedgerState.State}
    (ok : pause ctx state = .ok next) :
    next.auth = state.auth ∧
      next.contractTtl = state.contractTtl ∧
      next.classic = state.classic ∧
      next.delegatedAuth = state.delegatedAuth ∧
      next.signedAuthorization = state.signedAuthorization ∧
      (∀ other, other ≠ pausedSlot ctx → next.store other = state.store other) := by
  unfold pause at ok
  obtain ⟨_, _, ok⟩ := successfulBind ok
  obtain ⟨store, hset_err, hret⟩ := successfulBind ok
  have hset : SDK.Storage.set ctx.storage state.store .instance pausedCodec () true = .ok store :=
    mapError_eq_ok hset_err
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst next
  have heff := (Storage.put_contract_data_effect ctx.storage state.store store .instance
    pausedKey (.bool true) hset).2.2
  exact ⟨rfl, rfl, rfl, rfl, rfl, heff⟩

theorem pause_preserves_non_instance_durabilities {ctx : LedgerState.Context}
    {state next : LedgerState.State} (ok : pause ctx state = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hdur : slot.durability ≠ .instance) :
    next.store slot = state.store slot :=
  (pause_preserves_other_slots ok).2.2.2.2.2 slot (fun h => by subst h; exact hdur rfl)

theorem pause_preserves_other_instance_keys {ctx : LedgerState.Context}
    {state next : LedgerState.State} (ok : pause ctx state = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hkey : slot.key ≠ pausedKey) :
    next.store slot = state.store slot :=
  (pause_preserves_other_slots ok).2.2.2.2.2 slot (fun h => by subst h; exact hkey rfl)

/-- Storage frame preservation for `unpause`: every slot other than `pausedSlot ctx`
plus all non-store/non-event ledger sub-states are unchanged. -/
theorem unpause_preserves_other_slots {ctx : LedgerState.Context} {state next : LedgerState.State}
    (ok : unpause ctx state = .ok next) :
    next.auth = state.auth ∧
      next.contractTtl = state.contractTtl ∧
      next.classic = state.classic ∧
      next.delegatedAuth = state.delegatedAuth ∧
      next.signedAuthorization = state.signedAuthorization ∧
      (∀ other, other ≠ pausedSlot ctx → next.store other = state.store other) := by
  unfold unpause at ok
  obtain ⟨_, _, ok⟩ := successfulBind ok
  obtain ⟨store, hset_err, hret⟩ := successfulBind ok
  have hset : SDK.Storage.set ctx.storage state.store .instance pausedCodec () false = .ok store :=
    mapError_eq_ok hset_err
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst next
  have heff := (Storage.put_contract_data_effect ctx.storage state.store store .instance
    pausedKey (.bool false) hset).2.2
  exact ⟨rfl, rfl, rfl, rfl, rfl, heff⟩

theorem unpause_preserves_non_instance_durabilities {ctx : LedgerState.Context}
    {state next : LedgerState.State} (ok : unpause ctx state = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hdur : slot.durability ≠ .instance) :
    next.store slot = state.store slot :=
  (unpause_preserves_other_slots ok).2.2.2.2.2 slot (fun h => by subst h; exact hdur rfl)

theorem authorizedPause_unauthorized_rollback
    (ctx : LedgerState.Context) (state : LedgerState.State)
    (caller : StrKey.Address) (args : Auth.Args RuntimeVal)
    (authenticate : Option LedgerState.AccountAuth) (err : HostError)
    (hAuth : LedgerState.authorizeAddress ctx state caller args authenticate = .error err) :
    LedgerState.runAtomic
      (fun s (_ : Unit) =>
        (authorizedPause ctx s caller args authenticate).mapError Error.toHostError |>.map ((), ·))
      state () = (.error err, state) := by
  apply LedgerState.runAtomic_error
  simp [authorizedPause, hAuth, Except.mapError, Except.map, Bind.bind, Except.bind, Error.toHostError]

/-! ## Concrete Lifecycle Non-Vacuity Witness -/

theorem pausable_lifecycle_nonvacuous :
    let contractId : Auth.ContractId := 11#256
    let admin : BitVec 256 := 22#256
    let inv : Auth.Invocation RuntimeVal := ⟨contractId, "pause", []⟩
    let ctx : LedgerState.Context :=
      { storage := ⟨contractId, fun _ => some .readWrite, 100, 100⟩
        time := { sequence := 100, maxLiveUntil := 10000 }
        source := admin }
    let s0 : LedgerState.State :=
      { store := fun _ => none
        auth := SourceAccountAuth.State.start admin inv [ .node inv [] ]
        contractTtl := fun _ => none
        events := #[] }
    paused ctx s0 = .ok false ∧
      ∃ s1 s2,
        pause ctx s0 = .ok s1 ∧
        paused ctx s1 = .ok true ∧
        pause ctx s1 = .error .enforcedPause ∧
        withWhenNotPaused ctx s1 (fun s => .ok (42, s)) = .error .enforcedPause ∧
        unpause ctx s1 = .ok s2 ∧
        paused ctx s2 = .ok false ∧
        withWhenNotPaused ctx s2 (fun s => .ok (42, s)) = .ok (42, s2) := by
  intro contractId admin inv ctx s0
  have hp0 : paused ctx s0 = .ok false := paused_default_false ctx s0 rfl
  obtain ⟨s1, hpause1, hp1⟩ := pause_ok_of_unpaused hp0
  obtain ⟨s2, hunpause1, hp2⟩ := unpause_ok_of_paused hp1
  refine ⟨hp0, s1, s2, hpause1, hp1, pause_twice_rejected hp1,
    (withWhenNotPaused_blocks_when_paused ctx s1 _ hp1).1, hunpause1, hp2, ?_⟩
  simp [withWhenNotPaused, whenNotPaused, hp2, Bind.bind, Except.bind, Pure.pure, Except.pure]

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.Pausable
