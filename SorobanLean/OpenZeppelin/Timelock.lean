import SorobanLean.Host.LedgerState
import SorobanLean.SDK.Events
import SorobanLean.SDK.Storage
import SorobanLean.ProofAudit

namespace SorobanLean.OpenZeppelin.Timelock

open SorobanLean.Host
open SorobanLean.SDK

/-!
Formal Soroban host/storage model of OpenZeppelin Stellar `0.8.0`
`stellar_governance::timelock` (`MinDelay` in `.instance` storage,
`OperationLedger(opId)` in `.persistent` storage, `UNSET_LEDGER = 0`,
`DONE_LEDGER = 1`, predecessor dependency enforcement, cancellation, and
permanent anti-replay).
-/

/-! ## Constants, Operation States & Errors -/

def DAY_IN_LEDGERS : UInt32 := 17280
def TIMELOCK_EXTEND_AMOUNT : UInt32 := 30 * DAY_IN_LEDGERS
def TIMELOCK_TTL_THRESHOLD : UInt32 := TIMELOCK_EXTEND_AMOUNT - DAY_IN_LEDGERS

/-- Sentinel value for an operation that has not been scheduled (`0 : UInt32`). -/
def UNSET_LEDGER : UInt32 := 0

/-- Sentinel value used to mark an operation as permanently executed (`1 : UInt32`). -/
def DONE_LEDGER : UInt32 := 1

/-- OpenZeppelin `BytesN::<32>::from_array(&[0u8; 32])` sentinel for "no predecessor". -/
def NO_PREDECESSOR : ByteArray :=
  ByteArray.mk (Array.replicate 32 0)

/-- Recognizes both empty `ByteArray` and OpenZeppelin's 32-zero-byte `NO_PREDECESSOR`
as specifying no predecessor requirement. -/
def isUnsetPredecessor (predecessor : ByteArray) : Bool :=
  predecessor.isEmpty || predecessor == NO_PREDECESSOR

/-- Lifecycle state of a timelock operation (`stellar_governance::timelock::OperationState`). -/
inductive OperationState where
  | unset
  | waiting
  | ready
  | done
  deriving DecidableEq, Repr

/-- Errors matching `stellar_governance::timelock::TimelockError` (`4000..4006`). -/
inductive Error where
  | operationAlreadyScheduled
  | insufficientDelay
  | invalidOperationState
  | unexecutedPredecessor
  | unauthorized
  | minDelayNotSet
  | operationNotScheduled
  | host (err : HostError)
  deriving DecidableEq, Repr

namespace Error

def toHostError : Error → HostError
  | .operationAlreadyScheduled => .contractError 4000
  | .insufficientDelay => .contractError 4001
  | .invalidOperationState => .contractError 4002
  | .unexecutedPredecessor => .contractError 4003
  | .unauthorized => .contractError 4004
  | .minDelayNotSet => .contractError 4005
  | .operationNotScheduled => .contractError 4006
  | .host err => err

def ofSdkStorageError : Storage.Error HostError → Error
  | .host e => .host (HostError.ofStorageError e)
  | .conversion e => .host e

end Error

/-! ## Storage Keys & Codecs (`TimelockStorageKey`) -/

/-- `TimelockStorageKey::MinDelay` in `.instance` storage. -/
def minDelayKey : RuntimeVal :=
  .vector [.symbol "MinDelay".toUTF8]

/-- `TimelockStorageKey::OperationLedger(BytesN<32>)` in `.persistent` storage. -/
def operationLedgerKey (opId : ByteArray) : RuntimeVal :=
  .vector [.symbol "OperationLedger".toUTF8, .bytes opId]

theorem operationLedgerKey_injective {id₁ id₂ : ByteArray}
    (h : operationLedgerKey id₁ = operationLedgerKey id₂) : id₁ = id₂ := by
  simp [operationLedgerKey] at h
  exact h

abbrev minDelaySlot (ctx : LedgerState.Context) :
    Storage.Slot Auth.ContractId RuntimeVal :=
  ctx.storage.slot .instance minDelayKey

abbrev operationLedgerSlot (ctx : LedgerState.Context) (opId : ByteArray) :
    Storage.Slot Auth.ContractId RuntimeVal :=
  ctx.storage.slot .persistent (operationLedgerKey opId)

def minDelayCodec : SDK.Storage.Codec Unit RuntimeVal UInt32 RuntimeVal HostError where
  encodeKey _ := minDelayKey
  encodeValue v := .u32 v.toBitVec
  decodeValue
    | .u32 bits => .ok (UInt32.ofBitVec bits)
    | _ => .error HostError.unexpectedType

def operationLedgerCodec : SDK.Storage.Codec ByteArray RuntimeVal UInt32 RuntimeVal HostError where
  encodeKey := operationLedgerKey
  encodeValue v := .u32 v.toBitVec
  decodeValue
    | .u32 bits => .ok (UInt32.ofBitVec bits)
    | _ => .error HostError.unexpectedType

theorem minDelayCodec_roundtrip (v : UInt32) :
    minDelayCodec.decodeValue (minDelayCodec.encodeValue v) = .ok v := by
  cases v; rfl

theorem operationLedgerCodec_roundtrip (v : UInt32) :
    operationLedgerCodec.decodeValue (operationLedgerCodec.encodeValue v) = .ok v := by
  cases v; rfl

/-! ## Queries & State Classification -/

/-- Returns `MinDelay` from `.instance` storage, failing with `.minDelayNotSet` if uninitialized. -/
def getMinDelay (ctx : LedgerState.Context) (state : LedgerState.State) : Except Error UInt32 :=
  match (SDK.Storage.get ctx.storage state.store .instance minDelayCodec ()).mapError
      Error.ofSdkStorageError with
  | .ok (some delay) => .ok delay
  | .ok none => .error .minDelayNotSet
  | .error err => .error err

/-- Reads existing `MinDelay` or defaults to `0` (`unwrap_or(0)` in `set_min_delay`). -/
def getMinDelayOrZero (ctx : LedgerState.Context) (state : LedgerState.State) : Except Error UInt32 :=
  match (SDK.Storage.get ctx.storage state.store .instance minDelayCodec ()).mapError
      Error.ofSdkStorageError with
  | .ok (some delay) => .ok delay
  | .ok none => .ok 0
  | .error err => .error err

/-- Sets or updates `MinDelay` in `.instance` storage and emits `["min_delay_changed"]`. -/
def setMinDelay (ctx : LedgerState.Context) (state : LedgerState.State) (minDelay : UInt32) :
    Except Error LedgerState.State := do
  let oldDelay ← getMinDelayOrZero ctx state
  let store ← (SDK.Storage.set ctx.storage state.store .instance minDelayCodec () minDelay).mapError
    (fun e => Error.host (HostError.ofStorageError e))
  let events := SDK.Events.publish state.events ctx.contractId
    [.symbol "min_delay_changed".toUTF8]
    (.vector [.u32 oldDelay.toBitVec, .u32 minDelay.toBitVec])
  return { state with store, events }

/-- Returns the ready ledger stored for `opId` in `.persistent` storage, defaulting to `UNSET_LEDGER` (`0`). -/
def getOperationLedger (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) : Except Error UInt32 :=
  match (SDK.Storage.get ctx.storage state.store .persistent operationLedgerCodec opId).mapError
      Error.ofSdkStorageError with
  | .ok (some readyLedger) => .ok readyLedger
  | .ok none => .ok UNSET_LEDGER
  | .error err => .error err

/-- Optional persistent TTL extension performed by `get_operation_ledger` when an entry exists. -/
def extendOperationTtl (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) : Except Error LedgerState.State := do
  let store ← (SDK.Storage.extendKeyTtl ctx.storage state.store ctx.time .persistent
      operationLedgerCodec opId TIMELOCK_TTL_THRESHOLD TIMELOCK_EXTEND_AMOUNT).mapError
    (fun e => Error.host (HostError.ofStorageError e))
  return { state with store }

/-- Exact state classification from `stellar_governance::timelock::get_operation_state`:
`0 => .unset`, `1 => .done`, `ready > currentLedger => .waiting`, otherwise `.ready`. -/
def classifyOperationState (currentLedger readyLedger : UInt32) : OperationState :=
  if readyLedger == UNSET_LEDGER then .unset
  else if readyLedger == DONE_LEDGER then .done
  else if currentLedger < readyLedger then .waiting
  else .ready

/-- Returns the current `OperationState` of `opId` at `ctx.time.sequence`. -/
def getOperationState (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) : Except Error OperationState := do
  let readyLedger ← getOperationLedger ctx state opId
  return classifyOperationState ctx.time.sequence readyLedger

/-- Returns whether `opId` has been scheduled (any state except `.unset`). -/
def operationExists (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) : Except Error Bool := do
  let st ← getOperationState ctx state opId
  return st != .unset

/-- Returns whether `opId` is pending (`.waiting` or `.ready`). -/
def isOperationPending (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) : Except Error Bool := do
  let st ← getOperationState ctx state opId
  return (st == .waiting || st == .ready)

/-- Returns whether `opId` is `.ready` for execution. -/
def isOperationReady (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) : Except Error Bool := do
  let st ← getOperationState ctx state opId
  return st == .ready

/-- Returns whether `opId` has been executed (`.done`). -/
def isOperationDone (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) : Except Error Bool := do
  let st ← getOperationState ctx state opId
  return st == .done

/-! ## State Transitions (`scheduleOperation`, `executeOperation`, `cancelOperation`) -/

/-- Rust `u32::saturating_add` matching `current_ledger.saturating_add(delay)`. -/
def u32SaturatingAdd (a b : UInt32) : UInt32 :=
  UInt32.ofNat (min (a.toNat + b.toNat) (2 ^ 32 - 1))

theorem u32SaturatingAdd_toNat_of_lt {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (u32SaturatingAdd a b).toNat = a.toNat + b.toNat := by
  unfold u32SaturatingAdd
  have hmin : min (a.toNat + b.toNat) (2 ^ 32 - 1) = a.toNat + b.toNat :=
    Nat.min_eq_left (by omega)
  rw [hmin]
  exact UInt32.toNat_ofNat_of_lt' h

/-- Schedules `opId` after `delay` ledgers (`timelock::schedule_operation`):
rejects if `operationExists`, rejects if `MinDelay` is unset or `delay < minDelay`,
computes `readyLedger := u32SaturatingAdd ctx.time.sequence delay`, stores in `.persistent`,
and emits `["operation_scheduled", opId]`. -/
def scheduleOperation (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) (delay : UInt32) : Except Error LedgerState.State := do
  if ← operationExists ctx state opId then
    throw .operationAlreadyScheduled
  let minDelay ← getMinDelay ctx state
  if delay < minDelay then
    throw .insufficientDelay
  let readyLedger := u32SaturatingAdd ctx.time.sequence delay
  let store ← (SDK.Storage.set ctx.storage state.store .persistent operationLedgerCodec
      opId readyLedger).mapError (fun e => Error.host (HostError.ofStorageError e))
  let events := SDK.Events.publish state.events ctx.contractId
    [.symbol "operation_scheduled".toUTF8, .bytes opId]
    (.u32 delay.toBitVec)
  return { state with store, events }

/-- Validates predecessor completion when a non-empty, non-zero predecessor is specified. -/
def checkPredecessor (ctx : LedgerState.Context) (state : LedgerState.State)
    (predecessor : ByteArray) : Except Error Unit :=
  if isUnsetPredecessor predecessor then .ok ()
  else do
    if !(← isOperationDone ctx state predecessor) then
      throw .unexecutedPredecessor

/-- Validates and marks `opId` as executed (`timelock::set_execute_operation` / `execute_operation`):
requires `isOperationReady`, requires `isUnsetPredecessor predecessor` or `isOperationDone predecessor`,
writes `DONE_LEDGER = 1` to `.persistent` storage, and emits `["operation_executed", opId]`. -/
def executeOperation (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) (predecessor : ByteArray := ByteArray.empty) :
    Except Error LedgerState.State := do
  if !(← isOperationReady ctx state opId) then
    throw .invalidOperationState
  checkPredecessor ctx state predecessor
  let store ← (SDK.Storage.set ctx.storage state.store .persistent operationLedgerCodec
      opId DONE_LEDGER).mapError (fun e => Error.host (HostError.ofStorageError e))
  let events := SDK.Events.publish state.events ctx.contractId
    [.symbol "operation_executed".toUTF8, .bytes opId]
    (.bytes predecessor)
  return { state with store, events }

/-- Cancels a pending operation (`timelock::cancel_operation`):
requires `isOperationPending`, removes `OperationLedger(opId)` from `.persistent` storage,
and emits `["operation_cancelled", opId]`. -/
def cancelOperation (ctx : LedgerState.Context) (state : LedgerState.State)
    (opId : ByteArray) : Except Error LedgerState.State := do
  if !(← isOperationPending ctx state opId) then
    throw .invalidOperationState
  let store ← (SDK.Storage.remove ctx.storage state.store .persistent
      operationLedgerCodec opId).mapError (fun e => Error.host (HostError.ofStorageError e))
  let events := SDK.Events.publish state.events ctx.contractId
    [.symbol "operation_cancelled".toUTF8, .bytes opId]
    (.map [])
  return { state with store, events }

/-! ## Basic Helper & TTL Preservation Lemmas -/

theorem setMinDelay_then_getMinDelay {ctx : LedgerState.Context}
    {state next : LedgerState.State} {minDelay : UInt32}
    (ok : setMinDelay ctx state minDelay = .ok next) :
    getMinDelay ctx next = .ok minDelay := by
  unfold setMinDelay at ok
  obtain ⟨_, _, ok⟩ := successfulBind ok
  obtain ⟨store, hset_err, hret⟩ := successfulBind ok
  have hset : SDK.Storage.set ctx.storage state.store .instance minDelayCodec () minDelay = .ok store :=
    mapError_eq_ok hset_err
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst next
  have hget := SDK.Storage.get_after_set ctx.storage state.store store .instance
    minDelayCodec () minDelay hset (minDelayCodec_roundtrip minDelay)
  simp [getMinDelay, hget, Except.mapError]

theorem extendOperationTtl_preserves_state {ctx : LedgerState.Context}
    {state next : LedgerState.State} {opId queryId : ByteArray}
    (ok : extendOperationTtl ctx state opId = .ok next) :
    getOperationLedger ctx next queryId = getOperationLedger ctx state queryId ∧
      getOperationState ctx next queryId = getOperationState ctx state queryId := by
  unfold extendOperationTtl at ok
  obtain ⟨store, hext_err, hret⟩ := successfulBind ok
  have hext := mapError_eq_ok hext_err
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst next
  have hval := Storage.extend_contract_data_ttl_preserves_value ctx.storage state.store store
    ctx.time .persistent (operationLedgerKey opId) TIMELOCK_TTL_THRESHOLD TIMELOCK_EXTEND_AMOUNT hext
  have hget : getOperationLedger ctx { state with store } queryId =
      getOperationLedger ctx state queryId := by
    simp [getOperationLedger, SDK.Storage.get_spec, hval]
  exact ⟨hget, by simp [getOperationState, hget]⟩

/-! ## Flagship Governance Theorem 1: `scheduleOperation_enforces_minDelay` -/

theorem scheduleOperation_rejects_insufficient_delay
    {ctx : LedgerState.Context} {state : LedgerState.State}
    {opId : ByteArray} {delay minDelay : UInt32}
    (hNotExists : operationExists ctx state opId = .ok false)
    (hMin : getMinDelay ctx state = .ok minDelay)
    (hLt : delay < minDelay) :
    scheduleOperation ctx state opId delay = .error .insufficientDelay := by
  simp [scheduleOperation, hNotExists, hMin, hLt, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

/-- Whenever `0 < minDelay`, `1 < ctx.time.sequence.toNat + minDelay.toNat`
(which holds on every post-genesis Stellar ledger `1 ≤ ctx.time.sequence`, or whenever `2 ≤ minDelay`),
and `ctx.time.sequence.toNat + delay.toNat < 2 ^ 32` (no `u32` saturation), a newly scheduled
operation is strictly `.waiting` — NEVER `.ready` — at `ctx.time.sequence`! -/
theorem scheduleOperation_enforces_minDelay
    {ctx : LedgerState.Context} {state next : LedgerState.State}
    {opId : ByteArray} {delay minDelay : UInt32}
    (hMin : getMinDelay ctx state = .ok minDelay)
    (hMinPos : 0 < minDelay.toNat)
    (hPastDone : DONE_LEDGER.toNat < ctx.time.sequence.toNat + minDelay.toNat)
    (hNoSat : ctx.time.sequence.toNat + delay.toNat < 2 ^ 32)
    (ok : scheduleOperation ctx state opId delay = .ok next) :
    minDelay ≤ delay ∧
      getOperationState ctx next opId = .ok .waiting ∧
      isOperationReady ctx next opId = .ok false := by
  unfold scheduleOperation at ok
  obtain ⟨existsFlag, _, ok⟩ := successfulBind ok
  cases existsFlag with
  | true => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨md, hMin', ok⟩ := successfulBind ok
    have hmd : md = minDelay := Except.ok.inj (hMin'.symm.trans hMin)
    subst md
    by_cases hlt : delay < minDelay
    · simp [hlt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    · have hge : minDelay ≤ delay := UInt32.not_lt.mp hlt
      have hgeNat : minDelay.toNat ≤ delay.toNat := UInt32.le_iff_toNat_le.mp hge
      rw [ite_eq_right hlt] at ok
      obtain ⟨store, hset_err, hret⟩ := successfulBind ok
      have hset := mapError_eq_ok hset_err
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
      have hstore : next.store = store := by rw [← hret]
      let ready := u32SaturatingAdd ctx.time.sequence delay
      have hReadyNat : ready.toNat = ctx.time.sequence.toNat + delay.toNat :=
        u32SaturatingAdd_toNat_of_lt hNoSat
      have hget := SDK.Storage.get_after_set ctx.storage state.store store .persistent
        operationLedgerCodec opId ready hset (operationLedgerCodec_roundtrip ready)
      have hLedger : getOperationLedger ctx next opId = .ok ready := by
        simp [getOperationLedger, hstore, hget, Except.mapError]
      have hNeUnset : (ready == UNSET_LEDGER) = false := by
        apply beq_false_of_ne
        intro hEq
        have : ready.toNat = 0 := by rw [hEq]; rfl
        omega
      have hNeDone : (ready == DONE_LEDGER) = false := by
        apply beq_false_of_ne
        intro hEq
        have h1 : ready.toNat = 1 := by rw [hEq]; rfl
        have hDone1 : DONE_LEDGER.toNat = 1 := rfl
        omega
      have hSeqLt : ctx.time.sequence < ready := by
        rw [UInt32.lt_iff_toNat_lt]
        omega
      have hClass : classifyOperationState ctx.time.sequence ready = .waiting := by
        simp [classifyOperationState, hNeUnset, hNeDone, hSeqLt]
      have hState : getOperationState ctx next opId = .ok .waiting := by
        simp [getOperationState, hLedger, hClass, Bind.bind, Except.bind, Pure.pure, Except.pure]
      refine ⟨hge, hState, ?_⟩
      simp [isOperationReady, hState, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Even without `DONE_LEDGER < seq + minDelay` (including `seq = 0, minDelay = 1`),
`0 < minDelay` without `u32` saturation guarantees a newly scheduled operation is NEVER `.ready`
at the scheduling ledger! -/
theorem scheduleOperation_never_immediately_ready
    {ctx : LedgerState.Context} {state next : LedgerState.State}
    {opId : ByteArray} {delay minDelay : UInt32}
    (hMin : getMinDelay ctx state = .ok minDelay)
    (hMinPos : 0 < minDelay.toNat)
    (hNoSat : ctx.time.sequence.toNat + delay.toNat < 2 ^ 32)
    (ok : scheduleOperation ctx state opId delay = .ok next) :
    isOperationReady ctx next opId = .ok false := by
  by_cases hPast : DONE_LEDGER.toNat < ctx.time.sequence.toNat + minDelay.toNat
  · exact (scheduleOperation_enforces_minDelay hMin hMinPos hPast hNoSat ok).2.2
  · unfold scheduleOperation at ok
    obtain ⟨existsFlag, _, ok⟩ := successfulBind ok
    cases existsFlag with
    | true => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨md, hMin', ok⟩ := successfulBind ok
      have hmd : md = minDelay := Except.ok.inj (hMin'.symm.trans hMin)
      subst md
      by_cases hlt : delay < minDelay
      · simp [hlt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
      · have hgeNat : minDelay.toNat ≤ delay.toNat := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp hlt)
        rw [ite_eq_right hlt] at ok
        obtain ⟨store, hset_err, hret⟩ := successfulBind ok
        have hset := mapError_eq_ok hset_err
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
        have hstore : next.store = store := by rw [← hret]
        let ready := u32SaturatingAdd ctx.time.sequence delay
        have hReadyNat : ready.toNat = ctx.time.sequence.toNat + delay.toNat :=
          u32SaturatingAdd_toNat_of_lt hNoSat
        have hget := SDK.Storage.get_after_set ctx.storage state.store store .persistent
          operationLedgerCodec opId ready hset (operationLedgerCodec_roundtrip ready)
        have hDone1 : DONE_LEDGER.toNat = 1 := rfl
        have hNotReady : classifyOperationState ctx.time.sequence ready ≠ .ready := by
          unfold classifyOperationState
          by_cases h0 : (ready == UNSET_LEDGER) = true
          · simp [h0]
          · by_cases h1 : (ready == DONE_LEDGER) = true
            · simp [h0, h1]
            · have hltSeq : ctx.time.sequence < ready := by
                rw [UInt32.lt_iff_toNat_lt]; omega
              simp [h0, h1, hltSeq]
        have hBeqFalse : (classifyOperationState ctx.time.sequence ready == .ready) = false :=
          beq_false_of_ne hNotReady
        simp [isOperationReady, getOperationState, getOperationLedger, hstore, hget, hBeqFalse,
          Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-! ## Flagship Governance Theorem 2: `executeOperation_requires_ready_and_predecessor_done` -/

theorem executeOperation_requires_ready_and_predecessor_done
    {ctx : LedgerState.Context} {state next : LedgerState.State}
    {opId predecessor : ByteArray}
    (ok : executeOperation ctx state opId predecessor = .ok next) :
    isOperationReady ctx state opId = .ok true ∧
      getOperationState ctx state opId = .ok .ready ∧
      (predecessor.isEmpty = true ∨ predecessor = NO_PREDECESSOR ∨
        isOperationDone ctx state predecessor = .ok true) := by
  unfold executeOperation at ok
  obtain ⟨readyFlag, hReady, ok⟩ := successfulBind ok
  cases readyFlag with
  | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨_, hPredChk, _⟩ := successfulBind ok
    have hStateReady : getOperationState ctx state opId = .ok .ready := by
      unfold isOperationReady at hReady
      obtain ⟨st, hSt, hEq⟩ := successfulBind hReady
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hEq
      have hStEq : st = .ready := eq_of_beq hEq
      subst hStEq; exact hSt
    unfold checkPredecessor at hPredChk
    by_cases hUnsetPred : isUnsetPredecessor predecessor = true
    · unfold isUnsetPredecessor at hUnsetPred
      rcases Bool.or_eq_true_iff.mp hUnsetPred with hEmpty | hZero
      · exact ⟨hReady, hStateReady, .inl hEmpty⟩
      · exact ⟨hReady, hStateReady, .inr (.inl (eq_of_beq hZero))⟩
    · simp only [Bool.not_eq_true] at hUnsetPred
      simp only [hUnsetPred, Bool.false_eq_true, ↓reduceIte] at hPredChk
      obtain ⟨predDone, hPred, hDoneOk⟩ := successfulBind hPredChk
      cases predDone with
      | false => simp [throw, throwThe, MonadExceptOf.throw] at hDoneOk
      | true => exact ⟨hReady, hStateReady, .inr (.inr hPred)⟩

theorem executeOperation_unexecuted_predecessor_rejected
    {ctx : LedgerState.Context} {state : LedgerState.State}
    {opId predecessor : ByteArray}
    (hReady : isOperationReady ctx state opId = .ok true)
    (hHasPred : isUnsetPredecessor predecessor = false)
    (hNotDone : isOperationDone ctx state predecessor = .ok false) :
    executeOperation ctx state opId predecessor = .error .unexecutedPredecessor := by
  simp [executeOperation, checkPredecessor, hReady, hHasPred, hNotDone, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

/-! ## Flagship Governance Theorem 3: `executeOperation_sets_done_and_prevents_replay` -/

/-- Permanent anti-replay across ANY future or arbitrary ledger context `ctx'` on the same contract:
once `executeOperation` succeeds, `DONE_LEDGER = 1` is written to `.persistent` storage, so at every
ledger sequence `ctx'.time.sequence`, `getOperationState` is `.done` and `executeOperation`,
`scheduleOperation`, and `cancelOperation` on `opId` ALL fail! -/
theorem executeOperation_permanent_anti_replay_any_ledger
    {ctx : LedgerState.Context} (ctx' : LedgerState.Context)
    {state next : LedgerState.State} {opId predecessor : ByteArray}
    (ok : executeOperation ctx state opId predecessor = .ok next)
    (hSameContract : ctx'.storage.currentContract = ctx.storage.currentContract)
    (hReadAccess : Storage.enforce ctx'.storage (operationLedgerSlot ctx' opId) .readOnly = .ok ()) :
    getOperationState ctx' next opId = .ok .done ∧
      isOperationDone ctx' next opId = .ok true ∧
      (∀ pred2, executeOperation ctx' next opId pred2 = .error .invalidOperationState) ∧
      (∀ delay2, scheduleOperation ctx' next opId delay2 = .error .operationAlreadyScheduled) ∧
      cancelOperation ctx' next opId = .error .invalidOperationState := by
  unfold executeOperation at ok
  obtain ⟨readyFlag, _, ok⟩ := successfulBind ok
  cases readyFlag with
  | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨_, _, ok⟩ := successfulBind ok
    obtain ⟨store, hset_err, hret⟩ := successfulBind ok
    have hset : SDK.Storage.set ctx.storage state.store .persistent operationLedgerCodec
        opId DONE_LEDGER = .ok store := mapError_eq_ok hset_err
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
    have hstore : next.store = store := by rw [← hret]
    have hSlotEq : operationLedgerSlot ctx' opId = operationLedgerSlot ctx opId := by
      simp [Storage.Context.slot, hSameContract]
    have hVal : Storage.valueAt store (operationLedgerSlot ctx' opId) =
        some (operationLedgerCodec.encodeValue DONE_LEDGER) := by
      rw [hSlotEq]
      exact (Storage.put_contract_data_effect ctx.storage state.store store .persistent
        (operationLedgerKey opId) (operationLedgerCodec.encodeValue DONE_LEDGER) hset).1
    have hGet : SDK.Storage.get ctx'.storage store .persistent operationLedgerCodec opId =
        .ok (some DONE_LEDGER) := by
      rw [SDK.Storage.get_spec]
      simp [operationLedgerCodec, hReadAccess, hVal, Except.map, Except.mapError, DONE_LEDGER]
    have hLedger : getOperationLedger ctx' next opId = .ok DONE_LEDGER := by
      simp [getOperationLedger, hstore, hGet, Except.mapError]
    have hClass : classifyOperationState ctx'.time.sequence DONE_LEDGER = .done := rfl
    have hStateDone : getOperationState ctx' next opId = .ok .done := by
      simp [getOperationState, hLedger, hClass, Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨hStateDone, ?_, ?_, ?_, ?_⟩
    · simp [isOperationDone, hStateDone, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · intro pred2
      simp [executeOperation, isOperationReady, hStateDone, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    · intro delay2
      simp [scheduleOperation, operationExists, hStateDone, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    · simp [cancelOperation, isOperationPending, hStateDone, Bind.bind, Except.bind,
        Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- Direct corollary at `ctx`: once `executeOperation` succeeds, `getOperationState = .ok .done`,
and any subsequent `executeOperation`, `scheduleOperation`, or `cancelOperation` on `opId` fails! -/
theorem executeOperation_sets_done_and_prevents_replay
    {ctx : LedgerState.Context} {state next : LedgerState.State}
    {opId predecessor : ByteArray}
    (ok : executeOperation ctx state opId predecessor = .ok next) :
    getOperationState ctx next opId = .ok .done ∧
      isOperationDone ctx next opId = .ok true ∧
      (∀ pred2, executeOperation ctx next opId pred2 = .error .invalidOperationState) ∧
      (∀ delay2, scheduleOperation ctx next opId delay2 = .error .operationAlreadyScheduled) ∧
      cancelOperation ctx next opId = .error .invalidOperationState := by
  have hWrite : Storage.enforce ctx.storage (operationLedgerSlot ctx opId) .readWrite = .ok () := by
    unfold executeOperation at ok
    obtain ⟨readyFlag, _, ok⟩ := successfulBind ok
    cases readyFlag with
    | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨_, _, ok⟩ := successfulBind ok
      obtain ⟨store, hset_err, _⟩ := successfulBind ok
      exact Storage.write_access_of_put_contract_data_ok _ _ _ _ _ _ (mapError_eq_ok hset_err)
  exact executeOperation_permanent_anti_replay_any_ledger ctx ok rfl
    (Storage.enforce_read_of_write ctx.storage _ hWrite)

/-! ## Flagship Governance Theorem 4: Cancellation & Frame Isolation -/

theorem cancelOperation_cannot_cancel_done
    {ctx : LedgerState.Context} {state : LedgerState.State} {opId : ByteArray}
    (hDone : getOperationState ctx state opId = .ok .done) :
    cancelOperation ctx state opId = .error .invalidOperationState ∧
      LedgerState.runAtomic
        (fun s (id : ByteArray) => (cancelOperation ctx s id).mapError Error.toHostError |>.map ((), ·))
        state opId = (.error (.contractError 4002), state) := by
  have herr : cancelOperation ctx state opId = .error .invalidOperationState := by
    simp [cancelOperation, isOperationPending, hDone, Bind.bind, Except.bind,
      Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  refine ⟨herr, ?_⟩
  apply LedgerState.runAtomic_error
  simp [herr, Except.mapError, Except.map, Error.toHostError]

theorem cancelOperation_resets_to_unset
    {ctx : LedgerState.Context} {state next : LedgerState.State} {opId : ByteArray}
    (ok : cancelOperation ctx state opId = .ok next) :
    isOperationPending ctx state opId = .ok true ∧
      getOperationLedger ctx next opId = .ok UNSET_LEDGER ∧
      getOperationState ctx next opId = .ok .unset ∧
      operationExists ctx next opId = .ok false := by
  unfold cancelOperation at ok
  obtain ⟨pendingFlag, hPend, ok⟩ := successfulBind ok
  cases pendingFlag with
  | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨store, hrem_err, hret⟩ := successfulBind ok
    have hrem : SDK.Storage.remove ctx.storage state.store .persistent operationLedgerCodec opId =
        .ok store := mapError_eq_ok hrem_err
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
    have hstore : next.store = store := by rw [← hret]
    have hget := SDK.Storage.get_after_remove ctx.storage state.store store .persistent
      operationLedgerCodec opId hrem
    have hLedger : getOperationLedger ctx next opId = .ok UNSET_LEDGER := by
      simp [getOperationLedger, hstore, hget, Except.mapError]
    have hClass : classifyOperationState ctx.time.sequence UNSET_LEDGER = .unset := rfl
    have hState : getOperationState ctx next opId = .ok .unset := by
      simp [getOperationState, hLedger, hClass, Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨hPend, hLedger, hState, ?_⟩
    simp [operationExists, hState, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Frame preservation: scheduling, executing, or cancelling `opId` preserves `MinDelay`
(in `.instance` storage) and all distinct operations `otherId ≠ opId` (in `.persistent` storage). -/
theorem scheduleOperation_preserves_other_operations
    {ctx : LedgerState.Context} {state next : LedgerState.State}
    {opId otherId : ByteArray} {delay : UInt32}
    (ok : scheduleOperation ctx state opId delay = .ok next)
    (hNe : otherId ≠ opId) :
    getMinDelay ctx next = getMinDelay ctx state ∧
      getOperationLedger ctx next otherId = getOperationLedger ctx state otherId ∧
      getOperationState ctx next otherId = getOperationState ctx state otherId := by
  unfold scheduleOperation at ok
  obtain ⟨existsFlag, _, ok⟩ := successfulBind ok
  cases existsFlag with
  | true => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨minDelay, _, ok⟩ := successfulBind ok
    by_cases hlt : delay < minDelay
    · simp [hlt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    · rw [ite_eq_right hlt] at ok
      obtain ⟨store, hset_err, hret⟩ := successfulBind ok
      have hset := mapError_eq_ok hset_err
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
      have hstore : next.store = store := by rw [← hret]
      have heff := (Storage.put_contract_data_effect ctx.storage state.store store .persistent
        (operationLedgerKey opId) _ hset).2.2
      have hMinSlot : store (minDelaySlot ctx) = state.store (minDelaySlot ctx) :=
        heff (minDelaySlot ctx) (fun h => by have := congrArg Storage.Slot.durability h; cases this)
      have hOtherSlot : store (operationLedgerSlot ctx otherId) =
          state.store (operationLedgerSlot ctx otherId) :=
        heff (operationLedgerSlot ctx otherId) (fun h =>
          hNe (operationLedgerKey_injective (congrArg Storage.Slot.key h)))
      have hLedger : getOperationLedger ctx next otherId = getOperationLedger ctx state otherId := by
        simp [getOperationLedger, SDK.Storage.get_spec, operationLedgerCodec,
          Storage.valueAt, hstore, hOtherSlot]
      refine ⟨?_, hLedger, by simp [getOperationState, hLedger]⟩
      simp [getMinDelay, SDK.Storage.get_spec, minDelayCodec, Storage.valueAt, hstore, hMinSlot]

theorem executeOperation_preserves_other_operations
    {ctx : LedgerState.Context} {state next : LedgerState.State}
    {opId otherId predecessor : ByteArray}
    (ok : executeOperation ctx state opId predecessor = .ok next)
    (hNe : otherId ≠ opId) :
    getMinDelay ctx next = getMinDelay ctx state ∧
      getOperationLedger ctx next otherId = getOperationLedger ctx state otherId ∧
      getOperationState ctx next otherId = getOperationState ctx state otherId := by
  unfold executeOperation at ok
  obtain ⟨readyFlag, _, ok⟩ := successfulBind ok
  cases readyFlag with
  | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
    obtain ⟨_, _, ok⟩ := successfulBind ok
    obtain ⟨store, hset_err, hret⟩ := successfulBind ok
    have hset := mapError_eq_ok hset_err
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
    have hstore : next.store = store := by rw [← hret]
    have heff := (Storage.put_contract_data_effect ctx.storage state.store store .persistent
      (operationLedgerKey opId) _ hset).2.2
    have hMinSlot : store (minDelaySlot ctx) = state.store (minDelaySlot ctx) :=
      heff (minDelaySlot ctx) (fun h => by have := congrArg Storage.Slot.durability h; cases this)
    have hOtherSlot : store (operationLedgerSlot ctx otherId) =
        state.store (operationLedgerSlot ctx otherId) :=
      heff (operationLedgerSlot ctx otherId) (fun h =>
        hNe (operationLedgerKey_injective (congrArg Storage.Slot.key h)))
    have hLedger : getOperationLedger ctx next otherId = getOperationLedger ctx state otherId := by
      simp [getOperationLedger, SDK.Storage.get_spec, operationLedgerCodec,
        Storage.valueAt, hstore, hOtherSlot]
    refine ⟨?_, hLedger, by simp [getOperationState, hLedger]⟩
    simp [getMinDelay, SDK.Storage.get_spec, minDelayCodec, Storage.valueAt, hstore, hMinSlot]

/-! ## Concrete Governance Lifecycle Non-Vacuity Witness -/

theorem timelock_governance_lifecycle_nonvacuous :
    let contractId : Auth.ContractId := 77#256
    let proposer : BitVec 256 := 88#256
    let inv : Auth.Invocation RuntimeVal := ⟨contractId, "schedule", []⟩
    let opA : ByteArray := ByteArray.mk #[0xAA]
    let opB : ByteArray := ByteArray.mk #[0xBB]
    let opC : ByteArray := ByteArray.mk #[0xCC]
    let ctx1000 : LedgerState.Context :=
      { storage := ⟨contractId, fun _ => some .readWrite, 1000, 1000⟩
        time := { sequence := 1000, maxLiveUntil := 100000 }
        source := proposer }
    let ctx1100 : LedgerState.Context :=
      { ctx1000 with time := { sequence := 1100, maxLiveUntil := 100000 } }
    let ctx5000 : LedgerState.Context :=
      { ctx1000 with time := { sequence := 5000, maxLiveUntil := 100000 } }
    let s0 : LedgerState.State :=
      { store := fun _ => none
        auth := SourceAccountAuth.State.start proposer inv [ .node inv [] ]
        contractTtl := fun _ => none
        events := #[] }
    getMinDelay ctx1000 s0 = .error .minDelayNotSet ∧
      ∃ s1 s2 s3 s4 s5 s6 s7,
        setMinDelay ctx1000 s0 100 = .ok s1 ∧
        scheduleOperation ctx1000 s1 opA 50 = .error .insufficientDelay ∧
        scheduleOperation ctx1000 s1 opA 100 = .ok s2 ∧
        getOperationState ctx1000 s2 opA = .ok .waiting ∧
        executeOperation ctx1000 s2 opA = .error .invalidOperationState ∧
        scheduleOperation ctx1000 s2 opB 100 = .ok s3 ∧
        executeOperation ctx1100 s3 opB opA = .error .unexecutedPredecessor ∧
        executeOperation ctx1100 s3 opA = .ok s4 ∧
        executeOperation ctx1100 s4 opB opA = .ok s5 ∧
        getOperationState ctx5000 s5 opA = .ok .done ∧
        executeOperation ctx5000 s5 opA = .error .invalidOperationState ∧
        scheduleOperation ctx5000 s5 opA 100 = .error .operationAlreadyScheduled ∧
        cancelOperation ctx5000 s5 opA = .error .invalidOperationState ∧
        scheduleOperation ctx1100 s5 opC 100 = .ok s6 ∧
        cancelOperation ctx1100 s6 opC = .ok s7 ∧
        getOperationState ctx1100 s7 opC = .ok .unset := by
  intro contractId proposer inv opA opB opC ctx1000 ctx1100 ctx5000 s0
  have hUnsetMin : getMinDelay ctx1000 s0 = .error .minDelayNotSet := by
    simp [getMinDelay, SDK.Storage.get_spec, minDelayCodec, Storage.enforce_instance,
      Storage.valueAt, s0, Except.mapError]
  refine ⟨hUnsetMin, ?_⟩
  -- 1. setMinDelay 100
  let store1 := Storage.updateSlot s0.store (minDelaySlot ctx1000)
    (some ⟨.u32 (100 : UInt32).toBitVec, none⟩)
  let s1 : LedgerState.State :=
    { s0 with
      store := store1
      events := (SDK.Events.publish s0.events contractId
        [.symbol "min_delay_changed".toUTF8]
        (.vector [.u32 (0 : UInt32).toBitVec, .u32 (100 : UInt32).toBitVec])) }
  have hSetMin : setMinDelay ctx1000 s0 100 = .ok s1 := by
    have hGet0 : getMinDelayOrZero ctx1000 s0 = .ok 0 := by
      simp [getMinDelayOrZero, SDK.Storage.get_spec, minDelayCodec, Storage.enforce_instance,
        Storage.valueAt, s0, Except.mapError]
    have hPut1 : SDK.Storage.set ctx1000.storage s0.store .instance minDelayCodec () 100 = .ok store1 := by
      rw [SDK.Storage.set_spec, Storage.put_contract_data_spec]
      simp [minDelayCodec, Storage.enforce_instance, s0, store1, Storage.Context.ttlForNewEntry]
    have hCid : ctx1000.contractId = contractId := rfl
    simp [setMinDelay, hGet0, hPut1, hCid, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure, s1]
  have hMin1 : getMinDelay ctx1000 s1 = .ok 100 := setMinDelay_then_getMinDelay hSetMin
  have hOpA_absent1 : operationExists ctx1000 s1 opA = .ok false := by
    have hNe : operationLedgerSlot ctx1000 opA ≠ minDelaySlot ctx1000 := by
      intro h; have := congrArg Storage.Slot.durability h; cases this
    simp [operationExists, getOperationState, getOperationLedger, SDK.Storage.get_spec,
      operationLedgerCodec, ctx1000, Storage.enforce, Storage.Access.permits, Storage.valueAt,
      s1, store1, s0, Storage.update_slot_other _ _ _ _ hNe, classifyOperationState,
      UNSET_LEDGER, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hInsuff : scheduleOperation ctx1000 s1 opA 50 = .error .insufficientDelay :=
    scheduleOperation_rejects_insufficient_delay hOpA_absent1 hMin1 (by decide)
  -- 2. scheduleOperation opA 100 at ledger 1000 -> readyLedger = 1100
  let store2 := Storage.updateSlot s1.store (operationLedgerSlot ctx1000 opA)
    (some ⟨.u32 (1100 : UInt32).toBitVec, some 1000⟩)
  let s2 : LedgerState.State :=
    { s1 with
      store := store2
      events := (SDK.Events.publish s1.events contractId
        [.symbol "operation_scheduled".toUTF8, .bytes opA]
        (.u32 (100 : UInt32).toBitVec)) }
  have hSchedA : scheduleOperation ctx1000 s1 opA 100 = .ok s2 := by
    have hNotLt : ¬ ((100 : UInt32) < 100) := by decide
    have hSat : u32SaturatingAdd ctx1000.time.sequence 100 = 1100 := by decide
    have hNe : operationLedgerSlot ctx1000 opA ≠ minDelaySlot ctx1000 := by
      intro h; have := congrArg Storage.Slot.durability h; cases this
    have hPut2 : SDK.Storage.set ctx1000.storage s1.store .persistent operationLedgerCodec opA 1100 =
        .ok store2 := by
      rw [SDK.Storage.set_spec, Storage.put_contract_data_spec]
      simp [operationLedgerCodec, ctx1000, Storage.enforce, Storage.Access.permits,
        s1, store1, s0, Storage.update_slot_other _ _ _ _ hNe, Storage.Context.ttlForNewEntry, store2]
    have hCid : ctx1000.contractId = contractId := rfl
    simp [scheduleOperation, hOpA_absent1, hMin1, hNotLt, hSat, hPut2, hCid,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, s2]
  have hEnfA := scheduleOperation_enforces_minDelay hMin1 (by decide) (by decide) (by decide) hSchedA
  have hEarlyExecA : executeOperation ctx1000 s2 opA = .error .invalidOperationState := by
    simp [executeOperation, hEnfA.2.2, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  -- 3. scheduleOperation opB 100 at ledger 1000 -> readyLedger = 1100
  have hBA_ne : opB ≠ opA := by decide
  have hFrame2B := scheduleOperation_preserves_other_operations hSchedA hBA_ne
  have hMin2 : getMinDelay ctx1000 s2 = .ok 100 := hFrame2B.1.trans hMin1
  have hOpB_absent1 : getOperationState ctx1000 s1 opB = .ok .unset := by
    have hNe : operationLedgerSlot ctx1000 opB ≠ minDelaySlot ctx1000 := by
      intro h; have := congrArg Storage.Slot.durability h; cases this
    simp [getOperationState, getOperationLedger, SDK.Storage.get_spec, operationLedgerCodec,
      ctx1000, Storage.enforce, Storage.Access.permits, Storage.valueAt, s1, store1, s0,
      Storage.update_slot_other _ _ _ _ hNe, classifyOperationState, UNSET_LEDGER,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hOpB_absent2 : operationExists ctx1000 s2 opB = .ok false := by
    simp [operationExists, hFrame2B.2.2.trans hOpB_absent1, Bind.bind, Except.bind, Pure.pure, Except.pure]
  let store3 := Storage.updateSlot s2.store (operationLedgerSlot ctx1000 opB)
    (some ⟨.u32 (1100 : UInt32).toBitVec, some 1000⟩)
  let s3 : LedgerState.State :=
    { s2 with
      store := store3
      events := (SDK.Events.publish s2.events contractId
        [.symbol "operation_scheduled".toUTF8, .bytes opB]
        (.u32 (100 : UInt32).toBitVec)) }
  have hSchedB : scheduleOperation ctx1000 s2 opB 100 = .ok s3 := by
    have hNotLt : ¬ ((100 : UInt32) < 100) := by decide
    have hSat : u32SaturatingAdd ctx1000.time.sequence 100 = 1100 := by decide
    have hNe1 : operationLedgerSlot ctx1000 opB ≠ operationLedgerSlot ctx1000 opA :=
      fun h => hBA_ne (operationLedgerKey_injective (congrArg Storage.Slot.key h))
    have hNe0 : operationLedgerSlot ctx1000 opB ≠ minDelaySlot ctx1000 := by
      intro h; have := congrArg Storage.Slot.durability h; cases this
    have hPut3 : SDK.Storage.set ctx1000.storage s2.store .persistent operationLedgerCodec opB 1100 =
        .ok store3 := by
      rw [SDK.Storage.set_spec, Storage.put_contract_data_spec]
      simp [operationLedgerCodec, ctx1000, Storage.enforce, Storage.Access.permits,
        s2, store2, s1, store1, s0, Storage.update_slot_other _ _ _ _ hNe1,
        Storage.update_slot_other _ _ _ _ hNe0, Storage.Context.ttlForNewEntry, store3]
    have hCid : ctx1000.contractId = contractId := rfl
    simp [scheduleOperation, hOpB_absent2, hMin2, hNotLt, hSat, hPut3, hCid,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, s3]
  -- 4. At ledger 1100, opA and opB both have ledger 1100, so both are .ready (not .done)!
  have hLedgerA3 : getOperationLedger ctx1100 s3 opA = .ok 1100 := by
    have hAB_ne : opA ≠ opB := by decide
    have hNeBA : operationLedgerSlot ctx1000 opA ≠ operationLedgerSlot ctx1000 opB :=
      fun h => hAB_ne (operationLedgerKey_injective (congrArg Storage.Slot.key h))
    simp [getOperationLedger, SDK.Storage.get_spec, operationLedgerCodec, ctx1100, ctx1000,
      Storage.enforce, Storage.Access.permits, Storage.valueAt, s3, store3, s2, store2,
      Storage.update_slot_other _ _ _ _ hNeBA, Storage.update_slot_same,
      Except.map, Except.mapError]
  have hLedgerB3 : getOperationLedger ctx1100 s3 opB = .ok 1100 := by
    simp [getOperationLedger, SDK.Storage.get_spec, operationLedgerCodec, ctx1100, ctx1000,
      Storage.enforce, Storage.Access.permits, Storage.valueAt, s3, store3,
      Storage.update_slot_same, Except.map, Except.mapError]
  have hClass1100 : classifyOperationState 1100 1100 = .ready := by decide
  have hReadyA3 : isOperationReady ctx1100 s3 opA = .ok true := by
    simp [isOperationReady, getOperationState, hLedgerA3, ctx1100, hClass1100,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hDoneA3_false : isOperationDone ctx1100 s3 opA = .ok false := by
    simp [isOperationDone, getOperationState, hLedgerA3, ctx1100, hClass1100,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hReadyB3 : isOperationReady ctx1100 s3 opB = .ok true := by
    simp [isOperationReady, getOperationState, hLedgerB3, ctx1100, hClass1100,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hPredA_nonempty : isUnsetPredecessor opA = false := by decide
  have hBlockedB : executeOperation ctx1100 s3 opB opA = .error .unexecutedPredecessor :=
    executeOperation_unexecuted_predecessor_rejected hReadyB3 hPredA_nonempty hDoneA3_false
  -- 5. Execute opA at ledger 1100 -> s4
  let store4 := Storage.updateSlot s3.store (operationLedgerSlot ctx1100 opA)
    (some ⟨.u32 DONE_LEDGER.toBitVec, some 1000⟩)
  let s4 : LedgerState.State :=
    { s3 with
      store := store4
      events := (SDK.Events.publish s3.events contractId
        [.symbol "operation_executed".toUTF8, .bytes opA]
        (.bytes ByteArray.empty)) }
  have hExecA : executeOperation ctx1100 s3 opA = .ok s4 := by
    have hAB_ne : opA ≠ opB := by decide
    have hNeBA : operationLedgerSlot ctx1000 opA ≠ operationLedgerSlot ctx1000 opB :=
      fun h => hAB_ne (operationLedgerKey_injective (congrArg Storage.Slot.key h))
    have hPut4 : SDK.Storage.set ctx1100.storage s3.store .persistent operationLedgerCodec
        opA DONE_LEDGER = .ok store4 := by
      rw [SDK.Storage.set_spec, Storage.put_contract_data_spec]
      simp [operationLedgerCodec, ctx1100, ctx1000, Storage.enforce, Storage.Access.permits,
        s3, store3, s2, store2, Storage.update_slot_other _ _ _ _ hNeBA, store4]
    have hNoPred : isUnsetPredecessor ByteArray.empty = true := by decide
    have hCid : ctx1100.contractId = contractId := rfl
    simp [executeOperation, checkPredecessor, hReadyA3, hNoPred, hPut4, hCid,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, s4]
  -- 6. Now opA is .done and opB is still .ready in s4, so executeOperation opB opA -> s5!
  have hDoneA4 : isOperationDone ctx1100 s4 opA = .ok true :=
    (executeOperation_sets_done_and_prevents_replay hExecA).2.1
  have hFrame4B := executeOperation_preserves_other_operations hExecA hBA_ne
  have hReadyB4 : isOperationReady ctx1100 s4 opB = .ok true := by
    simp [isOperationReady, getOperationState, hFrame4B.2.1.trans hLedgerB3, ctx1100, hClass1100,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  let store5 := Storage.updateSlot s4.store (operationLedgerSlot ctx1100 opB)
    (some ⟨.u32 DONE_LEDGER.toBitVec, some 1000⟩)
  let s5 : LedgerState.State :=
    { s4 with
      store := store5
      events := (SDK.Events.publish s4.events contractId
        [.symbol "operation_executed".toUTF8, .bytes opB]
        (.bytes opA)) }
  have hExecB : executeOperation ctx1100 s4 opB opA = .ok s5 := by
    have hNe1 : operationLedgerSlot ctx1000 opB ≠ operationLedgerSlot ctx1000 opA :=
      fun h => hBA_ne (operationLedgerKey_injective (congrArg Storage.Slot.key h))
    have hPut5 : SDK.Storage.set ctx1100.storage s4.store .persistent operationLedgerCodec
        opB DONE_LEDGER = .ok store5 := by
      rw [SDK.Storage.set_spec, Storage.put_contract_data_spec]
      simp [operationLedgerCodec, ctx1100, ctx1000, Storage.enforce, Storage.Access.permits,
        s4, store4, s3, store3, Storage.update_slot_other _ _ _ _ hNe1, store5]
    have hCid : ctx1100.contractId = contractId := rfl
    simp [executeOperation, checkPredecessor, hReadyB4, hPredA_nonempty, hDoneA4, hPut5, hCid,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, s5]
  -- 7. Permanent anti-replay on opA in s5 even at future ledger 5000!
  have hAB_ne : opA ≠ opB := by decide
  have hLedgerA5_5000 : getOperationLedger ctx5000 s5 opA = .ok DONE_LEDGER := by
    have hNeBA : operationLedgerSlot ctx1000 opA ≠ operationLedgerSlot ctx1000 opB :=
      fun h => hAB_ne (operationLedgerKey_injective (congrArg Storage.Slot.key h))
    simp [getOperationLedger, SDK.Storage.get_spec, operationLedgerCodec, ctx5000, ctx1100, ctx1000,
      Storage.enforce, Storage.Access.permits, Storage.valueAt, s5, store5, s4, store4,
      Storage.update_slot_other _ _ _ _ hNeBA, Storage.update_slot_same, DONE_LEDGER,
      Except.map, Except.mapError]
  have hStateA5_5000 : getOperationState ctx5000 s5 opA = .ok .done := by
    have hc : classifyOperationState 5000 DONE_LEDGER = .done := rfl
    simp [getOperationState, hLedgerA5_5000, ctx5000, hc, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hExecReplay : executeOperation ctx5000 s5 opA = .error .invalidOperationState := by
    simp [executeOperation, isOperationReady, hStateA5_5000, Bind.bind, Except.bind,
      Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  have hSchedReplay : scheduleOperation ctx5000 s5 opA 100 = .error .operationAlreadyScheduled := by
    simp [scheduleOperation, operationExists, hStateA5_5000, Bind.bind, Except.bind,
      Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  have hCancelReplay : cancelOperation ctx5000 s5 opA = .error .invalidOperationState :=
    (cancelOperation_cannot_cancel_done hStateA5_5000).1
  -- 8. Schedule opC at ledger 1100 -> s6, then cancelOperation opC -> s7 (.unset)!
  have hCA_ne : opC ≠ opA := by decide
  have hCB_ne : opC ≠ opB := by decide
  have hNeCA : operationLedgerSlot ctx1000 opC ≠ operationLedgerSlot ctx1000 opA :=
    fun h => hCA_ne (operationLedgerKey_injective (congrArg Storage.Slot.key h))
  have hNeCB : operationLedgerSlot ctx1000 opC ≠ operationLedgerSlot ctx1000 opB :=
    fun h => hCB_ne (operationLedgerKey_injective (congrArg Storage.Slot.key h))
  have hNeCMin : operationLedgerSlot ctx1000 opC ≠ minDelaySlot ctx1000 := by
    intro h; have := congrArg Storage.Slot.durability h; cases this
  have hOpC_absent5 : operationExists ctx1100 s5 opC = .ok false := by
    simp [operationExists, getOperationState, getOperationLedger, SDK.Storage.get_spec,
      operationLedgerCodec, ctx1100, ctx1000, Storage.enforce, Storage.Access.permits,
      Storage.valueAt, s5, store5, s4, store4, s3, store3, s2, store2, s1, store1, s0,
      Storage.update_slot_other _ _ _ _ hNeCB, Storage.update_slot_other _ _ _ _ hNeCA,
      Storage.update_slot_other _ _ _ _ hNeCMin, classifyOperationState, UNSET_LEDGER,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hMin5 : getMinDelay ctx1100 s5 = .ok 100 := by
    have hMinNeA : minDelaySlot ctx1000 ≠ operationLedgerSlot ctx1000 opA :=
      fun h => by have := congrArg Storage.Slot.durability h; cases this
    have hMinNeB : minDelaySlot ctx1000 ≠ operationLedgerSlot ctx1000 opB :=
      fun h => by have := congrArg Storage.Slot.durability h; cases this
    simp [getMinDelay, SDK.Storage.get_spec, minDelayCodec, ctx1100, ctx1000,
      Storage.enforce_instance, Storage.valueAt, s5, store5, s4, store4, s3, store3,
      s2, store2, s1, store1, Storage.update_slot_other _ _ _ _ hMinNeB,
      Storage.update_slot_other _ _ _ _ hMinNeA, Storage.update_slot_same,
      Except.map, Except.mapError]
  let store6 := Storage.updateSlot s5.store (operationLedgerSlot ctx1100 opC)
    (some ⟨.u32 (1200 : UInt32).toBitVec, some 1000⟩)
  let s6 : LedgerState.State :=
    { s5 with
      store := store6
      events := (SDK.Events.publish s5.events contractId
        [.symbol "operation_scheduled".toUTF8, .bytes opC]
        (.u32 (100 : UInt32).toBitVec)) }
  have hSchedC : scheduleOperation ctx1100 s5 opC 100 = .ok s6 := by
    have hNotLt : ¬ ((100 : UInt32) < 100) := by decide
    have hSat : u32SaturatingAdd ctx1100.time.sequence 100 = 1200 := by decide
    have hPut6 : SDK.Storage.set ctx1100.storage s5.store .persistent operationLedgerCodec opC 1200 =
        .ok store6 := by
      rw [SDK.Storage.set_spec, Storage.put_contract_data_spec]
      simp [operationLedgerCodec, ctx1100, ctx1000, Storage.enforce, Storage.Access.permits,
        s5, store5, s4, store4, s3, store3, s2, store2, s1, store1, s0,
        Storage.update_slot_other _ _ _ _ hNeCB, Storage.update_slot_other _ _ _ _ hNeCA,
        Storage.update_slot_other _ _ _ _ hNeCMin, Storage.Context.ttlForNewEntry, store6]
    have hCid : ctx1100.contractId = contractId := rfl
    simp [scheduleOperation, hOpC_absent5, hMin5, hNotLt, hSat, hPut6, hCid,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, s6]
  have hWaitingC : getOperationState ctx1100 s6 opC = .ok .waiting :=
    (scheduleOperation_enforces_minDelay hMin5 (by decide) (by decide) (by decide) hSchedC).2.1
  have hPendC : isOperationPending ctx1100 s6 opC = .ok true := by
    simp [isOperationPending, hWaitingC, Bind.bind, Except.bind, Pure.pure, Except.pure]
  let store7 := Storage.updateSlot s6.store (operationLedgerSlot ctx1100 opC) none
  let s7 : LedgerState.State :=
    { s6 with
      store := store7
      events := (SDK.Events.publish s6.events contractId
        [.symbol "operation_cancelled".toUTF8, .bytes opC]
        (.map [])) }
  have hCancelC : cancelOperation ctx1100 s6 opC = .ok s7 := by
    have hDel7 : SDK.Storage.remove ctx1100.storage s6.store .persistent operationLedgerCodec opC =
        .ok store7 := by
      rw [SDK.Storage.remove_spec, Storage.del_contract_data_spec]
      simp [operationLedgerCodec, ctx1100, ctx1000, Storage.enforce, Storage.Access.permits,
        Except.map, store7]
    have hCid : ctx1100.contractId = contractId := rfl
    simp [cancelOperation, hPendC, hDel7, hCid, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure, s7]
  have hResetC : getOperationState ctx1100 s7 opC = .ok .unset :=
    (cancelOperation_resets_to_unset hCancelC).2.2.1
  exact ⟨s1, s2, s3, s4, s5, s6, s7, hSetMin, hInsuff, hSchedA, hEnfA.2.1, hEarlyExecA,
    hSchedB, hBlockedB, hExecA, hExecB, hStateA5_5000, hExecReplay, hSchedReplay, hCancelReplay,
    hSchedC, hCancelC, hResetC⟩

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.Timelock
