import SorobanLean.Host.LedgerState
import SorobanLean.Host.StellarAsset
import SorobanLean.ProofAudit
import SorobanLean.SDK.StorageCodecs

namespace SorobanLean.OpenZeppelin.RoleTransfer

open SorobanLean.Host
open SorobanLean.SDK
open SorobanLean.SDK.StorageCodecs (KeyCodec ValCodec)

/-- Pending two-step role transfer record matching `stellar_access::role_transfer::PendingTransfer`
in OpenZeppelin Stellar `0.8.0` (`#[contracttype] struct PendingTransfer { address, live_until_ledger }`). -/
structure PendingTransfer where
  address : StellarAsset.Address
  liveUntilLedger : UInt32
  deriving DecidableEq

/-- Exact `#[contracttype]` ScMap codec for `PendingTransfer`
(`[(.symbol "address", ...), (.symbol "live_until_ledger", ...)]`). -/
def pendingTransferCodec : ValCodec PendingTransfer :=
  (ValCodec.map2 "address" "live_until_ledger" (by decide) ValCodec.address ValCodec.u32).iso
    (fun (addr, ttl) => ⟨addr, ttl⟩)
    (fun p => (p.address, p.liveUntilLedger))
    (fun ⟨_, _⟩ => rfl)

/-- Errors returned by OpenZeppelin Stellar `0.8.0` `role_transfer` (`RoleTransferError` 2200..2203)
together with underlying Soroban host errors. -/
inductive Error where
  | noPendingTransfer
  | invalidLiveUntilLedger
  | transferExpired
  | invalidPendingAccount
  | host (err : HostError)
  deriving DecidableEq, Repr

/-- Convert a `RoleTransfer.Error` into the corresponding Soroban `HostError`
(`RoleTransferError` codes `2200..2203`). -/
def Error.toHostError : Error → HostError
  | .noPendingTransfer => .contractError 2200
  | .invalidLiveUntilLedger => .contractError 2201
  | .invalidPendingAccount => .contractError 2202
  | .transferExpired => .contractError 2203
  | .host err => err

/-- Read the active role holder stored at `activeKey` in `.instance` storage. -/
def getActiveRole (ctx : LedgerState.Context) (state : LedgerState.State)
    (activeKey : KeyCodec Unit) : Except Error (Option StellarAsset.Address) :=
  (StorageCodecs.ledgerGet ctx state .instance activeKey ValCodec.address ()).mapError .host

/-- Read the raw `PendingTransfer` entry stored at `pendingKey` in `.temporary` storage. -/
def getPendingTransfer (ctx : LedgerState.Context) (state : LedgerState.State)
    (pendingKey : KeyCodec Unit) : Except Error (Option PendingTransfer) :=
  (StorageCodecs.ledgerGet ctx state .temporary pendingKey pendingTransferCodec ()).mapError .host

/-- Pure query checking whether `pendingKey` holds a non-expired `PendingTransfer`
(`ctx.time.sequence ≤ pending.liveUntilLedger`). -/
def isActivePendingTransfer (ctx : LedgerState.Context) (state : LedgerState.State)
    (pendingKey : KeyCodec Unit) : Except Error Bool := do
  match ← getPendingTransfer ctx state pendingKey with
  | some pending => return decide (ctx.time.sequence ≤ pending.liveUntilLedger)
  | none => return false

/-- Exact `stellar_access::role_transfer::has_active_pending_transfer` (`0.8.0`):
returns `(true, state)` if `pendingKey` holds a `PendingTransfer` with
`ctx.time.sequence ≤ pending.liveUntilLedger`; if an expired entry is still present in
`.temporary` storage, removes it as cleanup and returns `(false, cleanedState)`. -/
def hasActivePendingTransfer (ctx : LedgerState.Context) (state : LedgerState.State)
    (pendingKey : KeyCodec Unit) : Except Error (Bool × LedgerState.State) := do
  match ← getPendingTransfer ctx state pendingKey with
  | some pending =>
    if ctx.time.sequence ≤ pending.liveUntilLedger then
      return (true, state)
    else
      let cleaned ← (StorageCodecs.ledgerRemove ctx state .temporary
        pendingKey pendingTransferCodec ()).mapError .host
      return (false, cleaned)
  | none => return (false, state)

/-- Exact `stellar_access::role_transfer::transfer_role` (`0.8.0`):
- When `liveUntilLedger = 0`, cancels an active pending transfer after verifying
  `ctx.time.sequence ≤ pending.liveUntilLedger` and `pending.address = newAddr`,
  removing `pendingKey` from `.temporary` storage.
- Otherwise requires `ctx.time.sequence ≤ liveUntilLedger ∧ liveUntilLedger ≤ ctx.time.maxLiveUntil`
  and writes `PendingTransfer { address := newAddr, liveUntilLedger }` to `.temporary` storage. -/
def transferRole (ctx : LedgerState.Context) (state : LedgerState.State)
    (pendingKey : KeyCodec Unit) (newAddr : StellarAsset.Address)
    (liveUntilLedger : UInt32) : Except Error LedgerState.State := do
  if liveUntilLedger = 0 then
    let some pending ← getPendingTransfer ctx state pendingKey
      | throw .noPendingTransfer
    if pending.liveUntilLedger < ctx.time.sequence then
      throw .noPendingTransfer
    if pending.address ≠ newAddr then
      throw .invalidPendingAccount
    (StorageCodecs.ledgerRemove ctx state .temporary pendingKey pendingTransferCodec ()).mapError .host
  else
    if liveUntilLedger < ctx.time.sequence ∨ ctx.time.maxLiveUntil < liveUntilLedger then
      throw .invalidLiveUntilLedger
    let pending : PendingTransfer := ⟨newAddr, liveUntilLedger⟩
    (StorageCodecs.ledgerSet ctx state .temporary pendingKey pendingTransferCodec () pending).mapError .host

/-- Exact `stellar_access::role_transfer::accept_transfer` (`0.8.0`):
reads `PendingTransfer` from `.temporary` `pendingKey`, enforces
`ctx.time.sequence ≤ pending.liveUntilLedger`, authorizes `pending.address` via
`LedgerState.authorizeAddress`, removes `.temporary` `pendingKey`, and writes
`pending.address` to `.instance` `activeKey`. -/
def acceptTransfer (ctx : LedgerState.Context) (state : LedgerState.State)
    (activeKey pendingKey : KeyCodec Unit) :
    Except Error (StellarAsset.Address × LedgerState.State) := do
  let some pending ← getPendingTransfer ctx state pendingKey
    | throw .noPendingTransfer
  if pending.liveUntilLedger < ctx.time.sequence then
    throw .transferExpired
  let authed ← (LedgerState.authorizeAddress ctx state pending.address.toStrKey).mapError .host
  let cleared ← (StorageCodecs.ledgerRemove ctx authed .temporary
    pendingKey pendingTransferCodec ()).mapError .host
  let updated ← (StorageCodecs.ledgerSet ctx cleared .instance
    activeKey ValCodec.address () pending.address).mapError .host
  return (pending.address, updated)

/-! ## Security and Frame Preservation Theorems -/

theorem hasActivePendingTransfer_active (ctx : LedgerState.Context) (state : LedgerState.State)
    (pendingKey : KeyCodec Unit) (pending : PendingTransfer)
    (hGet : getPendingTransfer ctx state pendingKey = .ok (some pending))
    (hLive : ctx.time.sequence ≤ pending.liveUntilLedger) :
    hasActivePendingTransfer ctx state pendingKey = .ok (true, state) := by
  simp [hasActivePendingTransfer, hGet, hLive, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem hasActivePendingTransfer_none (ctx : LedgerState.Context) (state : LedgerState.State)
    (pendingKey : KeyCodec Unit)
    (hGet : getPendingTransfer ctx state pendingKey = .ok none) :
    hasActivePendingTransfer ctx state pendingKey = .ok (false, state) := by
  simp [hasActivePendingTransfer, hGet, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem hasActivePendingTransfer_expired_cleans_up (ctx : LedgerState.Context)
    (state next : LedgerState.State) (pendingKey : KeyCodec Unit) (pending : PendingTransfer)
    (hGet : getPendingTransfer ctx state pendingKey = .ok (some pending))
    (hExpired : pending.liveUntilLedger < ctx.time.sequence)
    (hOk : hasActivePendingTransfer ctx state pendingKey = .ok (false, next)) :
    getPendingTransfer ctx next pendingKey = .ok none := by
  have hNotLe : ¬ ctx.time.sequence ≤ pending.liveUntilLedger := UInt32.not_le.mpr hExpired
  simp only [hasActivePendingTransfer, hGet, hNotLe, ↓reduceIte, Bind.bind, Except.bind] at hOk
  obtain ⟨cleaned, hRem, hPure⟩ := successfulBind hOk
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
  rcases hPure with ⟨_, rfl⟩
  have hCleared := StorageCodecs.ledgerGet_after_ledgerRemove_same ctx state cleaned .temporary
    pendingKey pendingTransferCodec () (mapError_eq_ok hRem)
  simp [getPendingTransfer, hCleared, Except.mapError]

/-- Cancelling an active pending transfer (`liveUntilLedger = 0`) with matching `newAddr`
clears the `.temporary` `pendingKey` slot. -/
theorem transferRole_cancel_clears_pending (ctx : LedgerState.Context)
    (state next : LedgerState.State) (pendingKey : KeyCodec Unit)
    (newAddr : StellarAsset.Address)
    (hCancel : transferRole ctx state pendingKey newAddr 0 = .ok next) :
    (∃ pending,
      getPendingTransfer ctx state pendingKey = .ok (some pending) ∧
      ctx.time.sequence ≤ pending.liveUntilLedger ∧
      pending.address = newAddr) ∧
    getPendingTransfer ctx next pendingKey = .ok none := by
  unfold transferRole at hCancel
  simp only [↓reduceIte, Bind.bind, Except.bind] at hCancel
  obtain ⟨opt, hGet, hRest⟩ := successfulBind hCancel
  cases opt with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at hRest
  | some pending =>
    dsimp only at hRest
    by_cases hExp : pending.liveUntilLedger < ctx.time.sequence
    · simp [hExp, throw, throwThe, MonadExceptOf.throw] at hRest
    · simp only [hExp, ↓reduceIte] at hRest
      by_cases hAddr : pending.address ≠ newAddr
      · simp [hAddr, throw, throwThe, MonadExceptOf.throw] at hRest
      · simp only [hAddr, ↓reduceIte] at hRest
        have hEqAddr : pending.address = newAddr := Classical.not_not.mp hAddr
        have hCleared := StorageCodecs.ledgerGet_after_ledgerRemove_same ctx state next .temporary
          pendingKey pendingTransferCodec () (mapError_eq_ok hRest)
        exact ⟨⟨pending, hGet, UInt32.not_lt.mp hExp, hEqAddr⟩,
          by simp [getPendingTransfer, hCleared, Except.mapError]⟩

/-- Cancelling when no pending transfer exists is rejected with `.noPendingTransfer`. -/
theorem transferRole_cancel_missing_rejected (ctx : LedgerState.Context)
    (state : LedgerState.State) (pendingKey : KeyCodec Unit) (newAddr : StellarAsset.Address)
    (hNone : getPendingTransfer ctx state pendingKey = .ok none) :
    transferRole ctx state pendingKey newAddr 0 = .error .noPendingTransfer := by
  simp [transferRole, hNone, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Cancelling with a mismatched `newAddr` on an active pending transfer is rejected with
`.invalidPendingAccount`. -/
theorem transferRole_cancel_wrong_address_rejected (ctx : LedgerState.Context)
    (state : LedgerState.State) (pendingKey : KeyCodec Unit)
    (newAddr : StellarAsset.Address) (pending : PendingTransfer)
    (hSome : getPendingTransfer ctx state pendingKey = .ok (some pending))
    (hLive : ctx.time.sequence ≤ pending.liveUntilLedger)
    (hWrong : pending.address ≠ newAddr) :
    transferRole ctx state pendingKey newAddr 0 = .error .invalidPendingAccount := by
  simp [transferRole, hSome, UInt32.not_lt.mpr hLive, hWrong,
    Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Non-zero `liveUntilLedger` in the past (`liveUntilLedger < ctx.time.sequence`) is rejected
with `.invalidLiveUntilLedger`. -/
theorem transferRole_rejects_past_deadline (ctx : LedgerState.Context)
    (state : LedgerState.State) (pendingKey : KeyCodec Unit)
    (newAddr : StellarAsset.Address) (liveUntilLedger : UInt32)
    (hNonZero : liveUntilLedger ≠ 0)
    (hPast : liveUntilLedger < ctx.time.sequence) :
    transferRole ctx state pendingKey newAddr liveUntilLedger = .error .invalidLiveUntilLedger := by
  simp [transferRole, hNonZero, hPast, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Non-zero `liveUntilLedger` exceeding `ctx.time.maxLiveUntil` is rejected with
`.invalidLiveUntilLedger`. -/
theorem transferRole_rejects_excessive_deadline (ctx : LedgerState.Context)
    (state : LedgerState.State) (pendingKey : KeyCodec Unit)
    (newAddr : StellarAsset.Address) (liveUntilLedger : UInt32)
    (hNonZero : liveUntilLedger ≠ 0)
    (hExceeds : ctx.time.maxLiveUntil < liveUntilLedger) :
    transferRole ctx state pendingKey newAddr liveUntilLedger = .error .invalidLiveUntilLedger := by
  simp [transferRole, hNonZero, hExceeds, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- `acceptTransfer` rejects any expired `PendingTransfer` (`pending.liveUntilLedger < ctx.time.sequence`)
with `.transferExpired`, even if its underlying `.temporary` entry is still physically present. -/
theorem acceptTransfer_expired_rejected (ctx : LedgerState.Context)
    (state : LedgerState.State) (activeKey pendingKey : KeyCodec Unit)
    (pending : PendingTransfer)
    (hSome : getPendingTransfer ctx state pendingKey = .ok (some pending))
    (hExpired : pending.liveUntilLedger < ctx.time.sequence) :
    acceptTransfer ctx state activeKey pendingKey = .error .transferExpired := by
  simp [acceptTransfer, hSome, hExpired, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- `acceptTransfer` rejects when no pending transfer exists with `.noPendingTransfer`. -/
theorem acceptTransfer_missing_rejected (ctx : LedgerState.Context)
    (state : LedgerState.State) (activeKey pendingKey : KeyCodec Unit)
    (hNone : getPendingTransfer ctx state pendingKey = .ok none) :
    acceptTransfer ctx state activeKey pendingKey = .error .noPendingTransfer := by
  simp [acceptTransfer, hNone, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Atomic invocation wrapper lifting `acceptTransfer` to `Except HostError`. -/
def acceptTransferHost (ctx : LedgerState.Context) (activeKey pendingKey : KeyCodec Unit)
    (state : LedgerState.State) (_req : Unit) :
    Except HostError (StellarAsset.Address × LedgerState.State) :=
  (acceptTransfer ctx state activeKey pendingKey).mapError Error.toHostError

/-- If authorization for `pending.address` fails during `acceptTransfer`, the call aborts with
`.error (.host err)` and atomic execution rolls back completely to `state`. -/
theorem acceptTransfer_unauthorized_rollback (ctx : LedgerState.Context)
    (state : LedgerState.State) (activeKey pendingKey : KeyCodec Unit)
    (pending : PendingTransfer) (err : HostError)
    (hSome : getPendingTransfer ctx state pendingKey = .ok (some pending))
    (hLive : ctx.time.sequence ≤ pending.liveUntilLedger)
    (hAuthFail : LedgerState.authorizeAddress ctx state pending.address.toStrKey = .error err) :
    acceptTransfer ctx state activeKey pendingKey = .error (.host err) ∧
      LedgerState.runAtomic (acceptTransferHost ctx activeKey pendingKey) state () =
        (.error err, state) := by
  have hFail : acceptTransfer ctx state activeKey pendingKey = .error (.host err) := by
    simp [acceptTransfer, hSome, UInt32.not_lt.mpr hLive, hAuthFail,
      Bind.bind, Except.bind, Except.mapError]
  refine ⟨hFail, ?_⟩
  apply LedgerState.runAtomic_error
  simp [acceptTransferHost, hFail, Except.mapError, Error.toHostError]

/-- Storage frame isolation for `transferRole`: every slot other than `.temporary` `pendingKey`
(including `.instance` `activeKey` and all `.persistent` slots) is preserved unchanged. -/
theorem transferRole_preserves_other_slot (ctx : LedgerState.Context)
    (state next : LedgerState.State) (pendingKey : KeyCodec Unit)
    (newAddr : StellarAsset.Address) (liveUntilLedger : UInt32)
    (hOk : transferRole ctx state pendingKey newAddr liveUntilLedger = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hOther : slot ≠ ctx.storage.slot .temporary (pendingKey.encode ())) :
    next.store slot = state.store slot := by
  unfold transferRole at hOk
  by_cases hZero : liveUntilLedger = 0
  · simp only [hZero, ↓reduceIte, Bind.bind, Except.bind] at hOk
    obtain ⟨opt, _, hOk⟩ := successfulBind hOk
    cases opt with
    | none => simp [throw, throwThe, MonadExceptOf.throw] at hOk
    | some pending =>
      dsimp only at hOk
      split at hOk
      · simp [throw, throwThe, MonadExceptOf.throw] at hOk
      · split at hOk
        · simp [throw, throwThe, MonadExceptOf.throw] at hOk
        · exact StorageCodecs.ledgerRemove_preserves_other_slot ctx state next .temporary
            pendingKey pendingTransferCodec () (mapError_eq_ok hOk) slot hOther
  · simp only [hZero, ↓reduceIte, Bind.bind, Except.bind] at hOk
    split at hOk
    · simp [throw, throwThe, MonadExceptOf.throw] at hOk
    · exact StorageCodecs.ledgerSet_preserves_other_slot ctx state next .temporary
        pendingKey pendingTransferCodec () _ (mapError_eq_ok hOk) slot hOther

/-- Storage frame isolation for `acceptTransfer`: every non-nonce slot other than
`.temporary` `pendingKey` and `.instance` `activeKey` (including all `.persistent` slots)
is preserved unchanged. -/
theorem acceptTransfer_preserves_other_slot (ctx : LedgerState.Context)
    (state next : LedgerState.State) (activeKey pendingKey : KeyCodec Unit)
    (accepted : StellarAsset.Address)
    (hOk : acceptTransfer ctx state activeKey pendingKey = .ok (accepted, next))
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNotPending : slot ≠ ctx.storage.slot .temporary (pendingKey.encode ()))
    (hNotActive : slot ≠ ctx.storage.slot .instance (activeKey.encode ()))
    (hNonNonce : ∀ nk, slot ≠ LedgerState.nonceSlot nk) :
    next.store slot = state.store slot := by
  unfold acceptTransfer at hOk
  obtain ⟨opt, _, hOk⟩ := successfulBind hOk
  cases opt with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at hOk
  | some pending =>
    dsimp only at hOk
    by_cases hExp : pending.liveUntilLedger < ctx.time.sequence
    · simp [hExp, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
    · simp only [hExp, ↓reduceIte] at hOk
      obtain ⟨authed, hAuth, hOk⟩ := successfulBind hOk
      obtain ⟨cleared, hRem, hOk⟩ := successfulBind hOk
      obtain ⟨updated, hSet, hPure⟩ := successfulBind hOk
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨_, rfl⟩
      have h1 := StorageCodecs.ledgerSet_preserves_other_slot ctx cleared updated .instance
        activeKey ValCodec.address () pending.address (mapError_eq_ok hSet) slot hNotActive
      have h2 := StorageCodecs.ledgerRemove_preserves_other_slot ctx authed cleared .temporary
        pendingKey pendingTransferCodec () (mapError_eq_ok hRem) slot hNotPending
      have h3 := LedgerState.authorizeAddress_preserves_non_nonce_slots (mapError_eq_ok hAuth)
        slot hNonNonce
      exact h1.trans (h2.trans h3)

/-- Post-state of a successful non-cancellation `transferRole`: `PendingTransfer` is stored in
`.temporary` `pendingKey`, while `.instance` `activeKey` remains unchanged! -/
theorem transferRole_sets_pending_and_preserves_active (ctx : LedgerState.Context)
    (state next : LedgerState.State) (activeKey pendingKey : KeyCodec Unit)
    (newAddr : StellarAsset.Address) (liveUntilLedger : UInt32)
    (hNonZero : liveUntilLedger ≠ 0)
    (hOk : transferRole ctx state pendingKey newAddr liveUntilLedger = .ok next) :
    ctx.time.sequence ≤ liveUntilLedger ∧
      liveUntilLedger ≤ ctx.time.maxLiveUntil ∧
      getPendingTransfer ctx next pendingKey = .ok (some ⟨newAddr, liveUntilLedger⟩) ∧
      getActiveRole ctx next activeKey = getActiveRole ctx state activeKey := by
  have hPreserve := transferRole_preserves_other_slot ctx state next pendingKey newAddr
    liveUntilLedger hOk (ctx.storage.slot .instance (activeKey.encode ()))
    (fun hEq => by cases congrArg Host.Storage.Slot.durability hEq)
  unfold transferRole at hOk
  simp only [hNonZero, ↓reduceIte, Bind.bind, Except.bind] at hOk
  by_cases hBad : liveUntilLedger < ctx.time.sequence ∨ ctx.time.maxLiveUntil < liveUntilLedger
  · simp [hBad, throw, throwThe, MonadExceptOf.throw] at hOk
  · simp only [hBad, ↓reduceIte] at hOk
    have hLow : ctx.time.sequence ≤ liveUntilLedger :=
      UInt32.not_lt.mp fun hLt => hBad (.inl hLt)
    have hHigh : liveUntilLedger ≤ ctx.time.maxLiveUntil :=
      UInt32.not_lt.mp fun hGt => hBad (.inr hGt)
    have hRead := StorageCodecs.ledgerGet_after_ledgerSet_same ctx state next .temporary
      pendingKey pendingTransferCodec () ⟨newAddr, liveUntilLedger⟩ (mapError_eq_ok hOk)
    refine ⟨hLow, hHigh, by simp [getPendingTransfer, hRead, Except.mapError], ?_⟩
    simp only [getActiveRole, StorageCodecs.ledgerGet_congr_slot ctx next state .instance
      activeKey ValCodec.address () hPreserve]

/-- End-to-end two-step role transfer theorem: initiating `transferRole` (`liveUntilLedger ≠ 0`)
followed by `acceptTransfer` sets the `.instance` active role to `newAddr` and clears the
`.temporary` `pendingKey` entry. -/
theorem transferRole_acceptTransfer_updates_active_and_clears_pending
    (ctx : LedgerState.Context) (state mid final : LedgerState.State)
    (activeKey pendingKey : KeyCodec Unit)
    (newAddr accepted : StellarAsset.Address) (liveUntilLedger : UInt32)
    (hNonZero : liveUntilLedger ≠ 0)
    (hInit : transferRole ctx state pendingKey newAddr liveUntilLedger = .ok mid)
    (hAccept : acceptTransfer ctx mid activeKey pendingKey = .ok (accepted, final)) :
    accepted = newAddr ∧
      getActiveRole ctx final activeKey = .ok (some newAddr) ∧
      getPendingTransfer ctx final pendingKey = .ok none := by
  obtain ⟨_, _, hPendMid, _⟩ :=
    transferRole_sets_pending_and_preserves_active ctx state mid activeKey pendingKey
      newAddr liveUntilLedger hNonZero hInit
  unfold acceptTransfer at hAccept
  obtain ⟨opt, hGetOpt, hAccept⟩ := successfulBind hAccept
  rw [hPendMid, Except.ok.injEq] at hGetOpt
  subst hGetOpt
  dsimp only at hAccept
  by_cases hExp : liveUntilLedger < ctx.time.sequence
  · simp [hExp, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hAccept
  · simp only [hExp, ↓reduceIte] at hAccept
    obtain ⟨authed, _, hAccept⟩ := successfulBind hAccept
    obtain ⟨cleared, hRem, hAccept⟩ := successfulBind hAccept
    obtain ⟨updated, hSet, hPure⟩ := successfulBind hAccept
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    rcases hPure with ⟨rfl, rfl⟩
    have hActive := StorageCodecs.ledgerGet_after_ledgerSet_same ctx cleared updated .instance
      activeKey ValCodec.address () newAddr (mapError_eq_ok hSet)
    have hCleared := StorageCodecs.ledgerGet_after_ledgerRemove_same ctx authed cleared .temporary
      pendingKey pendingTransferCodec () (mapError_eq_ok hRem)
    have hKeepCleared := StorageCodecs.ledgerGet_after_ledgerSet_ne_slot ctx cleared updated
      .instance .temporary activeKey ValCodec.address () newAddr pendingKey pendingTransferCodec ()
      (fun hEq => by cases congrArg Host.Storage.Slot.durability hEq) (mapError_eq_ok hSet)
    exact ⟨rfl,
      by simp [getActiveRole, hActive, Except.mapError],
      by simp [getPendingTransfer, hKeepCleared, hCleared, Except.mapError]⟩

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.RoleTransfer
