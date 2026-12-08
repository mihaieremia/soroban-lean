import SorobanLean.Host.LedgerState
import SorobanLean.Host.StellarAsset
import SorobanLean.OpenZeppelin.RoleTransfer
import SorobanLean.ProofAudit
import SorobanLean.SDK.StorageCodecs

namespace SorobanLean.OpenZeppelin.Ownable

open SorobanLean.Host
open SorobanLean.SDK
open SorobanLean.SDK.StorageCodecs (KeyCodec ValCodec)

/-! ## Storage Keys (`OwnableStorageKey` in OpenZeppelin Stellar `0.8.0`) -/

/-- `OwnableStorageKey::Owner` stored in `.instance` storage. -/
def ownerKey : KeyCodec Unit := KeyCodec.unitTag "Owner"

/-- `OwnableStorageKey::PendingOwner` stored in `.temporary` storage. -/
def pendingOwnerKey : KeyCodec Unit := KeyCodec.unitTag "PendingOwner"

theorem ownerKey_ne_pendingOwnerKey : ownerKey.encode () ≠ pendingOwnerKey.encode () :=
  StorageCodecs.tagged_ne_of_tag_ne [] [] (by decide)

theorem ownerKey_ne_nonceKeyVal (nk : AuthNonce.Key) :
    ownerKey.encode () ≠ LedgerState.nonceKeyVal nk :=
  StorageCodecs.tagged_ne_nonceKeyVal "Owner" [] nk (by decide)

theorem pendingOwnerKey_ne_nonceKeyVal (nk : AuthNonce.Key) :
    pendingOwnerKey.encode () ≠ LedgerState.nonceKeyVal nk :=
  StorageCodecs.tagged_ne_nonceKeyVal "PendingOwner" [] nk (by decide)

/-! ## Error Model (`OwnableError` 2100..2102 + `RoleTransfer.Error` + `HostError`) -/

inductive Error where
  | ownerNotSet
  | transferInProgress
  | ownerAlreadySet
  | roleTransfer (err : RoleTransfer.Error)
  | host (err : HostError)
  deriving DecidableEq, Repr

def Error.ofRoleTransfer : RoleTransfer.Error → Error
  | .host err => .host err
  | err => .roleTransfer err

def Error.toHostError : Error → HostError
  | .ownerNotSet => .contractError 2100
  | .transferInProgress => .contractError 2101
  | .ownerAlreadySet => .contractError 2102
  | .roleTransfer err => err.toHostError
  | .host err => err

/-! ## Operations (`stellar_access::ownable` v0.8.0) -/

/-- Query current contract owner from `.instance` storage (`None` if unset or renounced). -/
def getOwner (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error (Option StellarAsset.Address) :=
  (StorageCodecs.ledgerGet ctx state .instance ownerKey ValCodec.address ()).mapError .host

/-- Query raw pending owner transfer entry from `.temporary` storage. -/
def getPendingOwner (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error (Option RoleTransfer.PendingTransfer) :=
  (RoleTransfer.getPendingTransfer ctx state pendingOwnerKey).mapError Error.ofRoleTransfer

/-- Constructor-time owner initialization (`set_owner`). Rejects `ownerAlreadySet` if `Owner` is
already present in `.instance` storage. -/
def setOwner (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner : StellarAsset.Address) : Except Error LedgerState.State := do
  let present ← (StorageCodecs.ledgerHas ctx state .instance ownerKey ValCodec.address ()).mapError .host
  if present then
    throw .ownerAlreadySet
  (StorageCodecs.ledgerSet ctx state .instance ownerKey ValCodec.address () owner).mapError .host

/-- `#[only_owner]` guard (`enforce_owner_auth`): reads `Owner` from `.instance` storage, fails
with `ownerNotSet` if absent, and authorizes `owner` via `LedgerState.authorizeAddress`. -/
def enforceOwnerAuth (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error (StellarAsset.Address × LedgerState.State) := do
  let some owner ← getOwner ctx state
    | throw .ownerNotSet
  let authed ← (LedgerState.authorizeAddress ctx state owner.toStrKey).mapError .host
  return (owner, authed)

/-- Combinator gating an arbitrary contract action behind `enforceOwnerAuth` (`#[only_owner]`). -/
def withOnlyOwner {α : Type} (ctx : LedgerState.Context) (state : LedgerState.State)
    (body : StellarAsset.Address → LedgerState.State → Except Error (α × LedgerState.State)) :
    Except Error (α × LedgerState.State) := do
  let (owner, authed) ← enforceOwnerAuth ctx state
  body owner authed

/-- Atomic `HostError`-lifted wrapper for `withOnlyOwner` compatible with `LedgerState.runAtomic`. -/
def withOnlyOwnerHost {α : Type} (ctx : LedgerState.Context)
    (body : StellarAsset.Address → LedgerState.State → Except Error (α × LedgerState.State))
    (state : LedgerState.State) (_req : Unit) :
    Except HostError (α × LedgerState.State) :=
  (withOnlyOwner ctx state body).mapError Error.toHostError

/-- Initiate or cancel (`liveUntilLedger = 0`) a 2-step ownership transfer (`transfer_ownership`).
Requires current owner authorization via `enforceOwnerAuth`. -/
def transferOwnership (ctx : LedgerState.Context) (state : LedgerState.State)
    (newOwner : StellarAsset.Address) (liveUntilLedger : UInt32) :
    Except Error LedgerState.State := do
  let (_, authed) ← enforceOwnerAuth ctx state
  (RoleTransfer.transferRole ctx authed pendingOwnerKey newOwner liveUntilLedger).mapError
    Error.ofRoleTransfer

/-- Complete a 2-step ownership transfer (`accept_ownership`), requiring pending owner authorization. -/
def acceptOwnership (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error (StellarAsset.Address × LedgerState.State) :=
  (RoleTransfer.acceptTransfer ctx state ownerKey pendingOwnerKey).mapError Error.ofRoleTransfer

/-- Permanently renounce ownership (`renounce_ownership`). Requires current owner authorization,
rejects `transferInProgress` if an active pending transfer exists (cleaning up expired entries),
and removes `Owner` from `.instance` storage. -/
def renounceOwnership (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error LedgerState.State := do
  let (_, authed) ← enforceOwnerAuth ctx state
  let (active, checked) ← (RoleTransfer.hasActivePendingTransfer ctx authed pendingOwnerKey).mapError
    Error.ofRoleTransfer
  if active then
    throw .transferInProgress
  (StorageCodecs.ledgerRemove ctx checked .instance ownerKey ValCodec.address ()).mapError .host

/-! ## Security and Frame Preservation Theorems -/

theorem setOwner_sets_owner (ctx : LedgerState.Context) (state next : LedgerState.State)
    (owner : StellarAsset.Address)
    (hSet : setOwner ctx state owner = .ok next) :
    getOwner ctx next = .ok (some owner) := by
  unfold setOwner at hSet
  obtain ⟨present, _, hRest⟩ := successfulBind hSet
  cases present with
  | true => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRest
    have hGet := StorageCodecs.ledgerGet_after_ledgerSet_same ctx state next .instance
      ownerKey ValCodec.address () owner (mapError_eq_ok hRest)
    simp [getOwner, hGet, Except.mapError]

theorem setOwner_already_present_rejected (ctx : LedgerState.Context) (state : LedgerState.State)
    (existing newOwner : StellarAsset.Address)
    (hExisting : getOwner ctx state = .ok (some existing)) :
    setOwner ctx state newOwner = .error .ownerAlreadySet := by
  have hHas := StorageCodecs.ledgerHas_true_of_ledgerGet_some ctx state .instance
    ownerKey ValCodec.address () existing (mapError_eq_ok hExisting)
  simp [setOwner, hHas, Bind.bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]

/-- Calling `setOwner` a second time after an initial `setOwner` is always rejected with
`.error .ownerAlreadySet`. -/
theorem setOwner_twice_rejected (ctx : LedgerState.Context) (state mid : LedgerState.State)
    (owner1 owner2 : StellarAsset.Address)
    (hFirst : setOwner ctx state owner1 = .ok mid) :
    getOwner ctx mid = .ok (some owner1) ∧
      setOwner ctx mid owner2 = .error .ownerAlreadySet := by
  have hOwner := setOwner_sets_owner ctx state mid owner1 hFirst
  exact ⟨hOwner, setOwner_already_present_rejected ctx mid owner1 owner2 hOwner⟩

/-- If `Owner` is unset (or renounced), `withOnlyOwner` rejects with `.ownerNotSet` without
invoking `body`, and rolls back atomically. -/
theorem withOnlyOwner_missing_owner_rollback {α : Type} (ctx : LedgerState.Context)
    (state : LedgerState.State)
    (body : StellarAsset.Address → LedgerState.State → Except Error (α × LedgerState.State))
    (hNone : getOwner ctx state = .ok none) :
    withOnlyOwner ctx state body = .error .ownerNotSet ∧
      LedgerState.runAtomic (withOnlyOwnerHost ctx body) state () =
        (.error (.contractError 2100), state) := by
  have hFail : withOnlyOwner ctx state body = .error .ownerNotSet := by
    simp [withOnlyOwner, enforceOwnerAuth, hNone, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  refine ⟨hFail, ?_⟩
  apply LedgerState.runAtomic_error
  simp [withOnlyOwnerHost, hFail, Except.mapError, Error.toHostError]

/-- If `LedgerState.authorizeAddress` fails for the stored owner, `withOnlyOwner` aborts before
running `body` and `LedgerState.runAtomic` rolls back all state atomically. -/
theorem withOnlyOwner_unauthorized_rollback {α : Type} (ctx : LedgerState.Context)
    (state : LedgerState.State)
    (body : StellarAsset.Address → LedgerState.State → Except Error (α × LedgerState.State))
    (owner : StellarAsset.Address) (err : HostError)
    (hOwner : getOwner ctx state = .ok (some owner))
    (hAuthFail : LedgerState.authorizeAddress ctx state owner.toStrKey = .error err) :
    withOnlyOwner ctx state body = .error (.host err) ∧
      LedgerState.runAtomic (withOnlyOwnerHost ctx body) state () = (.error err, state) := by
  have hFail : withOnlyOwner ctx state body = .error (.host err) := by
    simp [withOnlyOwner, enforceOwnerAuth, hOwner, hAuthFail,
      Bind.bind, Except.bind, Except.mapError]
  refine ⟨hFail, ?_⟩
  apply LedgerState.runAtomic_error
  simp [withOnlyOwnerHost, hFail, Except.mapError, Error.toHostError]

private theorem getPendingTransfer_after_enforceOwnerAuth (ctx : LedgerState.Context)
    (state authed : LedgerState.State) (owner : StellarAsset.Address)
    (hAuth : enforceOwnerAuth ctx state = .ok (owner, authed)) :
    RoleTransfer.getPendingTransfer ctx authed pendingOwnerKey =
      RoleTransfer.getPendingTransfer ctx state pendingOwnerKey := by
  unfold enforceOwnerAuth at hAuth
  obtain ⟨opt, _, hAuth⟩ := successfulBind hAuth
  cases opt with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at hAuth
  | some storedOwner =>
    dsimp only at hAuth
    obtain ⟨s', hAz, hPure⟩ := successfulBind hAuth
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    rcases hPure with ⟨_, rfl⟩
    have hEq := StorageCodecs.ledgerGet_after_authorizeAddress ctx state s' storedOwner.toStrKey
      .current .temporary pendingOwnerKey RoleTransfer.pendingTransferCodec ()
      pendingOwnerKey_ne_nonceKeyVal (mapError_eq_ok hAz)
    simp only [RoleTransfer.getPendingTransfer, hEq]

/-- `renounceOwnership` is blocked with `.transferInProgress` whenever an active pending transfer
(`ctx.time.sequence ≤ pending.liveUntilLedger`) exists, even when the current owner authorizes! -/
theorem renounceOwnership_blocked_when_pending (ctx : LedgerState.Context)
    (state authed : LedgerState.State) (owner : StellarAsset.Address)
    (pending : RoleTransfer.PendingTransfer)
    (hAuth : enforceOwnerAuth ctx state = .ok (owner, authed))
    (hPending : getPendingOwner ctx state = .ok (some pending))
    (hLive : ctx.time.sequence ≤ pending.liveUntilLedger) :
    renounceOwnership ctx state = .error .transferInProgress := by
  have hPendRaw : RoleTransfer.getPendingTransfer ctx state pendingOwnerKey = .ok (some pending) :=
    mapError_eq_ok hPending
  have hPendAuthed : RoleTransfer.getPendingTransfer ctx authed pendingOwnerKey = .ok (some pending) :=
    (getPendingTransfer_after_enforceOwnerAuth ctx state authed owner hAuth).trans hPendRaw
  have hActive := RoleTransfer.hasActivePendingTransfer_active ctx authed pendingOwnerKey
    pending hPendAuthed hLive
  simp [renounceOwnership, hAuth, hActive, Bind.bind, Except.bind, Except.mapError,
    throw, throwThe, MonadExceptOf.throw]

/-- A successful `renounceOwnership` clears `Owner` from `.instance` storage, ensures no active or
stale `PendingOwner` remains, and permanently disables `enforceOwnerAuth`. -/
theorem renounceOwnership_clears_owner (ctx : LedgerState.Context)
    (state next : LedgerState.State)
    (hRenounce : renounceOwnership ctx state = .ok next) :
    getOwner ctx next = .ok none ∧
      enforceOwnerAuth ctx next = .error .ownerNotSet := by
  unfold renounceOwnership at hRenounce
  obtain ⟨⟨_, authed⟩, _, hRest⟩ := successfulBind hRenounce
  obtain ⟨⟨active, checked⟩, _, hRest⟩ := successfulBind hRest
  cases active with
  | true => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRest
    have hCleared := StorageCodecs.ledgerGet_after_ledgerRemove_same ctx checked next .instance
      ownerKey ValCodec.address () (mapError_eq_ok hRest)
    have hOwnerNone : getOwner ctx next = .ok none := by
      simp [getOwner, hCleared, Except.mapError]
    refine ⟨hOwnerNone, ?_⟩
    simp [enforceOwnerAuth, hOwnerNone, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Complete 2-step ownership transfer specification:
1. `transferOwnership` (with `liveUntilLedger ≠ 0`) requires current owner auth, preserves the
   current owner in `.instance` storage, and stages `newOwner` in `.temporary` storage;
2. `acceptOwnership` transitions `Owner` to `newOwner` and clears `PendingOwner`. -/
theorem twoStep_ownership_transfer_spec (ctx : LedgerState.Context)
    (s1 s2 s3 : LedgerState.State)
    (owner1 owner2 accepted : StellarAsset.Address) (liveUntilLedger : UInt32)
    (hOwner1 : getOwner ctx s1 = .ok (some owner1))
    (hNonZero : liveUntilLedger ≠ 0)
    (hTransfer : transferOwnership ctx s1 owner2 liveUntilLedger = .ok s2)
    (hAccept : acceptOwnership ctx s2 = .ok (accepted, s3)) :
    getOwner ctx s2 = .ok (some owner1) ∧
      getPendingOwner ctx s2 = .ok (some ⟨owner2, liveUntilLedger⟩) ∧
      accepted = owner2 ∧
      getOwner ctx s3 = .ok (some owner2) ∧
      getPendingOwner ctx s3 = .ok none := by
  unfold transferOwnership at hTransfer
  obtain ⟨⟨authedOwner, authed⟩, hEnf, hTrErr⟩ := successfulBind hTransfer
  have hTr : RoleTransfer.transferRole ctx authed pendingOwnerKey owner2 liveUntilLedger = .ok s2 :=
    mapError_eq_ok hTrErr
  have hAcc : RoleTransfer.acceptTransfer ctx s2 ownerKey pendingOwnerKey = .ok (accepted, s3) :=
    mapError_eq_ok hAccept
  have hOwner1Raw :
      StorageCodecs.ledgerGet ctx s1 .instance ownerKey ValCodec.address () = .ok (some owner1) :=
    mapError_eq_ok hOwner1
  have hOwnerAuthedRaw :
      StorageCodecs.ledgerGet ctx authed .instance ownerKey ValCodec.address () = .ok (some owner1) := by
    unfold enforceOwnerAuth at hEnf
    rw [hOwner1] at hEnf
    simp only [Bind.bind, Except.bind] at hEnf
    obtain ⟨s', hAz, hPure⟩ := successfulBind hEnf
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    rcases hPure with ⟨_, rfl⟩
    exact (StorageCodecs.ledgerGet_after_authorizeAddress ctx s1 s' owner1.toStrKey
      .current .instance ownerKey ValCodec.address () ownerKey_ne_nonceKeyVal
      (mapError_eq_ok hAz)).trans hOwner1Raw
  obtain ⟨_, _, hPend2, hAct2⟩ := RoleTransfer.transferRole_sets_pending_and_preserves_active
    ctx authed s2 ownerKey pendingOwnerKey owner2 liveUntilLedger hNonZero hTr
  have hOwner2 : getOwner ctx s2 = .ok (some owner1) := by
    have hRoleAuthed : RoleTransfer.getActiveRole ctx authed ownerKey = .ok (some owner1) := by
      simp [RoleTransfer.getActiveRole, hOwnerAuthedRaw, Except.mapError]
    have hRole2Raw :
        StorageCodecs.ledgerGet ctx s2 .instance ownerKey ValCodec.address () = .ok (some owner1) :=
      mapError_eq_ok (hAct2.trans hRoleAuthed)
    simp [getOwner, hRole2Raw, Except.mapError]
  obtain ⟨hAccEq, hOwner3Role, hPend3Raw⟩ :=
    RoleTransfer.transferRole_acceptTransfer_updates_active_and_clears_pending
      ctx authed s2 s3 ownerKey pendingOwnerKey owner2 accepted liveUntilLedger hNonZero hTr hAcc
  have hOwner3Raw :
      StorageCodecs.ledgerGet ctx s3 .instance ownerKey ValCodec.address () = .ok (some owner2) :=
    mapError_eq_ok hOwner3Role
  refine ⟨hOwner2, ?_, hAccEq, ?_, ?_⟩
  · simp [getPendingOwner, hPend2, Except.mapError]
  · simp [getOwner, hOwner3Raw, Except.mapError]
  · simp [getPendingOwner, hPend3Raw, Except.mapError]

/-! ## Storage Frame Isolation -/

theorem setOwner_preserves_other_slot (ctx : LedgerState.Context)
    (state next : LedgerState.State) (owner : StellarAsset.Address)
    (hOk : setOwner ctx state owner = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ ctx.storage.slot .instance (ownerKey.encode ())) :
    next.store slot = state.store slot := by
  unfold setOwner at hOk
  obtain ⟨present, _, hRest⟩ := successfulBind hOk
  cases present with
  | true => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRest
    exact StorageCodecs.ledgerSet_preserves_other_slot ctx state next .instance
      ownerKey ValCodec.address () owner (mapError_eq_ok hRest) slot hNe

theorem transferOwnership_preserves_other_slot (ctx : LedgerState.Context)
    (state next : LedgerState.State) (newOwner : StellarAsset.Address)
    (liveUntilLedger : UInt32)
    (hOk : transferOwnership ctx state newOwner liveUntilLedger = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNotPending : slot ≠ ctx.storage.slot .temporary (pendingOwnerKey.encode ()))
    (hNonNonce : ∀ nk, slot ≠ LedgerState.nonceSlot nk) :
    next.store slot = state.store slot := by
  unfold transferOwnership at hOk
  obtain ⟨⟨_, authed⟩, hEnf, hTr⟩ := successfulBind hOk
  have h1 := RoleTransfer.transferRole_preserves_other_slot ctx authed next pendingOwnerKey
    newOwner liveUntilLedger (mapError_eq_ok hTr) slot hNotPending
  unfold enforceOwnerAuth at hEnf
  obtain ⟨opt, _, hEnf⟩ := successfulBind hEnf
  cases opt with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at hEnf
  | some owner =>
    dsimp only at hEnf
    obtain ⟨s', hAz, hPure⟩ := successfulBind hEnf
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    rcases hPure with ⟨_, rfl⟩
    exact h1.trans (LedgerState.authorizeAddress_preserves_non_nonce_slots
      (mapError_eq_ok hAz) slot hNonNonce)

/-! ## Constructive Progress Lemmas and Concrete Non-Vacuity Witness -/

theorem transferOwnership_sets_pending_preserves_owner (ctx : LedgerState.Context)
    (s1 s2 : LedgerState.State) (owner1 owner2 : StellarAsset.Address) (liveUntilLedger : UInt32)
    (hOwner1 : getOwner ctx s1 = .ok (some owner1))
    (hNonZero : liveUntilLedger ≠ 0)
    (hTransfer : transferOwnership ctx s1 owner2 liveUntilLedger = .ok s2) :
    getOwner ctx s2 = .ok (some owner1) ∧
      getPendingOwner ctx s2 = .ok (some ⟨owner2, liveUntilLedger⟩) := by
  unfold transferOwnership at hTransfer
  obtain ⟨⟨_, authed⟩, hEnf, hTrErr⟩ := successfulBind hTransfer
  have hTr : RoleTransfer.transferRole ctx authed pendingOwnerKey owner2 liveUntilLedger = .ok s2 :=
    mapError_eq_ok hTrErr
  have hOwner1Raw :
      StorageCodecs.ledgerGet ctx s1 .instance ownerKey ValCodec.address () = .ok (some owner1) :=
    mapError_eq_ok hOwner1
  have hOwnerAuthedRaw :
      StorageCodecs.ledgerGet ctx authed .instance ownerKey ValCodec.address () = .ok (some owner1) := by
    unfold enforceOwnerAuth at hEnf
    rw [hOwner1] at hEnf
    simp only [Bind.bind, Except.bind] at hEnf
    obtain ⟨s', hAz, hPure⟩ := successfulBind hEnf
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    rcases hPure with ⟨_, rfl⟩
    exact (StorageCodecs.ledgerGet_after_authorizeAddress ctx s1 s' owner1.toStrKey
      .current .instance ownerKey ValCodec.address () ownerKey_ne_nonceKeyVal
      (mapError_eq_ok hAz)).trans hOwner1Raw
  obtain ⟨_, _, hPend2, hAct2⟩ := RoleTransfer.transferRole_sets_pending_and_preserves_active
    ctx authed s2 ownerKey pendingOwnerKey owner2 liveUntilLedger hNonZero hTr
  have hRoleAuthed : RoleTransfer.getActiveRole ctx authed ownerKey = .ok (some owner1) := by
    simp [RoleTransfer.getActiveRole, hOwnerAuthedRaw, Except.mapError]
  have hRole2Raw :
      StorageCodecs.ledgerGet ctx s2 .instance ownerKey ValCodec.address () = .ok (some owner1) :=
    mapError_eq_ok (hAct2.trans hRoleAuthed)
  exact ⟨by simp [getOwner, hRole2Raw, Except.mapError],
    by simp [getPendingOwner, hPend2, Except.mapError]⟩

theorem acceptOwnership_updates_owner_and_clears_pending (ctx : LedgerState.Context)
    (state next : LedgerState.State) (accepted : StellarAsset.Address)
    (hAccept : acceptOwnership ctx state = .ok (accepted, next)) :
    getOwner ctx next = .ok (some accepted) ∧
      getPendingOwner ctx next = .ok none := by
  have hAcc : RoleTransfer.acceptTransfer ctx state ownerKey pendingOwnerKey = .ok (accepted, next) :=
    mapError_eq_ok hAccept
  unfold RoleTransfer.acceptTransfer at hAcc
  obtain ⟨opt, _, hAcc⟩ := successfulBind hAcc
  cases opt with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at hAcc
  | some pending =>
    dsimp only at hAcc
    by_cases hExp : pending.liveUntilLedger < ctx.time.sequence
    · simp [hExp, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hAcc
    · simp only [hExp, ↓reduceIte] at hAcc
      obtain ⟨authed, _, hAcc⟩ := successfulBind hAcc
      obtain ⟨cleared, hRem, hAcc⟩ := successfulBind hAcc
      obtain ⟨updated, hSet, hPure⟩ := successfulBind hAcc
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨rfl, rfl⟩
      have hOwn := StorageCodecs.ledgerGet_after_ledgerSet_same ctx cleared updated .instance
        ownerKey ValCodec.address () pending.address (mapError_eq_ok hSet)
      have hCleared := StorageCodecs.ledgerGet_after_ledgerRemove_same ctx authed cleared .temporary
        pendingOwnerKey RoleTransfer.pendingTransferCodec () (mapError_eq_ok hRem)
      have hKeep := StorageCodecs.ledgerGet_after_ledgerSet_ne_slot ctx cleared updated
        .instance .temporary ownerKey ValCodec.address () pending.address
        pendingOwnerKey RoleTransfer.pendingTransferCodec ()
        (fun hEq => by cases congrArg Host.Storage.Slot.durability hEq) (mapError_eq_ok hSet)
      exact ⟨by simp [getOwner, hOwn, Except.mapError],
        by simp [getPendingOwner, RoleTransfer.getPendingTransfer, hKeep, hCleared, Except.mapError]⟩

theorem setOwner_ok_of_none (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner : StellarAsset.Address) (hNone : getOwner ctx state = .ok none) :
    ∃ next, setOwner ctx state owner = .ok next ∧
      next.signedAuthorization = state.signedAuthorization := by
  have hHas := StorageCodecs.ledgerHas_false_of_ledgerGet_none ctx state .instance
    ownerKey ValCodec.address () (mapError_eq_ok hNone)
  have hEnf := Host.Storage.enforce_instance ctx.storage (ownerKey.encode ()) .readWrite
  obtain ⟨next, hSet, hSa⟩ := StorageCodecs.ledgerSet_ok_of_enforce ctx state .instance
    ownerKey ValCodec.address () owner hEnf
  exact ⟨next, by simp [setOwner, hHas, hSet, Bind.bind, Except.bind, Except.mapError], hSa⟩

theorem transferOwnership_ok (ctx : LedgerState.Context) (state authed : LedgerState.State)
    (owner newOwner : StellarAsset.Address) (liveUntilLedger : UInt32)
    (hEnf : enforceOwnerAuth ctx state = .ok (owner, authed))
    (hNonZero : liveUntilLedger ≠ 0)
    (hLow : ctx.time.sequence ≤ liveUntilLedger)
    (hHigh : liveUntilLedger ≤ ctx.time.maxLiveUntil)
    (hWrite : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .temporary (pendingOwnerKey.encode ())) .readWrite = .ok ()) :
    ∃ next, transferOwnership ctx state newOwner liveUntilLedger = .ok next ∧
      next.signedAuthorization = authed.signedAuthorization := by
  have hNoLt1 : ¬ liveUntilLedger < ctx.time.sequence := UInt32.not_lt.mpr hLow
  have hNoLt2 : ¬ ctx.time.maxLiveUntil < liveUntilLedger := UInt32.not_lt.mpr hHigh
  obtain ⟨next, hSet, hSa⟩ := StorageCodecs.ledgerSet_ok_of_enforce ctx authed .temporary
    pendingOwnerKey RoleTransfer.pendingTransferCodec () ⟨newOwner, liveUntilLedger⟩ hWrite
  exact ⟨next, by
    simp [transferOwnership, hEnf, RoleTransfer.transferRole, hNonZero, hNoLt1, hNoLt2, hSet,
      Bind.bind, Except.bind, Except.mapError],
    hSa⟩

theorem acceptOwnership_ok (ctx : LedgerState.Context) (state authed : LedgerState.State)
    (pending : RoleTransfer.PendingTransfer)
    (hPend : getPendingOwner ctx state = .ok (some pending))
    (hLive : ctx.time.sequence ≤ pending.liveUntilLedger)
    (hAuth : LedgerState.authorizeAddress ctx state pending.address.toStrKey = .ok authed)
    (hWrite : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .temporary (pendingOwnerKey.encode ())) .readWrite = .ok ()) :
    ∃ next, acceptOwnership ctx state = .ok (pending.address, next) ∧
      next.signedAuthorization = authed.signedAuthorization := by
  have hPendRaw : RoleTransfer.getPendingTransfer ctx state pendingOwnerKey = .ok (some pending) :=
    mapError_eq_ok hPend
  have hNoExp : ¬ pending.liveUntilLedger < ctx.time.sequence := UInt32.not_lt.mpr hLive
  obtain ⟨cleared, hRem, hSa1⟩ := StorageCodecs.ledgerRemove_ok_of_enforce ctx authed .temporary
    pendingOwnerKey RoleTransfer.pendingTransferCodec () hWrite
  have hEnfInst := Host.Storage.enforce_instance ctx.storage (ownerKey.encode ()) .readWrite
  obtain ⟨updated, hSet, hSa2⟩ := StorageCodecs.ledgerSet_ok_of_enforce ctx cleared .instance
    ownerKey ValCodec.address () pending.address hEnfInst
  refine ⟨updated, ?_, hSa2.trans hSa1⟩
  unfold acceptOwnership RoleTransfer.acceptTransfer
  rw [hPendRaw]
  simp [hNoExp, hAuth, hRem, hSet, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem renounceOwnership_ok_of_no_pending (ctx : LedgerState.Context)
    (state authed : LedgerState.State) (owner : StellarAsset.Address)
    (hEnf : enforceOwnerAuth ctx state = .ok (owner, authed))
    (hNoPend : getPendingOwner ctx state = .ok none) :
    ∃ next, renounceOwnership ctx state = .ok next := by
  have hPendAuthed : RoleTransfer.getPendingTransfer ctx authed pendingOwnerKey = .ok none :=
    (getPendingTransfer_after_enforceOwnerAuth ctx state authed owner hEnf).trans
      (mapError_eq_ok hNoPend)
  have hHasNone := RoleTransfer.hasActivePendingTransfer_none ctx authed pendingOwnerKey hPendAuthed
  have hEnfInst := Host.Storage.enforce_instance ctx.storage (ownerKey.encode ()) .readWrite
  let oSlot := ctx.storage.slot .instance (ownerKey.encode ())
  refine ⟨{ authed with store := Host.Storage.updateSlot authed.store oSlot none }, ?_⟩
  simp [renounceOwnership, hEnf, hHasNone, StorageCodecs.ledgerRemove, SDK.Storage.remove,
    Host.Storage.delContractData, StorageCodecs.toStorageCodec, hEnfInst, oSlot,
    Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

section Witness

private def witnessContract : Auth.ContractId := 10#256
private def aliceAcct : BitVec 256 := 1#256
private def bobAcct : BitVec 256 := 2#256
private def alice : StellarAsset.Address := .account aliceAcct
private def bob : StellarAsset.Address := .account bobAcct

private def witnessInv : Auth.Invocation RuntimeVal := ⟨witnessContract, "ownable", []⟩
private def witnessGrant : Auth.Tree RuntimeVal := .node witnessInv []

private def witnessCtx (source : BitVec 256) : LedgerState.Context :=
  { storage := ⟨witnessContract, fun _ => some .readWrite, 100, 100⟩
    time := { sequence := 100, maxLiveUntil := 10000 }
    source := source }

private def asCaller (source : BitVec 256) (s : LedgerState.State) : LedgerState.State :=
  { s with auth := SourceAccountAuth.State.start source witnessInv [witnessGrant] }

private def emptyState : LedgerState.State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start aliceAcct witnessInv [witnessGrant]
    contractTtl := fun _ => none
    events := #[] }

private def authedCaller (source : BitVec 256) (s : LedgerState.State) : LedgerState.State :=
  { s with auth := ⟨source, [witnessInv], [⟨witnessGrant, [[]], [⟨witnessInv, some []⟩]⟩], []⟩ }

private theorem authorizeAddress_asCaller (source : BitVec 256) (s : LedgerState.State)
    (hNoSigned : s.signedAuthorization = none) :
    LedgerState.authorizeAddress (witnessCtx source) (asCaller source s) (.account source) =
      .ok (authedCaller source s) := by
  simp [LedgerState.authorizeAddress, asCaller, authedCaller, hNoSigned,
    SourceAccountAuth.authorize_single_grant, Auth.Invocation.withArgs, Auth.Tree.invocation,
    witnessGrant, Except.map, Except.mapError]

private theorem enforceOwnerAuth_asCaller (source : BitVec 256) (s : LedgerState.State)
    (hOwner : getOwner (witnessCtx source) s = .ok (some (.account source)))
    (hNoSigned : s.signedAuthorization = none) :
    enforceOwnerAuth (witnessCtx source) (asCaller source s) =
      .ok (.account source, authedCaller source s) := by
  have hOwnerCall : getOwner (witnessCtx source) (asCaller source s) = .ok (some (.account source)) :=
    hOwner
  have hAz := authorizeAddress_asCaller source s hNoSigned
  simp [enforceOwnerAuth, hOwnerCall, StellarAsset.Address.toStrKey, hAz,
    Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

/-- Zero-hypothesis executable witness exercising initialization, duplicate-init rejection,
2-step ownership transfer, pending-transfer renounce block, acceptance, and renunciation. -/
theorem ownable_end_to_end_nonvacuity :
    ∃ s1 s2 s3 s4,
      setOwner (witnessCtx aliceAcct) emptyState alice = .ok s1 ∧
      setOwner (witnessCtx aliceAcct) s1 bob = .error .ownerAlreadySet ∧
      transferOwnership (witnessCtx aliceAcct) (asCaller aliceAcct s1) bob 500 = .ok s2 ∧
      getOwner (witnessCtx aliceAcct) s2 = .ok (some alice) ∧
      renounceOwnership (witnessCtx aliceAcct) (asCaller aliceAcct s2) = .error .transferInProgress ∧
      acceptOwnership (witnessCtx bobAcct) (asCaller bobAcct s2) = .ok (bob, s3) ∧
      getOwner (witnessCtx bobAcct) s3 = .ok (some bob) ∧
      getPendingOwner (witnessCtx bobAcct) s3 = .ok none ∧
      renounceOwnership (witnessCtx bobAcct) (asCaller bobAcct s3) = .ok s4 ∧
      getOwner (witnessCtx bobAcct) s4 = .ok none := by
  obtain ⟨s1, hs1, hNoSa1⟩ := setOwner_ok_of_none (witnessCtx aliceAcct) emptyState alice rfl
  obtain ⟨hOwn1, hDup⟩ := setOwner_twice_rejected (witnessCtx aliceAcct) emptyState s1 alice bob hs1
  have hEnf1 := enforceOwnerAuth_asCaller aliceAcct s1 hOwn1 hNoSa1
  obtain ⟨s2, hs2, hNoSa2⟩ := transferOwnership_ok (witnessCtx aliceAcct) (asCaller aliceAcct s1)
    (authedCaller aliceAcct s1) alice bob 500 hEnf1 (by decide) (by decide) (by decide) rfl
  have hNoSa2' : s2.signedAuthorization = none := hNoSa2.trans hNoSa1
  obtain ⟨hOwn2A, hPend2A⟩ := transferOwnership_sets_pending_preserves_owner
    (witnessCtx aliceAcct) (asCaller aliceAcct s1) s2 alice bob 500 hOwn1 (by decide) hs2
  have hBlock := renounceOwnership_blocked_when_pending (witnessCtx aliceAcct)
    (asCaller aliceAcct s2) (authedCaller aliceAcct s2) alice ⟨bob, 500⟩
    (enforceOwnerAuth_asCaller aliceAcct s2 hOwn2A hNoSa2') hPend2A (by decide)
  obtain ⟨s3, hs3, hNoSa3⟩ := acceptOwnership_ok (witnessCtx bobAcct) (asCaller bobAcct s2)
    (authedCaller bobAcct s2) ⟨bob, 500⟩ hPend2A (by decide)
    (authorizeAddress_asCaller bobAcct s2 hNoSa2') rfl
  have hNoSa3' : s3.signedAuthorization = none := hNoSa3.trans hNoSa2'
  obtain ⟨hOwn3B, hPend3B⟩ := acceptOwnership_updates_owner_and_clears_pending
    (witnessCtx bobAcct) (asCaller bobAcct s2) s3 bob hs3
  obtain ⟨s4, hs4⟩ := renounceOwnership_ok_of_no_pending (witnessCtx bobAcct)
    (asCaller bobAcct s3) (authedCaller bobAcct s3) bob
    (enforceOwnerAuth_asCaller bobAcct s3 hOwn3B hNoSa3') hPend3B
  have hOwn4 := (renounceOwnership_clears_owner (witnessCtx bobAcct) (asCaller bobAcct s3) s4 hs4).1
  exact ⟨s1, s2, s3, s4, hs1, hDup, hs2, hOwn2A, hBlock, hs3, hOwn3B, hPend3B, hs4, hOwn4⟩

end Witness

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.Ownable
