import SorobanLean.Host.LedgerState
import SorobanLean.Host.StellarAsset
import SorobanLean.OpenZeppelin.RoleTransfer
import SorobanLean.ProofAudit
import SorobanLean.SDK.StorageCodecs

namespace SorobanLean.OpenZeppelin.AccessControl

open SorobanLean.Host
open SorobanLean.SDK
open SorobanLean.SDK.StorageCodecs (KeyCodec ValCodec)

/-- Role identifier (`soroban_sdk::Symbol` UTF-8 bytes). -/
abbrev Role := ByteArray

/-! ## Storage Keys (`AccessControlStorageKey` in OpenZeppelin Stellar `0.8.0`) -/

/-- `AccessControlStorageKey::Admin` in `.instance` storage. -/
def adminKey : KeyCodec Unit := KeyCodec.unitTag "Admin"

/-- `AccessControlStorageKey::PendingAdmin` in `.temporary` storage. -/
def pendingAdminKey : KeyCodec Unit := KeyCodec.unitTag "PendingAdmin"

/-- `AccessControlStorageKey::HasRole(Address, Symbol)` in `.persistent` storage (`u32` member index). -/
def hasRoleKey : KeyCodec (StellarAsset.Address × Role) :=
  KeyCodec.tagged2 "HasRole" KeyCodec.address KeyCodec.symbol

/-- `AccessControlStorageKey::RoleAdmin(Symbol)` in `.persistent` storage (`Symbol` admin role). -/
def roleAdminKey : KeyCodec Role :=
  KeyCodec.tagged1 "RoleAdmin" KeyCodec.symbol

theorem hasRoleKey_ne_roleAdminKey (p : StellarAsset.Address × Role) (r : Role) :
    hasRoleKey.encode p ≠ roleAdminKey.encode r :=
  StorageCodecs.tagged_ne_of_tag_ne [KeyCodec.address.encode p.1, KeyCodec.symbol.encode p.2]
    [KeyCodec.symbol.encode r] (by decide)

theorem adminKey_ne_nonceKeyVal (nk : AuthNonce.Key) :
    adminKey.encode () ≠ LedgerState.nonceKeyVal nk :=
  StorageCodecs.tagged_ne_nonceKeyVal "Admin" [] nk (by decide)

theorem pendingAdminKey_ne_nonceKeyVal (nk : AuthNonce.Key) :
    pendingAdminKey.encode () ≠ LedgerState.nonceKeyVal nk :=
  StorageCodecs.tagged_ne_nonceKeyVal "PendingAdmin" [] nk (by decide)

theorem hasRoleKey_ne_nonceKeyVal (p : StellarAsset.Address × Role) (nk : AuthNonce.Key) :
    hasRoleKey.encode p ≠ LedgerState.nonceKeyVal nk :=
  StorageCodecs.tagged_ne_nonceKeyVal "HasRole"
    [KeyCodec.address.encode p.1, KeyCodec.symbol.encode p.2] nk (by decide)

theorem roleAdminKey_ne_nonceKeyVal (r : Role) (nk : AuthNonce.Key) :
    roleAdminKey.encode r ≠ LedgerState.nonceKeyVal nk :=
  StorageCodecs.tagged_ne_nonceKeyVal "RoleAdmin" [KeyCodec.symbol.encode r] nk (by decide)

/-! ## Error Model (`AccessControlError` 2000..2010 + `RoleTransfer.Error` + `HostError`) -/

inductive Error where
  | unauthorized
  | adminNotSet
  | adminRoleNotFound
  | adminAlreadySet
  | roleNotHeld
  | transferInProgress
  | roleTransfer (err : RoleTransfer.Error)
  | host (err : HostError)
  deriving DecidableEq, Repr

def Error.ofRoleTransfer : RoleTransfer.Error → Error
  | .host err => .host err
  | err => .roleTransfer err

def Error.toHostError : Error → HostError
  | .unauthorized => .contractError 2000
  | .adminNotSet => .contractError 2001
  | .adminRoleNotFound => .contractError 2003
  | .adminAlreadySet => .contractError 2006
  | .roleNotHeld => .contractError 2007
  | .transferInProgress => .contractError 2009
  | .roleTransfer err => err.toHostError
  | .host err => err

/-! ## Queries & Guards (`stellar_access::access_control` v0.8.0) -/

/-- Query overarching contract `Admin` from `.instance` storage. -/
def getAdmin (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error (Option StellarAsset.Address) :=
  (StorageCodecs.ledgerGet ctx state .instance adminKey ValCodec.address ()).mapError .host

/-- Query raw `PendingAdmin` transfer record from `.temporary` storage. -/
def getPendingAdmin (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error (Option RoleTransfer.PendingTransfer) :=
  (RoleTransfer.getPendingTransfer ctx state pendingAdminKey).mapError Error.ofRoleTransfer

/-- Constructor-time once-only admin initialization (`set_admin`). -/
def setAdmin (ctx : LedgerState.Context) (state : LedgerState.State)
    (admin : StellarAsset.Address) : Except Error LedgerState.State := do
  let present ← (StorageCodecs.ledgerHas ctx state .instance adminKey ValCodec.address ()).mapError .host
  if present then
    throw .adminAlreadySet
  (StorageCodecs.ledgerSet ctx state .instance adminKey ValCodec.address () admin).mapError .host

/-- `#[only_admin]` guard (`enforce_admin_auth`): requires `Admin` to be set and authorized. -/
def enforceAdminAuth (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error (StellarAsset.Address × LedgerState.State) := do
  let some admin ← getAdmin ctx state
    | throw .adminNotSet
  let authed ← (LedgerState.authorizeAddress ctx state admin.toStrKey).mapError .host
  return (admin, authed)

/-- Query the raw `Option UInt32` member index stored at `.persistent` `HasRole(account, role)`. -/
def getHasRoleIndex (ctx : LedgerState.Context) (state : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) : Except Error (Option UInt32) :=
  (StorageCodecs.ledgerGet ctx state .persistent hasRoleKey ValCodec.u32 (account, role)).mapError .host

/-- Membership query (`has_role(...).is_some()`): `true` iff `(account, role)` is present in
`.persistent` `HasRole` storage. -/
def hasRole (ctx : LedgerState.Context) (state : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) : Except Error Bool :=
  (getHasRoleIndex ctx state account role).map Option.isSome

/-- `#[has_role]` check (`ensure_role`): verifies `hasRole` without calling `require_auth`. -/
def ensureRole (ctx : LedgerState.Context) (state : LedgerState.State)
    (caller : StellarAsset.Address) (role : Role) : Except Error Unit := do
  if !(← hasRole ctx state caller role) then
    throw .unauthorized

/-- `#[only_role]` guard: runs `ensureRole` (`#[has_role]`) followed by
`LedgerState.authorizeAddress` (`caller.require_auth()`), matching `stellar-macros` `0.8.0`. -/
def onlyRole (ctx : LedgerState.Context) (state : LedgerState.State)
    (caller : StellarAsset.Address) (role : Role) : Except Error LedgerState.State := do
  ensureRole ctx state caller role
  (LedgerState.authorizeAddress ctx state caller.toStrKey).mapError .host

/-- Query the delegated admin role for `role` from `.persistent` `RoleAdmin(role)` storage. -/
def getRoleAdmin (ctx : LedgerState.Context) (state : LedgerState.State)
    (role : Role) : Except Error (Option Role) :=
  (StorageCodecs.ledgerGet ctx state .persistent roleAdminKey ValCodec.symbol role).mapError .host

/-- Set `adminRole` as the delegated admin role of `role` (`set_role_admin`).
Requires overarching contract `Admin` authorization (`enforceAdminAuth`). -/
def setRoleAdmin (ctx : LedgerState.Context) (state : LedgerState.State)
    (role adminRole : Role) : Except Error LedgerState.State := do
  let (_, authed) ← enforceAdminAuth ctx state
  (StorageCodecs.ledgerSet ctx authed .persistent roleAdminKey ValCodec.symbol role adminRole).mapError .host

/-- Verify that `caller` is either the overarching contract `Admin` or holds `role`'s delegated
`RoleAdmin` role, and require `caller` authorization via `LedgerState.authorizeAddress`
(`caller.require_auth()` + `ensure_if_admin_or_admin_role` in OpenZeppelin `0.8.0`). -/
def ensureAdminOrRoleAdmin (ctx : LedgerState.Context) (state : LedgerState.State)
    (role : Role) (caller : StellarAsset.Address) : Except Error LedgerState.State := do
  let adminOpt ← getAdmin ctx state
  let isAdmin := match adminOpt with
    | some admin => decide (caller = admin)
    | none => false
  let roleAdminOpt ← getRoleAdmin ctx state role
  let isRoleAdmin ← match roleAdminOpt with
    | some adminRole => hasRole ctx state caller adminRole
    | none => pure false
  if !isAdmin && !isRoleAdmin then
    throw .unauthorized
  (LedgerState.authorizeAddress ctx state caller.toStrKey).mapError .host

/-! ## Role Mutation and Two-Step Admin Transfer Operations -/

/-- Grant `role` to `account` (`grant_role`). Requires `caller` to pass `ensureAdminOrRoleAdmin`.
Idempotent when `account` already holds `role`. -/
def grantRole (ctx : LedgerState.Context) (state : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) (caller : StellarAsset.Address) :
    Except Error LedgerState.State := do
  let authed ← ensureAdminOrRoleAdmin ctx state role caller
  if ← hasRole ctx authed account role then
    return authed
  (StorageCodecs.ledgerSet ctx authed .persistent hasRoleKey ValCodec.u32 (account, role) 0).mapError .host

/-- Revoke `role` from `account` (`revoke_role`). Requires `caller` to pass `ensureAdminOrRoleAdmin`
and `account` to currently hold `role` (`roleNotHeld` otherwise). -/
def revokeRole (ctx : LedgerState.Context) (state : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) (caller : StellarAsset.Address) :
    Except Error LedgerState.State := do
  let authed ← ensureAdminOrRoleAdmin ctx state role caller
  if !(← hasRole ctx authed account role) then
    throw .roleNotHeld
  (StorageCodecs.ledgerRemove ctx authed .persistent hasRoleKey ValCodec.u32 (account, role)).mapError .host

/-- Self-renounce `role` (`renounce_role`). `caller` authorizes self and removes own `(caller, role)`. -/
def renounceRole (ctx : LedgerState.Context) (state : LedgerState.State)
    (role : Role) (caller : StellarAsset.Address) : Except Error LedgerState.State := do
  let authed ← (LedgerState.authorizeAddress ctx state caller.toStrKey).mapError .host
  if !(← hasRole ctx authed caller role) then
    throw .roleNotHeld
  (StorageCodecs.ledgerRemove ctx authed .persistent hasRoleKey ValCodec.u32 (caller, role)).mapError .host

/-- Initiate or cancel (`liveUntilLedger = 0`) a 2-step overarching `Admin` transfer
(`transfer_admin_role`). -/
def transferAdminRole (ctx : LedgerState.Context) (state : LedgerState.State)
    (newAdmin : StellarAsset.Address) (liveUntilLedger : UInt32) :
    Except Error LedgerState.State := do
  let (_, authed) ← enforceAdminAuth ctx state
  (RoleTransfer.transferRole ctx authed pendingAdminKey newAdmin liveUntilLedger).mapError
    Error.ofRoleTransfer

/-- Complete a 2-step overarching `Admin` transfer (`accept_admin_transfer`).
Matches OpenZeppelin `0.8.0` by checking that `Admin` is currently set before calling
`RoleTransfer.acceptTransfer`. -/
def acceptAdminTransfer (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error (StellarAsset.Address × LedgerState.State) := do
  let some _ ← getAdmin ctx state
    | throw .adminNotSet
  (RoleTransfer.acceptTransfer ctx state adminKey pendingAdminKey).mapError Error.ofRoleTransfer

/-- Permanently renounce the overarching `Admin` role (`renounce_admin`). -/
def renounceAdmin (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error LedgerState.State := do
  let (_, authed) ← enforceAdminAuth ctx state
  let (active, checked) ← (RoleTransfer.hasActivePendingTransfer ctx authed pendingAdminKey).mapError
    Error.ofRoleTransfer
  if active then
    throw .transferInProgress
  (StorageCodecs.ledgerRemove ctx checked .instance adminKey ValCodec.address ()).mapError .host

/-! ## Security Theorems -/

theorem setAdmin_sets_admin (ctx : LedgerState.Context) (state next : LedgerState.State)
    (admin : StellarAsset.Address)
    (hSet : setAdmin ctx state admin = .ok next) :
    getAdmin ctx next = .ok (some admin) := by
  unfold setAdmin at hSet
  obtain ⟨present, _, hRest⟩ := successfulBind hSet
  cases present with
  | true => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRest
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRest
    have hGet := StorageCodecs.ledgerGet_after_ledgerSet_same ctx state next .instance
      adminKey ValCodec.address () admin (mapError_eq_ok hRest)
    simp [getAdmin, hGet, Except.mapError]

theorem setAdmin_twice_rejected (ctx : LedgerState.Context) (state mid : LedgerState.State)
    (admin1 admin2 : StellarAsset.Address)
    (hFirst : setAdmin ctx state admin1 = .ok mid) :
    getAdmin ctx mid = .ok (some admin1) ∧
      setAdmin ctx mid admin2 = .error .adminAlreadySet := by
  have hAdm := setAdmin_sets_admin ctx state mid admin1 hFirst
  have hHas := StorageCodecs.ledgerHas_true_of_ledgerGet_some ctx mid .instance
    adminKey ValCodec.address () admin1 (mapError_eq_ok hAdm)
  exact ⟨hAdm,
    by simp [setAdmin, hHas, Bind.bind, Except.bind, Except.mapError, throw, throwThe, MonadExceptOf.throw]⟩

/-- `onlyRole` rejects callers who do not hold `role` with `.error .unauthorized`. -/
theorem onlyRole_missing_role_rejected (ctx : LedgerState.Context) (state : LedgerState.State)
    (caller : StellarAsset.Address) (role : Role)
    (hMissing : hasRole ctx state caller role = .ok false) :
    onlyRole ctx state caller role = .error .unauthorized := by
  simp [onlyRole, ensureRole, hMissing, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- Atomic `HostError`-lifted wrapper for `onlyRole`. -/
def onlyRoleHost (ctx : LedgerState.Context) (caller : StellarAsset.Address) (role : Role)
    (state : LedgerState.State) (_req : Unit) : Except HostError (Unit × LedgerState.State) :=
  ((onlyRole ctx state caller role).mapError Error.toHostError).map ((), ·)

/-- `onlyRole` rejects callers who hold `role` in storage but fail `LedgerState.authorizeAddress`,
and rolls back atomically via `LedgerState.runAtomic`. -/
theorem onlyRole_unauthorized_rejected (ctx : LedgerState.Context) (state : LedgerState.State)
    (caller : StellarAsset.Address) (role : Role) (err : HostError)
    (hHas : hasRole ctx state caller role = .ok true)
    (hAuthFail : LedgerState.authorizeAddress ctx state caller.toStrKey = .error err) :
    onlyRole ctx state caller role = .error (.host err) ∧
      LedgerState.runAtomic (onlyRoleHost ctx caller role) state () = (.error err, state) := by
  have hFail : onlyRole ctx state caller role = .error (.host err) := by
    simp [onlyRole, ensureRole, hHas, hAuthFail, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Except.mapError]
  refine ⟨hFail, ?_⟩
  apply LedgerState.runAtomic_error
  simp [onlyRoleHost, hFail, Except.mapError, Except.map, Error.toHostError]

/-- `grantRole` rejects with `.error .unauthorized` whenever `caller` is neither the overarching
`Admin` nor holds `role`'s delegated `RoleAdmin`. -/
theorem grantRole_unauthorized_rejected (ctx : LedgerState.Context) (state : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) (caller : StellarAsset.Address)
    (adminOpt : Option StellarAsset.Address) (roleAdminOpt : Option Role)
    (hAdmin : getAdmin ctx state = .ok adminOpt)
    (hNotAdmin : ∀ a, adminOpt = some a → caller ≠ a)
    (hRoleAdmin : getRoleAdmin ctx state role = .ok roleAdminOpt)
    (hNotRoleAdmin : ∀ ar, roleAdminOpt = some ar → hasRole ctx state caller ar = .ok false) :
    grantRole ctx state account role caller = .error .unauthorized := by
  have hEns : ensureAdminOrRoleAdmin ctx state role caller = .error .unauthorized := by
    cases adminOpt with
    | none =>
      cases roleAdminOpt with
      | none =>
        simp [ensureAdminOrRoleAdmin, hAdmin, hRoleAdmin,
          Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      | some ar =>
        have hFalse := hNotRoleAdmin ar rfl
        simp [ensureAdminOrRoleAdmin, hAdmin, hRoleAdmin, hFalse,
          Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | some a =>
      have hNe := hNotAdmin a rfl
      cases roleAdminOpt with
      | none =>
        simp [ensureAdminOrRoleAdmin, hAdmin, hRoleAdmin, hNe,
          Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      | some ar =>
        have hFalse := hNotRoleAdmin ar rfl
        simp [ensureAdminOrRoleAdmin, hAdmin, hRoleAdmin, hNe, hFalse,
          Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  simp [grantRole, hEns, Bind.bind, Except.bind]

/-- `grantRole` also rejects with `.error (.host err)` whenever `LedgerState.authorizeAddress`
fails for `caller`. -/
theorem grantRole_auth_failure_rejected (ctx : LedgerState.Context) (state : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) (caller : StellarAsset.Address)
    (err : HostError)
    (hAdmin : getAdmin ctx state = .ok (some caller))
    (hRoleAdmin : getRoleAdmin ctx state role = .ok none)
    (hAuthFail : LedgerState.authorizeAddress ctx state caller.toStrKey = .error err) :
    grantRole ctx state account role caller = .error (.host err) := by
  simp [grantRole, ensureAdminOrRoleAdmin, hAdmin, hRoleAdmin, hAuthFail,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]

/-- After any successful `grantRole`, `hasRole ctx next account role = .ok true`. -/
theorem grantRole_then_hasRole (ctx : LedgerState.Context) (state next : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) (caller : StellarAsset.Address)
    (hGrant : grantRole ctx state account role caller = .ok next) :
    hasRole ctx next account role = .ok true := by
  unfold grantRole at hGrant
  obtain ⟨authed, _, hRest⟩ := successfulBind hGrant
  obtain ⟨already, hHas, hRest⟩ := successfulBind hRest
  cases already with
  | true =>
    simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hRest
    subst hRest
    exact hHas
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRest
    have hGet := StorageCodecs.ledgerGet_after_ledgerSet_same ctx authed next .persistent
      hasRoleKey ValCodec.u32 (account, role) 0 (mapError_eq_ok hRest)
    simp [hasRole, getHasRoleIndex, hGet, Except.mapError, Except.map]

/-- After any successful `revokeRole`, `hasRole ctx next account role = .ok false`. -/
theorem revokeRole_clears_hasRole (ctx : LedgerState.Context) (state next : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) (caller : StellarAsset.Address)
    (hRevoke : revokeRole ctx state account role caller = .ok next) :
    hasRole ctx next account role = .ok false := by
  unfold revokeRole at hRevoke
  obtain ⟨authed, _, hRest⟩ := successfulBind hRevoke
  obtain ⟨held, _, hRest⟩ := successfulBind hRest
  cases held with
  | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRest
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRest
    have hCleared := StorageCodecs.ledgerGet_after_ledgerRemove_same ctx authed next .persistent
      hasRoleKey ValCodec.u32 (account, role) (mapError_eq_ok hRest)
    simp [hasRole, getHasRoleIndex, hCleared, Except.mapError, Except.map]

/-- After any successful `renounceRole`, `caller` no longer holds `role`, while all other
`(other, otherRole) ≠ (caller, role)` memberships are preserved! -/
theorem renounceRole_clears_own_and_preserves_others (ctx : LedgerState.Context)
    (state next : LedgerState.State) (role : Role) (caller : StellarAsset.Address)
    (hRenounce : renounceRole ctx state role caller = .ok next) :
    hasRole ctx next caller role = .ok false ∧
      ∀ other otherRole, (other, otherRole) ≠ (caller, role) →
        hasRole ctx next other otherRole = hasRole ctx state other otherRole := by
  unfold renounceRole at hRenounce
  obtain ⟨authed, hAz, hRest⟩ := successfulBind hRenounce
  obtain ⟨held, _, hRest⟩ := successfulBind hRest
  cases held with
  | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRest
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRest
    have hCleared := StorageCodecs.ledgerGet_after_ledgerRemove_same ctx authed next .persistent
      hasRoleKey ValCodec.u32 (caller, role) (mapError_eq_ok hRest)
    refine ⟨by simp [hasRole, getHasRoleIndex, hCleared, Except.mapError, Except.map], ?_⟩
    intro other otherRole hNe
    have h1 := StorageCodecs.ledgerGet_after_ledgerRemove_other ctx authed next .persistent
      hasRoleKey ValCodec.u32 ValCodec.u32 (caller, role) (other, otherRole) hNe
      (mapError_eq_ok hRest)
    have h2 := StorageCodecs.ledgerGet_after_authorizeAddress ctx state authed caller.toStrKey
      .current .persistent hasRoleKey ValCodec.u32 (other, otherRole)
      (hasRoleKey_ne_nonceKeyVal (other, otherRole)) (mapError_eq_ok hAz)
    simp [hasRole, getHasRoleIndex, h1.trans h2]

/-! ## Hierarchical Role-Admin Delegation Theorem -/

/-- `setRoleAdmin` records `adminRole` in `.persistent` `RoleAdmin(role)` storage while preserving
all `HasRole` entries and `Admin`. -/
theorem setRoleAdmin_sets_roleAdmin_and_preserves_hasRole (ctx : LedgerState.Context)
    (state next : LedgerState.State) (role adminRole : Role)
    (hSet : setRoleAdmin ctx state role adminRole = .ok next) :
    getRoleAdmin ctx next role = .ok (some adminRole) ∧
      getAdmin ctx next = getAdmin ctx state ∧
      ∀ acct r, hasRole ctx next acct r = hasRole ctx state acct r := by
  unfold setRoleAdmin at hSet
  obtain ⟨⟨_, authed⟩, hEnf, hPut⟩ := successfulBind hSet
  unfold enforceAdminAuth at hEnf
  obtain ⟨opt, _, hEnf⟩ := successfulBind hEnf
  cases opt with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at hEnf
  | some admin =>
    dsimp only at hEnf
    obtain ⟨s', hAz, hPure⟩ := successfulBind hEnf
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    rcases hPure with ⟨_, rfl⟩
    have hRoleAdm := StorageCodecs.ledgerGet_after_ledgerSet_same ctx s' next .persistent
      roleAdminKey ValCodec.symbol role adminRole (mapError_eq_ok hPut)
    have hAdm1 := StorageCodecs.ledgerGet_after_ledgerSet_ne_slot ctx s' next
      .persistent .instance roleAdminKey ValCodec.symbol role adminRole
      adminKey ValCodec.address ()
      (fun hEq => by cases congrArg Host.Storage.Slot.durability hEq) (mapError_eq_ok hPut)
    have hAdm2 := StorageCodecs.ledgerGet_after_authorizeAddress ctx state s' admin.toStrKey
      .current .instance adminKey ValCodec.address () adminKey_ne_nonceKeyVal (mapError_eq_ok hAz)
    refine ⟨by simp [getRoleAdmin, hRoleAdm, Except.mapError],
      by simp [getAdmin, hAdm1.trans hAdm2], ?_⟩
    intro acct r
    have hHr1 := StorageCodecs.ledgerGet_after_ledgerSet_ne_slot ctx s' next
      .persistent .persistent roleAdminKey ValCodec.symbol role adminRole
      hasRoleKey ValCodec.u32 (acct, r)
      (fun hEq => hasRoleKey_ne_roleAdminKey (acct, r) role (congrArg Host.Storage.Slot.key hEq))
      (mapError_eq_ok hPut)
    have hHr2 := StorageCodecs.ledgerGet_after_authorizeAddress ctx state s' admin.toStrKey
      .current .persistent hasRoleKey ValCodec.u32 (acct, r)
      (hasRoleKey_ne_nonceKeyVal (acct, r)) (mapError_eq_ok hAz)
    simp [hasRole, getHasRoleIndex, hHr1.trans hHr2]

/-- Any `delegate` holding `adminRole` (where `getRoleAdmin ctx state targetRole = .ok (some adminRole)`)
who passes `LedgerState.authorizeAddress` can grant `targetRole` to `recipient`. -/
theorem grantRole_by_roleAdmin_ok (ctx : LedgerState.Context)
    (state authed : LedgerState.State)
    (targetRole adminRole : Role)
    (delegate recipient : StellarAsset.Address)
    (adminOpt : Option StellarAsset.Address) (alreadyHeld : Bool)
    (hAdminRead : getAdmin ctx state = .ok adminOpt)
    (hRoleAdmin : getRoleAdmin ctx state targetRole = .ok (some adminRole))
    (hDelegateHasAdminRole : hasRole ctx state delegate adminRole = .ok true)
    (hDelegateAuth : LedgerState.authorizeAddress ctx state delegate.toStrKey = .ok authed)
    (hRecipientRead : hasRole ctx state recipient targetRole = .ok alreadyHeld)
    (hWriteSlot : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .persistent (hasRoleKey.encode (recipient, targetRole))) .readWrite = .ok ()) :
    ∃ s2,
      grantRole ctx state recipient targetRole delegate = .ok s2 ∧
      hasRole ctx s2 recipient targetRole = .ok true ∧
      s2.signedAuthorization = authed.signedAuthorization := by
  have hEns : ensureAdminOrRoleAdmin ctx state targetRole delegate = .ok authed := by
    simp [ensureAdminOrRoleAdmin, hAdminRead, hRoleAdmin, hDelegateHasAdminRole,
      hDelegateAuth, Bind.bind, Except.bind, Except.mapError]
  have hRecipientAuthed : hasRole ctx authed recipient targetRole = .ok alreadyHeld := by
    have hEq := StorageCodecs.ledgerGet_after_authorizeAddress ctx state authed delegate.toStrKey
      .current .persistent hasRoleKey ValCodec.u32 (recipient, targetRole)
      (hasRoleKey_ne_nonceKeyVal (recipient, targetRole)) hDelegateAuth
    have hEqHas : hasRole ctx authed recipient targetRole = hasRole ctx state recipient targetRole := by
      simp [hasRole, getHasRoleIndex, hEq]
    exact hEqHas.trans hRecipientRead
  cases alreadyHeld with
  | true =>
    have hGrant : grantRole ctx state recipient targetRole delegate = .ok authed := by
      simp [grantRole, hEns, hRecipientAuthed, Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact ⟨authed, hGrant, grantRole_then_hasRole ctx state authed recipient targetRole delegate hGrant, rfl⟩
  | false =>
    obtain ⟨s2, hSet, hSa⟩ := StorageCodecs.ledgerSet_ok_of_enforce ctx authed .persistent
      hasRoleKey ValCodec.u32 (recipient, targetRole) 0 hWriteSlot
    have hGrant : grantRole ctx state recipient targetRole delegate = .ok s2 := by
      simp [grantRole, hEns, hRecipientAuthed, hSet, Bind.bind, Except.bind, Except.mapError]
    exact ⟨s2, hGrant, grantRole_then_hasRole ctx state s2 recipient targetRole delegate hGrant, hSa⟩

/-- Any `delegate` holding `adminRole` (where `getRoleAdmin ctx state targetRole = .ok (some adminRole)`)
who passes `LedgerState.authorizeAddress` can revoke `targetRole` from `account`. -/
theorem revokeRole_by_roleAdmin_ok (ctx : LedgerState.Context)
    (state authed : LedgerState.State)
    (targetRole adminRole : Role)
    (delegate account : StellarAsset.Address)
    (adminOpt : Option StellarAsset.Address)
    (hAdminRead : getAdmin ctx state = .ok adminOpt)
    (hRoleAdmin : getRoleAdmin ctx state targetRole = .ok (some adminRole))
    (hDelegateHasAdminRole : hasRole ctx state delegate adminRole = .ok true)
    (hDelegateAuth : LedgerState.authorizeAddress ctx state delegate.toStrKey = .ok authed)
    (hAccountHas : hasRole ctx state account targetRole = .ok true)
    (hWriteSlot : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .persistent (hasRoleKey.encode (account, targetRole))) .readWrite = .ok ()) :
    ∃ s2,
      revokeRole ctx state account targetRole delegate = .ok s2 ∧
      hasRole ctx s2 account targetRole = .ok false := by
  have hEns : ensureAdminOrRoleAdmin ctx state targetRole delegate = .ok authed := by
    simp [ensureAdminOrRoleAdmin, hAdminRead, hRoleAdmin, hDelegateHasAdminRole,
      hDelegateAuth, Bind.bind, Except.bind, Except.mapError]
  have hAcctAuthed : hasRole ctx authed account targetRole = .ok true := by
    have hEq := StorageCodecs.ledgerGet_after_authorizeAddress ctx state authed delegate.toStrKey
      .current .persistent hasRoleKey ValCodec.u32 (account, targetRole)
      (hasRoleKey_ne_nonceKeyVal (account, targetRole)) hDelegateAuth
    have hEqHas : hasRole ctx authed account targetRole = hasRole ctx state account targetRole := by
      simp [hasRole, getHasRoleIndex, hEq]
    exact hEqHas.trans hAccountHas
  obtain ⟨s2, hRem, _⟩ := StorageCodecs.ledgerRemove_ok_of_enforce ctx authed .persistent
    hasRoleKey ValCodec.u32 (account, targetRole) hWriteSlot
  have hRev : revokeRole ctx state account targetRole delegate = .ok s2 := by
    simp [revokeRole, hEns, hAcctAuthed, hRem, Bind.bind, Except.bind, Except.mapError]
  exact ⟨s2, hRev, revokeRole_clears_hasRole ctx state s2 account targetRole delegate hRev⟩

/-- Flagship RBAC delegation theorem (`setRoleAdmin_delegates_grantRole`):
Once `setRoleAdmin ctx s0 targetRole adminRole = .ok s1` succeeds, ANY `delegate` holding
`adminRole` (even when `delegate` is NOT the overarching contract `Admin`!) who authorizes the
invocation can grant `targetRole` to `recipient`, establishing
`hasRole ctx s2 recipient targetRole = .ok true`. -/
theorem setRoleAdmin_delegates_grantRole (ctx : LedgerState.Context)
    (s0 s1 authed : LedgerState.State)
    (targetRole adminRole : Role)
    (delegate recipient : StellarAsset.Address)
    (adminOpt : Option StellarAsset.Address) (alreadyHeld : Bool)
    (hSetRoleAdmin : setRoleAdmin ctx s0 targetRole adminRole = .ok s1)
    (hAdminRead : getAdmin ctx s0 = .ok adminOpt)
    (hDelegateHasAdminRole : hasRole ctx s0 delegate adminRole = .ok true)
    (hDelegateAuth : LedgerState.authorizeAddress ctx s1 delegate.toStrKey = .ok authed)
    (hRecipientRead : hasRole ctx s1 recipient targetRole = .ok alreadyHeld)
    (hWriteSlot : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .persistent (hasRoleKey.encode (recipient, targetRole))) .readWrite = .ok ()) :
    ∃ s2,
      grantRole ctx s1 recipient targetRole delegate = .ok s2 ∧
      hasRole ctx s2 recipient targetRole = .ok true ∧
      s2.signedAuthorization = authed.signedAuthorization := by
  obtain ⟨hRoleAdm1, hAdmEq, hHrEq⟩ :=
    setRoleAdmin_sets_roleAdmin_and_preserves_hasRole ctx s0 s1 targetRole adminRole hSetRoleAdmin
  exact grantRole_by_roleAdmin_ok ctx s1 authed targetRole adminRole delegate recipient
    adminOpt alreadyHeld (hAdmEq.trans hAdminRead) hRoleAdm1
    ((hHrEq delegate adminRole).trans hDelegateHasAdminRole)
    hDelegateAuth hRecipientRead hWriteSlot

/-! ## Storage Frame Isolation -/

private theorem ensureAdminOrRoleAdmin_preserves_non_nonce (ctx : LedgerState.Context)
    (state authed : LedgerState.State) (role : Role) (caller : StellarAsset.Address)
    (hOk : ensureAdminOrRoleAdmin ctx state role caller = .ok authed)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNonNonce : ∀ nk, slot ≠ LedgerState.nonceSlot nk) :
    authed.store slot = state.store slot := by
  have hAz : LedgerState.authorizeAddress ctx state caller.toStrKey = .ok authed := by
    unfold ensureAdminOrRoleAdmin at hOk
    obtain ⟨adminOpt, _, hOk⟩ := successfulBind hOk
    obtain ⟨roleAdminOpt, _, hOk⟩ := successfulBind hOk
    cases roleAdminOpt with
    | none =>
      dsimp only [Pure.pure, Except.pure, Bind.bind, Except.bind] at hOk
      cases adminOpt with
      | none => simp [throw, throwThe, MonadExceptOf.throw] at hOk
      | some admin =>
        by_cases hEq : caller = admin
        · subst hEq; simp at hOk; exact mapError_eq_ok hOk
        · simp [hEq, throw, throwThe, MonadExceptOf.throw] at hOk
    | some adminRole =>
      obtain ⟨isRoleAdmin, _, hOk⟩ := successfulBind hOk
      cases isRoleAdmin with
      | true =>
        simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hOk
        exact mapError_eq_ok hOk
      | false =>
        cases adminOpt with
        | none => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
        | some admin =>
          by_cases hEq : caller = admin
          · subst hEq; simp at hOk; exact mapError_eq_ok hOk
          · simp [hEq, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
  exact LedgerState.authorizeAddress_preserves_non_nonce_slots hAz slot hNonNonce

/-- `grantRole` modifies at most `.persistent` `HasRole(account, role)` (plus any signed-auth nonce
consumed during `authorizeAddress`), leaving all other slots unchanged. -/
theorem grantRole_preserves_other_slot (ctx : LedgerState.Context)
    (state next : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) (caller : StellarAsset.Address)
    (hOk : grantRole ctx state account role caller = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNotTarget : slot ≠ ctx.storage.slot .persistent (hasRoleKey.encode (account, role)))
    (hNonNonce : ∀ nk, slot ≠ LedgerState.nonceSlot nk) :
    next.store slot = state.store slot := by
  unfold grantRole at hOk
  obtain ⟨authed, hEns, hRest⟩ := successfulBind hOk
  have hAuthed := ensureAdminOrRoleAdmin_preserves_non_nonce ctx state authed role caller
    hEns slot hNonNonce
  obtain ⟨already, _, hRest⟩ := successfulBind hRest
  cases already with
  | true =>
    simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hRest
    subst hRest
    exact hAuthed
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRest
    exact (StorageCodecs.ledgerSet_preserves_other_slot ctx authed next .persistent
      hasRoleKey ValCodec.u32 (account, role) 0 (mapError_eq_ok hRest) slot hNotTarget).trans hAuthed

/-- `grantRole` preserves `hasRole` for all `(other, otherRole) ≠ (account, role)`, as well as
`getAdmin` and `getRoleAdmin` for every role. -/
theorem grantRole_frame_isolation (ctx : LedgerState.Context)
    (state next : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) (caller : StellarAsset.Address)
    (hOk : grantRole ctx state account role caller = .ok next) :
    getAdmin ctx next = getAdmin ctx state ∧
      (∀ r, getRoleAdmin ctx next r = getRoleAdmin ctx state r) ∧
      (∀ other otherRole, (other, otherRole) ≠ (account, role) →
        hasRole ctx next other otherRole = hasRole ctx state other otherRole) := by
  refine ⟨?_, ?_, ?_⟩
  · have hSlot := grantRole_preserves_other_slot ctx state next account role caller hOk
      (ctx.storage.slot .instance (adminKey.encode ()))
      (fun hEq => by cases congrArg Host.Storage.Slot.durability hEq)
      (fun nk hEq => adminKey_ne_nonceKeyVal nk (congrArg Host.Storage.Slot.key hEq))
    simp only [getAdmin, StorageCodecs.ledgerGet_congr_slot ctx next state .instance
      adminKey ValCodec.address () hSlot]
  · intro r
    have hSlot := grantRole_preserves_other_slot ctx state next account role caller hOk
      (ctx.storage.slot .persistent (roleAdminKey.encode r))
      (fun hEq => (hasRoleKey_ne_roleAdminKey (account, role) r).symm
        (congrArg Host.Storage.Slot.key hEq))
      (fun nk hEq => roleAdminKey_ne_nonceKeyVal r nk (congrArg Host.Storage.Slot.key hEq))
    simp only [getRoleAdmin, StorageCodecs.ledgerGet_congr_slot ctx next state .persistent
      roleAdminKey ValCodec.symbol r hSlot]
  · intro other otherRole hNe
    have hSlot := grantRole_preserves_other_slot ctx state next account role caller hOk
      (ctx.storage.slot .persistent (hasRoleKey.encode (other, otherRole)))
      (fun hEq => hNe (hasRoleKey.injective (congrArg Host.Storage.Slot.key hEq)))
      (fun nk hEq => hasRoleKey_ne_nonceKeyVal (other, otherRole) nk
        (congrArg Host.Storage.Slot.key hEq))
    simp only [hasRole, getHasRoleIndex, StorageCodecs.ledgerGet_congr_slot ctx next state
      .persistent hasRoleKey ValCodec.u32 (other, otherRole) hSlot]

/-- `revokeRole` modifies at most `.persistent` `HasRole(account, role)` (plus any signed-auth nonce
consumed during `authorizeAddress`), leaving all other slots unchanged. -/
theorem revokeRole_preserves_other_slot (ctx : LedgerState.Context)
    (state next : LedgerState.State)
    (account : StellarAsset.Address) (role : Role) (caller : StellarAsset.Address)
    (hOk : revokeRole ctx state account role caller = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNotTarget : slot ≠ ctx.storage.slot .persistent (hasRoleKey.encode (account, role)))
    (hNonNonce : ∀ nk, slot ≠ LedgerState.nonceSlot nk) :
    next.store slot = state.store slot := by
  unfold revokeRole at hOk
  obtain ⟨authed, hEns, hRest⟩ := successfulBind hOk
  have hAuthed := ensureAdminOrRoleAdmin_preserves_non_nonce ctx state authed role caller
    hEns slot hNonNonce
  obtain ⟨held, _, hRest⟩ := successfulBind hRest
  cases held with
  | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRest
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRest
    exact (StorageCodecs.ledgerRemove_preserves_other_slot ctx authed next .persistent
      hasRoleKey ValCodec.u32 (account, role) (mapError_eq_ok hRest) slot hNotTarget).trans hAuthed

/-! ## Concrete End-to-End Non-Vacuity Witness -/

section Witness

private def witnessContract : Auth.ContractId := 20#256
private def adminAcct : BitVec 256 := 1#256
private def managerAcct : BitVec 256 := 2#256
private def minterAcct : BitVec 256 := 3#256
private def adminAddr : StellarAsset.Address := .account adminAcct
private def managerAddr : StellarAsset.Address := .account managerAcct
private def minterAddr : StellarAsset.Address := .account minterAcct

private def minterRole : Role := "minter".toUTF8
private def minterAdminRole : Role := "minter_admin".toUTF8

private def witnessInv : Auth.Invocation RuntimeVal := ⟨witnessContract, "rbac", []⟩
private def witnessGrant : Auth.Tree RuntimeVal := .node witnessInv []

private def witnessCtx (source : BitVec 256) : LedgerState.Context :=
  { storage := ⟨witnessContract, fun _ => some .readWrite, 100, 100⟩
    time := { sequence := 100, maxLiveUntil := 10000 }
    source := source }

private def asCaller (source : BitVec 256) (s : LedgerState.State) : LedgerState.State :=
  { s with auth := SourceAccountAuth.State.start source witnessInv [witnessGrant] }

private def authedCaller (source : BitVec 256) (s : LedgerState.State) : LedgerState.State :=
  { s with auth := ⟨source, [witnessInv], [⟨witnessGrant, [[]], [⟨witnessInv, some []⟩]⟩], []⟩ }

private def emptyState : LedgerState.State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start adminAcct witnessInv [witnessGrant]
    contractTtl := fun _ => none
    events := #[] }

private theorem authorizeAddress_asCaller (source : BitVec 256) (s : LedgerState.State)
    (hNoSigned : s.signedAuthorization = none) :
    LedgerState.authorizeAddress (witnessCtx source) (asCaller source s) (.account source) =
      .ok (authedCaller source s) := by
  simp [LedgerState.authorizeAddress, asCaller, authedCaller, hNoSigned,
    SourceAccountAuth.authorize_single_grant, Auth.Invocation.withArgs, Auth.Tree.invocation,
    witnessGrant, Except.map, Except.mapError]

/-- Zero-hypothesis executable witness exercising `setAdmin`, admin `grantRole`, `setRoleAdmin`
delegation, non-admin role-admin `grantRole`, unauthorized `grantRole` rejection, `onlyRole`
enforcement, and `revokeRole` revocation. -/
theorem accessControl_end_to_end_nonvacuity :
    ∃ s1 s2 s3 s4 s5,
      setAdmin (witnessCtx adminAcct) emptyState adminAddr = .ok s1 ∧
      grantRole (witnessCtx adminAcct) (asCaller adminAcct s1) managerAddr minterAdminRole adminAddr = .ok s2 ∧
      setRoleAdmin (witnessCtx adminAcct) (asCaller adminAcct s2) minterRole minterAdminRole = .ok s3 ∧
      grantRole (witnessCtx minterAcct) (asCaller minterAcct s3) minterAddr minterRole minterAddr =
        .error .unauthorized ∧
      grantRole (witnessCtx managerAcct) (asCaller managerAcct s3) minterAddr minterRole managerAddr = .ok s4 ∧
      hasRole (witnessCtx minterAcct) s4 minterAddr minterRole = .ok true ∧
      (∃ authed, onlyRole (witnessCtx minterAcct) (asCaller minterAcct s4) minterAddr minterRole = .ok authed) ∧
      revokeRole (witnessCtx managerAcct) (asCaller managerAcct s4) minterAddr minterRole managerAddr = .ok s5 ∧
      hasRole (witnessCtx minterAcct) s5 minterAddr minterRole = .ok false ∧
      onlyRole (witnessCtx minterAcct) (asCaller minterAcct s5) minterAddr minterRole =
        .error .unauthorized := by
  -- Step 1: setAdmin
  have hHas0 : StorageCodecs.ledgerHas (witnessCtx adminAcct) emptyState .instance
      adminKey ValCodec.address () = .ok false := rfl
  obtain ⟨s1, hs1Set, hSa1⟩ := StorageCodecs.ledgerSet_ok_of_enforce (witnessCtx adminAcct)
    emptyState .instance adminKey ValCodec.address () adminAddr
    (Host.Storage.enforce_instance _ _ .readWrite)
  have hs1 : setAdmin (witnessCtx adminAcct) emptyState adminAddr = .ok s1 := by
    simp [setAdmin, hHas0, hs1Set, Bind.bind, Except.bind, Except.mapError]
  have hAdm1 := setAdmin_sets_admin (witnessCtx adminAcct) emptyState s1 adminAddr hs1
  have hHr1_mgr : hasRole (witnessCtx adminAcct) s1 managerAddr minterAdminRole = .ok false := by
    have hSlot := StorageCodecs.ledgerSet_preserves_other_slot (witnessCtx adminAcct)
      emptyState s1 .instance adminKey ValCodec.address () adminAddr hs1Set
      ((witnessCtx adminAcct).storage.slot .persistent (hasRoleKey.encode (managerAddr, minterAdminRole)))
      (fun hEq => by cases congrArg Host.Storage.Slot.durability hEq)
    have h0 : hasRole (witnessCtx adminAcct) emptyState managerAddr minterAdminRole = .ok false := rfl
    simpa [hasRole, getHasRoleIndex, StorageCodecs.ledgerGet_congr_slot (witnessCtx adminAcct)
      s1 emptyState .persistent hasRoleKey ValCodec.u32 (managerAddr, minterAdminRole) hSlot] using h0
  have hHr1_minter_ma : hasRole (witnessCtx adminAcct) s1 minterAddr minterAdminRole = .ok false := by
    have hSlot := StorageCodecs.ledgerSet_preserves_other_slot (witnessCtx adminAcct)
      emptyState s1 .instance adminKey ValCodec.address () adminAddr hs1Set
      ((witnessCtx adminAcct).storage.slot .persistent (hasRoleKey.encode (minterAddr, minterAdminRole)))
      (fun hEq => by cases congrArg Host.Storage.Slot.durability hEq)
    have h0 : hasRole (witnessCtx adminAcct) emptyState minterAddr minterAdminRole = .ok false := rfl
    simpa [hasRole, getHasRoleIndex, StorageCodecs.ledgerGet_congr_slot (witnessCtx adminAcct)
      s1 emptyState .persistent hasRoleKey ValCodec.u32 (minterAddr, minterAdminRole) hSlot] using h0
  have hHr1_minter_m : hasRole (witnessCtx adminAcct) s1 minterAddr minterRole = .ok false := by
    have hSlot := StorageCodecs.ledgerSet_preserves_other_slot (witnessCtx adminAcct)
      emptyState s1 .instance adminKey ValCodec.address () adminAddr hs1Set
      ((witnessCtx adminAcct).storage.slot .persistent (hasRoleKey.encode (minterAddr, minterRole)))
      (fun hEq => by cases congrArg Host.Storage.Slot.durability hEq)
    have h0 : hasRole (witnessCtx adminAcct) emptyState minterAddr minterRole = .ok false := rfl
    simpa [hasRole, getHasRoleIndex, StorageCodecs.ledgerGet_congr_slot (witnessCtx adminAcct)
      s1 emptyState .persistent hasRoleKey ValCodec.u32 (minterAddr, minterRole) hSlot] using h0
  have hRa1 : getRoleAdmin (witnessCtx adminAcct) s1 minterAdminRole = .ok none := by
    have hSlot := StorageCodecs.ledgerSet_preserves_other_slot (witnessCtx adminAcct)
      emptyState s1 .instance adminKey ValCodec.address () adminAddr hs1Set
      ((witnessCtx adminAcct).storage.slot .persistent (roleAdminKey.encode minterAdminRole))
      (fun hEq => by cases congrArg Host.Storage.Slot.durability hEq)
    have h0 : getRoleAdmin (witnessCtx adminAcct) emptyState minterAdminRole = .ok none := rfl
    simpa [getRoleAdmin, StorageCodecs.ledgerGet_congr_slot (witnessCtx adminAcct)
      s1 emptyState .persistent roleAdminKey ValCodec.symbol minterAdminRole hSlot] using h0
  -- Step 2: admin grants minterAdminRole to managerAddr
  have hAz1 := authorizeAddress_asCaller adminAcct s1 hSa1
  have hEns2 : ensureAdminOrRoleAdmin (witnessCtx adminAcct) (asCaller adminAcct s1)
      minterAdminRole adminAddr = .ok (authedCaller adminAcct s1) := by
    have hAdm1C : getAdmin (witnessCtx adminAcct) (asCaller adminAcct s1) = .ok (some adminAddr) := hAdm1
    have hRa1C : getRoleAdmin (witnessCtx adminAcct) (asCaller adminAcct s1) minterAdminRole = .ok none := hRa1
    simp [ensureAdminOrRoleAdmin, hAdm1C, hRa1C, adminAddr, StellarAsset.Address.toStrKey, hAz1,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  obtain ⟨s2, hs2Set, hSa2⟩ := StorageCodecs.ledgerSet_ok_of_enforce (witnessCtx adminAcct)
    (authedCaller adminAcct s1) .persistent hasRoleKey ValCodec.u32 (managerAddr, minterAdminRole) 0 rfl
  have hs2 : grantRole (witnessCtx adminAcct) (asCaller adminAcct s1) managerAddr minterAdminRole
      adminAddr = .ok s2 := by
    have hHrAuthed : hasRole (witnessCtx adminAcct) (authedCaller adminAcct s1)
        managerAddr minterAdminRole = .ok false := hHr1_mgr
    simp [grantRole, hEns2, hHrAuthed, hs2Set, Bind.bind, Except.bind, Except.mapError]
  have hMgrHas2 := grantRole_then_hasRole (witnessCtx adminAcct) (asCaller adminAcct s1) s2
    managerAddr minterAdminRole adminAddr hs2
  obtain ⟨hAdm2Eq, _, hHr2Other⟩ := grantRole_frame_isolation (witnessCtx adminAcct)
    (asCaller adminAcct s1) s2 managerAddr minterAdminRole adminAddr hs2
  have hAdm2 : getAdmin (witnessCtx adminAcct) s2 = .ok (some adminAddr) := hAdm2Eq.trans hAdm1
  have hMinterNoMa2 : hasRole (witnessCtx adminAcct) s2 minterAddr minterAdminRole = .ok false :=
    (hHr2Other minterAddr minterAdminRole (by decide)).trans hHr1_minter_ma
  have hMinterNoM2 : hasRole (witnessCtx adminAcct) s2 minterAddr minterRole = .ok false :=
    (hHr2Other minterAddr minterRole (by decide)).trans hHr1_minter_m
  -- Step 3: admin calls setRoleAdmin minterRole minterAdminRole
  have hAz2 := authorizeAddress_asCaller adminAcct s2 (hSa2.trans hSa1)
  obtain ⟨s3, hs3Set, hSa3⟩ := StorageCodecs.ledgerSet_ok_of_enforce (witnessCtx adminAcct)
    (authedCaller adminAcct s2) .persistent roleAdminKey ValCodec.symbol minterRole minterAdminRole rfl
  have hs3 : setRoleAdmin (witnessCtx adminAcct) (asCaller adminAcct s2) minterRole minterAdminRole = .ok s3 := by
    have hAdm2C : getAdmin (witnessCtx adminAcct) (asCaller adminAcct s2) = .ok (some adminAddr) := hAdm2
    simp [setRoleAdmin, enforceAdminAuth, hAdm2C, adminAddr, StellarAsset.Address.toStrKey, hAz2, hs3Set,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  obtain ⟨hRa3, hAdm3Eq, hHr3Eq⟩ :=
    setRoleAdmin_sets_roleAdmin_and_preserves_hasRole (witnessCtx adminAcct)
      (asCaller adminAcct s2) s3 minterRole minterAdminRole hs3
  have hAdm3 : getAdmin (witnessCtx adminAcct) s3 = .ok (some adminAddr) := hAdm3Eq.trans hAdm2
  have hMinterNoMa3 : hasRole (witnessCtx minterAcct) (asCaller minterAcct s3) minterAddr minterAdminRole = .ok false :=
    (hHr3Eq minterAddr minterAdminRole).trans hMinterNoMa2
  have hMinterNoM3 : hasRole (witnessCtx managerAcct) s3 minterAddr minterRole = .ok false :=
    (hHr3Eq minterAddr minterRole).trans hMinterNoM2
  -- Step 4: minterAddr attempting self-grant is rejected!
  have hUnauthGrant := grantRole_unauthorized_rejected (witnessCtx minterAcct) (asCaller minterAcct s3)
    minterAddr minterRole minterAddr (some adminAddr) (some minterAdminRole)
    hAdm3 (fun _ h => by cases h; decide) hRa3 (fun _ h => by cases h; exact hMinterNoMa3)
  -- Step 5: managerAddr (non-admin delegate holding minterAdminRole!) grants minterRole to minterAddr!
  have hNoSa3 : s3.signedAuthorization = none := hSa3.trans (hSa2.trans hSa1)
  have hMgrHas3 : hasRole (witnessCtx managerAcct) (asCaller managerAcct s3) managerAddr minterAdminRole = .ok true :=
    (hHr3Eq managerAddr minterAdminRole).trans hMgrHas2
  obtain ⟨s4, hs4, hMinterHas4, hSa4⟩ := grantRole_by_roleAdmin_ok (witnessCtx managerAcct)
    (asCaller managerAcct s3) (authedCaller managerAcct s3)
    minterRole minterAdminRole managerAddr minterAddr (some adminAddr) false
    hAdm3 hRa3 hMgrHas3 (authorizeAddress_asCaller managerAcct s3 hNoSa3) hMinterNoM3 rfl
  -- Step 6: minterAddr passes `onlyRole` on minterRole!
  have hNoSa4 : s4.signedAuthorization = none := hSa4.trans hNoSa3
  have hOnlyRole4 : onlyRole (witnessCtx minterAcct) (asCaller minterAcct s4) minterAddr minterRole =
      .ok (authedCaller minterAcct s4) := by
    have hHas4C : hasRole (witnessCtx minterAcct) (asCaller minterAcct s4) minterAddr minterRole = .ok true :=
      hMinterHas4
    have hAzM4 := authorizeAddress_asCaller minterAcct s4 hNoSa4
    unfold onlyRole ensureRole
    rw [hHas4C]
    simp [minterAddr, StellarAsset.Address.toStrKey, hAzM4,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  -- Step 7: managerAddr revokes minterRole from minterAddr, disabling `onlyRole`!
  obtain ⟨hAdm4Eq, hRa4Eq, hHr4Other⟩ := grantRole_frame_isolation (witnessCtx managerAcct)
    (asCaller managerAcct s3) s4 minterAddr minterRole managerAddr hs4
  have hAdm4 : getAdmin (witnessCtx managerAcct) (asCaller managerAcct s4) = .ok (some adminAddr) :=
    hAdm4Eq.trans hAdm3
  have hRa4 : getRoleAdmin (witnessCtx managerAcct) (asCaller managerAcct s4) minterRole =
      .ok (some minterAdminRole) :=
    (hRa4Eq minterRole).trans hRa3
  have hMgrHas4 : hasRole (witnessCtx managerAcct) (asCaller managerAcct s4) managerAddr minterAdminRole =
      .ok true :=
    (hHr4Other managerAddr minterAdminRole (by decide)).trans hMgrHas3
  obtain ⟨s5, hs5, hMinterHas5⟩ := revokeRole_by_roleAdmin_ok (witnessCtx managerAcct)
    (asCaller managerAcct s4) (authedCaller managerAcct s4)
    minterRole minterAdminRole managerAddr minterAddr (some adminAddr)
    hAdm4 hRa4 hMgrHas4 (authorizeAddress_asCaller managerAcct s4 hNoSa4) hMinterHas4 rfl
  have hOnlyRole5 := onlyRole_missing_role_rejected (witnessCtx minterAcct)
    (asCaller minterAcct s5) minterAddr minterRole hMinterHas5
  exact ⟨s1, s2, s3, s4, s5, hs1, hs2, hs3, hUnauthGrant, hs4, hMinterHas4,
    ⟨_, hOnlyRole4⟩, hs5, hMinterHas5, hOnlyRole5⟩

end Witness

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.AccessControl
