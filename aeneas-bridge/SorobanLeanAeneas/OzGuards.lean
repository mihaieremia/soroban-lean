import SorobanLean.OpenZeppelin.Ownable
import SorobanLean.OpenZeppelin.Pausable
import SorobanLeanAeneas.HostBridge

/-! # OpenZeppelin guards over `EnvState` / Aeneas `Result`

`SorobanLean.OpenZeppelin.Ownable` and `.Pausable` model `#[only_owner]`, `#[when_not_paused]` and
`#[when_paused]` over `LedgerState.State` in the `Except` monad. Aeneas bridge flows (for example a
pool mutator `do let e1 ← HostBridge.requireAuth env owner; …`) run in `Result` over
`HostBridge.EnvState`. This module lifts the three guards into that setting, with the same
trapping convention as `HostBridge.liftHost`: a contract error from the guard (`OwnerNotSet = 2100`,
`EnforcedPause = 1000`, `ExpectedPause = 1001`) or a failed authorization aborts the invocation as
`.fail .panic`.

For each guard there are:
* characterisation lemmas (`*_ok_iff`, `*_fail_of_*`), which reduce the guard to the OZ model;
* frame lemmas: `onlyOwner` changes only the authorization state (nonces in `.temporary` storage,
  auth frames), and the pause guards return their input `EnvState` unchanged;
* rollback lemmas: a flow that starts with a failing guard leaves `EnvState` unchanged under
  `HostBridge.runAtomic`;
* the bridge equation `onlyOwner_eq_requireAuth`: with the stored owner known, `onlyOwner` is
  `HostBridge.requireAuth` on that owner, so flows written with `requireAuth env owner` inherit every
  `onlyOwner` lemma.
-/

namespace SorobanLeanAeneas.OzGuards

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK
open SorobanLeanAeneas.HostBridge

abbrev Ownable.Error := SorobanLean.OpenZeppelin.Ownable.Error
abbrev Pausable.Error := SorobanLean.OpenZeppelin.Pausable.Error

/-! ## `#[only_owner]` -/

/-- `enforce_owner_auth` over `EnvState`: reads `Owner` from `.instance` storage and requires its
authorization. Returns the owner and the post-authorization environment. -/
def onlyOwner (env : EnvState) : Result (StellarAsset.Address × EnvState) :=
  liftHost (((SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth env.ctx env.state).mapError
      SorobanLean.OpenZeppelin.Ownable.Error.toHostError).map
    fun (owner, state) => (owner, { env with state }))

/-- `#[only_owner]` wrapping a stateful body. -/
def withOnlyOwner {β : Type} (body : StellarAsset.Address → EnvState → Result (β × EnvState))
    (env : EnvState) : Result (β × EnvState) := do
  let (owner, e1) ← onlyOwner env
  body owner e1

/-- The stored owner, as `Result` (traps on a host/decode error). -/
def getOwner (env : EnvState) : Result (Option StellarAsset.Address) :=
  liftHost ((SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state).mapError
    SorobanLean.OpenZeppelin.Ownable.Error.toHostError)

theorem getOwner_eq_ok_iff {env : EnvState} {o : Option StellarAsset.Address} :
    getOwner env = ok o ↔ SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok o := by
  unfold getOwner
  cases h : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state <;>
    simp [liftHost, Except.mapError, Result.fail_eq_vis]

/-- Every successful `onlyOwner` is the OZ guard's success, lifted. -/
theorem onlyOwner_ok_iff {env next : EnvState} {owner : StellarAsset.Address} :
    onlyOwner env = ok (owner, next) ↔
      ∃ state, SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth env.ctx env.state =
          .ok (owner, state) ∧ next = { env with state } := by
  unfold onlyOwner
  cases h : SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth env.ctx env.state with
  | error e => simp [liftHost, Except.mapError, Except.map, Result.fail_eq_vis]
  | ok p =>
    obtain ⟨o, st⟩ := p
    simp only [Except.mapError, Except.map, liftHost, ok.injEq, Prod.mk.injEq, Except.ok.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨st, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨s, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

/-- `onlyOwner` aborts whenever the OZ guard returns an error. -/
theorem onlyOwner_fail_of_enforceOwnerAuth {env : EnvState} {err : Ownable.Error}
    (h : SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth env.ctx env.state = .error err) :
    onlyOwner env = .fail .panic := by
  simp [onlyOwner, h, liftHost, Except.mapError, Except.map]

/-- No `Owner` entry (never set, or renounced): `onlyOwner` aborts (`OwnerNotSet`). -/
theorem onlyOwner_missing_owner {env : EnvState}
    (hNone : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok none) :
    onlyOwner env = .fail .panic :=
  onlyOwner_fail_of_enforceOwnerAuth (err := .ownerNotSet) (by
    simp [SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth, hNone, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw])

/-- The stored owner does not authorize: `onlyOwner` aborts. -/
theorem onlyOwner_unauthorized {env : EnvState} {owner : StellarAsset.Address} {err : HostError}
    (hOwner : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok (some owner))
    (hAuth : LedgerState.authorizeAddress env.ctx env.state owner.toStrKey = .error err) :
    onlyOwner env = .fail .panic :=
  onlyOwner_fail_of_enforceOwnerAuth (err := .host err) (by
    simp [SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth, hOwner, hAuth, Bind.bind,
      Except.bind, Except.mapError])

/-- Bridge equation: when `Owner` holds `owner`, `onlyOwner` is `HostBridge.requireAuth env owner`
tagged with `owner`. Flows written as `let e1 ← requireAuth env owner` therefore satisfy every
`onlyOwner` lemma once the caller shows `owner` is the stored owner. -/
theorem onlyOwner_eq_requireAuth {env : EnvState} {owner : StellarAsset.Address}
    (hOwner : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok (some owner)) :
    onlyOwner env = (do let e ← requireAuth env owner; ok (owner, e)) := by
  unfold onlyOwner requireAuth SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth
  cases h : LedgerState.authorizeAddress env.ctx env.state owner.toStrKey .current <;>
    simp [hOwner, h, Bind.bind, Except.bind, Except.mapError, Except.map, Pure.pure, Except.pure,
      liftHost]

/-- The converse reading of `onlyOwner_eq_requireAuth`, in the shape used by existing bridge files:
`requireAuth` on the stored owner is the lifted OZ guard. -/
theorem requireAuth_eq_enforceOwnerAuth {env : EnvState} {owner : StellarAsset.Address}
    (hOwner : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok (some owner)) :
    requireAuth env owner =
      liftHost (((SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth env.ctx env.state).mapError
        SorobanLean.OpenZeppelin.Ownable.Error.toHostError).map fun (_, state) => { env with state }) := by
  unfold requireAuth SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth
  cases h : LedgerState.authorizeAddress env.ctx env.state owner.toStrKey .current <;>
    simp [hOwner, h, Bind.bind, Except.bind, Except.mapError, Except.map, Pure.pure, Except.pure,
      SorobanLean.OpenZeppelin.Ownable.Error.toHostError]

/-- A flow gated by `requireAuth` on the stored owner aborts whenever the OZ guard rejects. -/
theorem requireAuth_fail_of_enforceOwnerAuth {env : EnvState} {owner : StellarAsset.Address}
    {err : Ownable.Error}
    (hOwner : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok (some owner))
    (hFail : SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth env.ctx env.state = .error err) :
    requireAuth env owner = .fail .panic := by
  simp [requireAuth_eq_enforceOwnerAuth hOwner, hFail, Except.mapError, Except.map, liftHost]

/-! ### `onlyOwner` frame lemmas -/

private theorem onlyOwner_ok_auth {env next : EnvState} {owner : StellarAsset.Address}
    (h : onlyOwner env = ok (owner, next)) :
    SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok (some owner) ∧
      LedgerState.authorizeAddress env.ctx env.state owner.toStrKey .current none =
        .ok next.state ∧ next.ctx = env.ctx := by
  obtain ⟨st, hEnf, rfl⟩ := onlyOwner_ok_iff.mp h
  unfold SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth at hEnf
  cases hG : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state with
  | error e => simp [hG, Bind.bind, Except.bind] at hEnf
  | ok o =>
    cases o with
    | none =>
      simp [hG, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hEnf
    | some o =>
      cases hA : LedgerState.authorizeAddress env.ctx env.state o.toStrKey .current none with
      | error e => simp [hG, hA, Bind.bind, Except.bind, Except.mapError] at hEnf
      | ok s =>
        simp [hG, hA, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure] at hEnf
        obtain ⟨rfl, rfl⟩ := hEnf
        exact ⟨rfl, hA, rfl⟩

/-- A passing `onlyOwner` read `Owner = some owner`. -/
theorem onlyOwner_ok_owner {env next : EnvState} {owner : StellarAsset.Address}
    (h : onlyOwner env = ok (owner, next)) :
    SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok (some owner) :=
  (onlyOwner_ok_auth h).1

/-- A passing `onlyOwner` is exactly `requireAuth` on the owner it read. -/
theorem onlyOwner_ok_requireAuth {env next : EnvState} {owner : StellarAsset.Address}
    (h : onlyOwner env = ok (owner, next)) : requireAuth env owner = ok next := by
  obtain ⟨_, hA, hCtx⟩ := onlyOwner_ok_auth h
  have : next = { env with state := next.state } := by cases next; cases env; simp_all
  rw [this]
  simp [requireAuth, hA, liftHost, Except.map]

theorem onlyOwner_preserves_ctx {env next : EnvState} {owner : StellarAsset.Address}
    (h : onlyOwner env = ok (owner, next)) : next.ctx = env.ctx :=
  (onlyOwner_ok_auth h).2.2

/-- `onlyOwner` changes no event and no storage slot except authorization nonces. -/
theorem onlyOwner_preserves_non_nonce_slots_and_events {env next : EnvState}
    {owner : StellarAsset.Address} (h : onlyOwner env = ok (owner, next)) :
    next.state.events = env.state.events ∧
      ∀ slot, (∀ key, slot ≠ LedgerState.nonceSlot key) →
        next.state.store slot = env.state.store slot :=
  requireAuth_preserves_non_nonce_slots_and_events (onlyOwner_ok_requireAuth h)

/-- `onlyOwner` changes no `.instance` or `.persistent` slot. -/
theorem onlyOwner_preserves_non_temp_slots {env next : EnvState} {owner : StellarAsset.Address}
    (h : onlyOwner env = ok (owner, next))
    (slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal)
    (nonTemp : slot.durability ≠ .temporary) :
    next.state.store slot = env.state.store slot :=
  requireAuth_preserves_non_temp_slots (onlyOwner_ok_requireAuth h) slot nonTemp

/-- Without signed authorization entries, a passing `onlyOwner` changes neither store nor events. -/
theorem onlyOwner_preserves_store_and_events {env next : EnvState} {owner : StellarAsset.Address}
    (noSigned : env.state.signedAuthorization = none) (h : onlyOwner env = ok (owner, next)) :
    next.state.store = env.state.store ∧ next.state.events = env.state.events :=
  requireAuth_preserves_store_and_events noSigned (onlyOwner_ok_requireAuth h)

/-! ### `onlyOwner` rollback -/

theorem withOnlyOwner_fail_of_onlyOwner {β : Type}
    {body : StellarAsset.Address → EnvState → Result (β × EnvState)} {env : EnvState} {e : Error}
    (h : onlyOwner env = .fail e) : withOnlyOwner body env = .fail e := by
  simp [withOnlyOwner, h]

theorem withOnlyOwner_ok {β : Type}
    {body : StellarAsset.Address → EnvState → Result (β × EnvState)} {env e1 : EnvState}
    {owner : StellarAsset.Address} (h : onlyOwner env = ok (owner, e1)) :
    withOnlyOwner body env = body owner e1 := by
  simp [withOnlyOwner, h]

/-- `OwnerNotSet`: the guarded flow aborts and `runAtomic` leaves the environment unchanged. -/
theorem withOnlyOwner_missing_owner_rollback {α β : Type}
    (body : α → StellarAsset.Address → EnvState → Result (β × EnvState)) {env : EnvState} (arg : α)
    (hNone : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok none) :
    runAtomic (fun e a => withOnlyOwner (body a) e) env arg = (.fail .panic, env) :=
  runAtomic_fail_rolls_back (withOnlyOwner_fail_of_onlyOwner (onlyOwner_missing_owner hNone))

/-- The stored owner does not authorize: the guarded flow aborts and rolls back. -/
theorem withOnlyOwner_unauthorized_rollback {α β : Type}
    (body : α → StellarAsset.Address → EnvState → Result (β × EnvState)) {env : EnvState} (arg : α)
    {owner : StellarAsset.Address} {err : HostError}
    (hOwner : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok (some owner))
    (hAuth : LedgerState.authorizeAddress env.ctx env.state owner.toStrKey = .error err) :
    runAtomic (fun e a => withOnlyOwner (body a) e) env arg = (.fail .panic, env) :=
  runAtomic_fail_rolls_back (withOnlyOwner_fail_of_onlyOwner (onlyOwner_unauthorized hOwner hAuth))

/-- The same rollback for flows written with `requireAuth` on the stored owner (the shape of
`poolMutatorFlow`): any OZ guard failure aborts and leaves the environment unchanged. -/
theorem requireAuth_owner_rollback {α β : Type}
    (body : α → EnvState → Result (β × EnvState)) {env : EnvState} (arg : α)
    {owner : StellarAsset.Address} {err : Ownable.Error}
    (hOwner : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok (some owner))
    (hFail : SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth env.ctx env.state = .error err) :
    runAtomic (fun e a => do let e1 ← requireAuth e owner; body a e1) env arg =
      (.fail .panic, env) :=
  runAtomic_fail_rolls_back (by simp [requireAuth_fail_of_enforceOwnerAuth hOwner hFail])

/-! ## `#[when_not_paused]` / `#[when_paused]` -/

/-- The `Paused` flag (`false` when absent), as `Result`. -/
def paused (env : EnvState) : Result Bool :=
  liftHost ((SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state).mapError
    SorobanLean.OpenZeppelin.Pausable.Error.toHostError)

/-- `#[when_not_paused]`: returns its input environment unchanged when the contract is not paused,
and aborts (`EnforcedPause`) otherwise. Returning the `EnvState` lets flows chain it like
`requireAuth`: `let e1 ← whenNotPaused env`. -/
def whenNotPaused (env : EnvState) : Result EnvState :=
  liftHost (((SorobanLean.OpenZeppelin.Pausable.whenNotPaused env.ctx env.state).mapError
    SorobanLean.OpenZeppelin.Pausable.Error.toHostError).map fun _ => env)

/-- `#[when_paused]`: returns its input environment unchanged when the contract is paused, and
aborts (`ExpectedPause`) otherwise. -/
def whenPaused (env : EnvState) : Result EnvState :=
  liftHost (((SorobanLean.OpenZeppelin.Pausable.whenPaused env.ctx env.state).mapError
    SorobanLean.OpenZeppelin.Pausable.Error.toHostError).map fun _ => env)

def withWhenNotPaused {β : Type} (body : EnvState → Result (β × EnvState)) (env : EnvState) :
    Result (β × EnvState) := do
  let e1 ← whenNotPaused env
  body e1

def withWhenPaused {β : Type} (body : EnvState → Result (β × EnvState)) (env : EnvState) :
    Result (β × EnvState) := do
  let e1 ← whenPaused env
  body e1

theorem paused_eq_ok_iff {env : EnvState} {b : Bool} :
    paused env = ok b ↔ SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok b := by
  unfold paused
  cases h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state <;>
    simp [liftHost, Except.mapError, Result.fail_eq_vis]

theorem whenNotPaused_ok_iff {env next : EnvState} :
    whenNotPaused env = ok next ↔
      SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok false ∧ next = env := by
  unfold whenNotPaused SorobanLean.OpenZeppelin.Pausable.whenNotPaused
  cases h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state with
  | error e => simp [Bind.bind, Except.bind, Except.mapError, Except.map, liftHost,
      Result.fail_eq_vis]
  | ok b =>
    cases b <;> simp [Bind.bind, Except.bind, Except.mapError, Except.map, liftHost, Pure.pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw, Result.fail_eq_vis, eq_comm]

theorem whenPaused_ok_iff {env next : EnvState} :
    whenPaused env = ok next ↔
      SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok true ∧ next = env := by
  unfold whenPaused SorobanLean.OpenZeppelin.Pausable.whenPaused
  cases h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state with
  | error e => simp [Bind.bind, Except.bind, Except.mapError, Except.map, liftHost,
      Result.fail_eq_vis]
  | ok b =>
    cases b <;> simp [Bind.bind, Except.bind, Except.mapError, Except.map, liftHost, Pure.pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw, Result.fail_eq_vis, eq_comm]

/-- Frame: a passing `whenNotPaused` only reads; the environment is returned unchanged. -/
theorem whenNotPaused_frame {env next : EnvState} (h : whenNotPaused env = ok next) : next = env :=
  (whenNotPaused_ok_iff.mp h).2

/-- Frame: a passing `whenPaused` only reads; the environment is returned unchanged. -/
theorem whenPaused_frame {env next : EnvState} (h : whenPaused env = ok next) : next = env :=
  (whenPaused_ok_iff.mp h).2

theorem whenNotPaused_of_unpaused {env : EnvState}
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok false) :
    whenNotPaused env = ok env :=
  whenNotPaused_ok_iff.mpr ⟨h, rfl⟩

theorem whenPaused_of_paused {env : EnvState}
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok true) :
    whenPaused env = ok env :=
  whenPaused_ok_iff.mpr ⟨h, rfl⟩

/-- No `Paused` entry (never paused): `whenNotPaused` passes. -/
theorem whenNotPaused_of_absent {env : EnvState}
    (absent : Storage.valueAt env.state.store
      (SorobanLean.OpenZeppelin.Pausable.pausedSlot env.ctx) = none) :
    whenNotPaused env = ok env :=
  whenNotPaused_of_unpaused (SorobanLean.OpenZeppelin.Pausable.paused_default_false _ _ absent)

theorem whenNotPaused_fail_of_paused {env : EnvState}
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok true) :
    whenNotPaused env = .fail .panic := by
  simp [whenNotPaused, SorobanLean.OpenZeppelin.Pausable.whenNotPaused, h, Bind.bind,
    Except.bind, Except.mapError, Except.map, liftHost, throw, throwThe, MonadExceptOf.throw]

theorem whenPaused_fail_of_unpaused {env : EnvState}
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok false) :
    whenPaused env = .fail .panic := by
  simp [whenPaused, SorobanLean.OpenZeppelin.Pausable.whenPaused, h, Bind.bind,
    Except.bind, Except.mapError, Except.map, liftHost, throw, throwThe, MonadExceptOf.throw]

theorem whenNotPaused_fail_of_error {env : EnvState} {err : Pausable.Error}
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .error err) :
    whenNotPaused env = .fail .panic := by
  simp [whenNotPaused, SorobanLean.OpenZeppelin.Pausable.whenNotPaused, h, Bind.bind,
    Except.bind, Except.mapError, Except.map, liftHost]

/-- The `Paused` flag depends only on the context and the `Paused` slot. -/
theorem paused_congr {ctx : LedgerState.Context} {s₁ s₂ : LedgerState.State}
    (h : s₂.store (SorobanLean.OpenZeppelin.Pausable.pausedSlot ctx) =
      s₁.store (SorobanLean.OpenZeppelin.Pausable.pausedSlot ctx)) :
    SorobanLean.OpenZeppelin.Pausable.paused ctx s₂ =
      SorobanLean.OpenZeppelin.Pausable.paused ctx s₁ := by
  have hv : Storage.valueAt s₂.store (SorobanLean.OpenZeppelin.Pausable.pausedSlot ctx) =
      Storage.valueAt s₁.store (SorobanLean.OpenZeppelin.Pausable.pausedSlot ctx) := by
    simp [Storage.valueAt, h]
  unfold SorobanLean.OpenZeppelin.Pausable.paused
  rw [SorobanLean.SDK.Storage.get_spec, SorobanLean.SDK.Storage.get_spec]
  exact hv ▸ rfl

/-- The `Paused` slot is `.instance`, so authorization (which writes only `.temporary` nonces)
never changes the pause state. Any flow step that preserves non-temporary slots and the context
preserves the result of `whenNotPaused`. -/
theorem paused_preserved_of_non_temp {env next : EnvState} (hCtx : next.ctx = env.ctx)
    (hSlots : ∀ slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal,
      slot.durability ≠ .temporary → next.state.store slot = env.state.store slot) :
    SorobanLean.OpenZeppelin.Pausable.paused next.ctx next.state =
      SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state := by
  rw [hCtx]
  exact paused_congr (hSlots _ (by
    simp [SorobanLean.OpenZeppelin.Pausable.pausedSlot, Storage.Context.slot]))

/-- `requireAuth` (and hence `onlyOwner`) preserves the pause state. -/
theorem paused_after_requireAuth {env next : EnvState} {who : StellarAsset.Address}
    (h : requireAuth env who = ok next) :
    SorobanLean.OpenZeppelin.Pausable.paused next.ctx next.state =
      SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state :=
  paused_preserved_of_non_temp (requireAuth_preserves_ctx h)
    (fun slot hT => requireAuth_preserves_non_temp_slots h slot hT)

theorem paused_after_onlyOwner {env next : EnvState} {owner : StellarAsset.Address}
    (h : onlyOwner env = ok (owner, next)) :
    SorobanLean.OpenZeppelin.Pausable.paused next.ctx next.state =
      SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state :=
  paused_after_requireAuth (onlyOwner_ok_requireAuth h)

/-! ### Pause rollback -/

theorem withWhenNotPaused_ok {β : Type} {body : EnvState → Result (β × EnvState)} {env : EnvState}
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok false) :
    withWhenNotPaused body env = body env := by
  simp [withWhenNotPaused, whenNotPaused_of_unpaused h]

theorem withWhenPaused_ok {β : Type} {body : EnvState → Result (β × EnvState)} {env : EnvState}
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok true) :
    withWhenPaused body env = body env := by
  simp [withWhenPaused, whenPaused_of_paused h]

/-- `EnforcedPause`: a `#[when_not_paused]` flow aborts while paused and rolls back. -/
theorem withWhenNotPaused_paused_rollback {α β : Type}
    (body : α → EnvState → Result (β × EnvState)) {env : EnvState} (arg : α)
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok true) :
    runAtomic (fun e a => withWhenNotPaused (body a) e) env arg = (.fail .panic, env) :=
  runAtomic_fail_rolls_back (by simp [withWhenNotPaused, whenNotPaused_fail_of_paused h])

/-- `ExpectedPause`: a `#[when_paused]` flow aborts while unpaused and rolls back. -/
theorem withWhenPaused_unpaused_rollback {α β : Type}
    (body : α → EnvState → Result (β × EnvState)) {env : EnvState} (arg : α)
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok false) :
    runAtomic (fun e a => withWhenPaused (body a) e) env arg = (.fail .panic, env) :=
  runAtomic_fail_rolls_back (by simp [withWhenPaused, whenPaused_fail_of_unpaused h])

/-- The common controller shape `#[when_not_paused]` + `requireAuth caller`: when paused, the
flow aborts and rolls back regardless of the caller. -/
theorem whenNotPaused_then_requireAuth_paused_rollback {α β : Type}
    (caller : α → StellarAsset.Address) (body : α → EnvState → Result (β × EnvState))
    {env : EnvState} (arg : α)
    (h : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok true) :
    runAtomic (fun e a => do
        let e1 ← whenNotPaused e
        let e2 ← requireAuth e1 (caller a)
        body a e2) env arg = (.fail .panic, env) :=
  runAtomic_fail_rolls_back (by simp [whenNotPaused_fail_of_paused h])

/-- `#[when_not_paused]` composed with an owner-gated mutator (the `poolMutatorFlow` shape): when
the contract is not paused but the OZ owner guard rejects, the flow aborts and rolls back. -/
theorem whenNotPaused_requireAuth_owner_rollback {α β : Type}
    (body : α → EnvState → Result (β × EnvState)) {env : EnvState} (arg : α)
    {owner : StellarAsset.Address} {err : Ownable.Error}
    (hUnpaused : SorobanLean.OpenZeppelin.Pausable.paused env.ctx env.state = .ok false)
    (hOwner : SorobanLean.OpenZeppelin.Ownable.getOwner env.ctx env.state = .ok (some owner))
    (hFail : SorobanLean.OpenZeppelin.Ownable.enforceOwnerAuth env.ctx env.state = .error err) :
    runAtomic (fun e a => do
        let e0 ← whenNotPaused e
        let e1 ← requireAuth e0 owner
        body a e1) env arg = (.fail .panic, env) :=
  runAtomic_fail_rolls_back (by
    simp [whenNotPaused_of_unpaused hUnpaused, requireAuth_fail_of_enforceOwnerAuth hOwner hFail])

/-! ## Non-vacuity -/

/-- A store with no `Paused` entry lets a `#[when_not_paused]` flow run its body. -/
example {β : Type} (body : EnvState → Result (β × EnvState)) (env : EnvState)
    (absent : Storage.valueAt env.state.store
      (SorobanLean.OpenZeppelin.Pausable.pausedSlot env.ctx) = none) :
    withWhenNotPaused body env = body env := by
  simp [withWhenNotPaused, whenNotPaused_of_absent absent]

end SorobanLeanAeneas.OzGuards
