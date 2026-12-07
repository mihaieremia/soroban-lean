import SorobanLean.Host.LedgerState

namespace SorobanLean.SDK.Address

open SorobanLean.Host

/-- Unified `Address::require_auth` for any `StrKey.Address` and `Auth.Args`. -/
def require_auth_address (ctx : LedgerState.Context) (state : LedgerState.State)
    (address : StrKey.Address) (args : Auth.Args RuntimeVal := .current)
    (authenticate : Option LedgerState.AccountAuth := none) : Except HostError LedgerState.State :=
  LedgerState.authorizeAddress ctx state address args authenticate

/-- Require authorization from an account address for the current frame.
Pass `ctx := some ctx` to enable signed-authorization & delegated-auth dispatch. -/
def require_auth (state : LedgerState.State) (account : SourceAccountAuth.Account)
    (ctx : Option LedgerState.Context := none) (authenticate : Option LedgerState.AccountAuth := none) :
    Except HostError LedgerState.State :=
  LedgerState.authorizeAddressOpt ctx state (.account account) .current authenticate

/-- Require authorization from an account address with explicit arguments. -/
def require_auth_for_args (state : LedgerState.State) (account : SourceAccountAuth.Account)
    (args : List RuntimeVal) (ctx : Option LedgerState.Context := none)
    (authenticate : Option LedgerState.AccountAuth := none) : Except HostError LedgerState.State :=
  LedgerState.authorizeAddressOpt ctx state (.account account) (.explicit args) authenticate

/-- Require authorization from a contract address for the current frame. -/
def require_auth_contract (state : LedgerState.State) (contract : Auth.ContractId)
    (ctx : Option LedgerState.Context := none) (authenticate : Option LedgerState.AccountAuth := none) :
    Except HostError LedgerState.State :=
  LedgerState.authorizeAddressOpt ctx state (.contract contract) .current authenticate

/-- Require authorization from a contract address with explicit arguments. -/
def require_auth_contract_for_args (state : LedgerState.State) (contract : Auth.ContractId)
    (args : List RuntimeVal) (ctx : Option LedgerState.Context := none)
    (authenticate : Option LedgerState.AccountAuth := none) : Except HostError LedgerState.State :=
  LedgerState.authorizeAddressOpt ctx state (.contract contract) (.explicit args) authenticate

/-- A successful source-account request (when `signedAuthorization = none`) spends a
fresh node from the first matching tracker while preserving all non-auth ledger state. -/
structure ConsumedFrame (before after : LedgerState.State)
    (account : SourceAccountAuth.Account) (args : Auth.Args RuntimeVal) : Prop where
  noSigned : before.signedAuthorization = none
  source : account = before.auth.source
  storeUnchanged : after.store = before.store
  eventsUnchanged : after.events = before.events
  spent : ∃ invocation parents earlier tracker later path,
    before.auth.frames.head? = some invocation ∧
    before.auth.trackers = earlier ++ tracker :: later ∧
    tracker.frames = ⟨invocation, none⟩ :: parents ∧
    Auth.Selected tracker.root tracker.consumed (Auth.nearestMatched parents)
      (SourceAccountAuth.allowNewRoot before.auth.trackers) (invocation.withArgs args) path ∧
    (∀ prior ∈ earlier,
      prior.extendMatch (SourceAccountAuth.allowNewRoot before.auth.trackers) args = none) ∧
    after.auth = { before.auth with trackers := earlier ++
      { tracker with
        consumed := path :: tracker.consumed
        frames := ⟨invocation, some path⟩ :: parents } :: later }

private theorem authorize_consumes {before after : LedgerState.State}
    {account : SourceAccountAuth.Account} {args : Auth.Args RuntimeVal}
    {ctx : Option LedgerState.Context} {authFn : Option LedgerState.AccountAuth}
    (noSigned : before.signedAuthorization = none)
    (aligned : SourceAccountAuth.Aligned before.auth)
    (success : LedgerState.authorizeAddressOpt ctx before (.account account) args authFn = .ok after) :
    ConsumedFrame before after account args := by
  have hSrc : ((SourceAccountAuth.authorize before.auth account args).mapError
      LedgerState.ofAuthError).map (fun auth => { before with auth }) = .ok after := by
    cases ctx <;> simpa [LedgerState.authorizeAddressOpt, LedgerState.authorizeAddress, noSigned] using success
  cases authorized : SourceAccountAuth.authorize before.auth account args with
  | error => simp [authorized, Except.map, Except.mapError] at hSrc
  | ok auth =>
    simp [authorized, Except.map, Except.mapError] at hSrc; subst after
    obtain ⟨source, earlier, tracker, later, path, _, old, rfl, matched, skipped⟩ :=
      SourceAccountAuth.authorize_consumes_first authorized
    obtain ⟨invocation, parents, frames, selected, rfl⟩ := tracker.extendMatch_success matched
    have current := aligned tracker (by simp [old]); rw [frames] at current
    exact ⟨noSigned, source, rfl, rfl, invocation, parents, earlier, tracker, later, path,
      by rw [← current]; rfl, old, frames, selected, skipped, rfl⟩

theorem require_auth_consumes_current_frame {before after : LedgerState.State}
    {account : SourceAccountAuth.Account} {ctx : Option LedgerState.Context}
    {authFn : Option LedgerState.AccountAuth}
    (noSigned : before.signedAuthorization = none)
    (aligned : SourceAccountAuth.Aligned before.auth)
    (success : require_auth before account ctx authFn = .ok after) :
    ConsumedFrame before after account .current :=
  authorize_consumes noSigned aligned success

theorem require_auth_for_args_consumes_projected_frame {before after : LedgerState.State}
    {account : SourceAccountAuth.Account} {values : List RuntimeVal}
    {ctx : Option LedgerState.Context} {authFn : Option LedgerState.AccountAuth}
    (noSigned : before.signedAuthorization = none)
    (aligned : SourceAccountAuth.Aligned before.auth)
    (success : require_auth_for_args before account values ctx authFn = .ok after) :
    ConsumedFrame before after account (.explicit values) :=
  authorize_consumes noSigned aligned success

theorem require_auth_wrong_source {state : LedgerState.State} {account : SourceAccountAuth.Account}
    (ctx : Option LedgerState.Context := none)
    (noSigned : state.signedAuthorization = none)
    (nonempty : state.auth.frames ≠ []) (wrong : account ≠ state.auth.source) :
    require_auth state account ctx = .error (.hostError 9 6) :=
  LedgerState.authorizeAddressOpt_source_wrong_account ctx state account .current noSigned nonempty wrong

theorem require_auth_for_args_single_grant
    (state : LedgerState.State) (source account : SourceAccountAuth.Account)
    (invocation : Auth.Invocation RuntimeVal) (grant : Auth.Tree RuntimeVal)
    (values : List RuntimeVal) (ctx : Option LedgerState.Context := none)
    (noSigned : state.signedAuthorization = none)
    (started : state.auth = SourceAccountAuth.State.start source invocation [grant]) :
    require_auth_for_args state account values ctx =
      if account = source ∧ grant.invocation = { invocation with args := values } then
        .ok { state with auth := ⟨source, [invocation], [⟨grant, [[]], [⟨invocation, some []⟩]⟩], []⟩ }
      else .error (.hostError 9 6) := by
  unfold require_auth_for_args LedgerState.authorizeAddressOpt
  cases ctx <;>
    · simp only [noSigned, started, SourceAccountAuth.authorize_single_grant, Auth.Invocation.withArgs]
      split <;> simp [*, Except.map, Except.mapError, LedgerState.ofAuthError]

theorem require_auth_preserves_non_nonce_slots {state next : LedgerState.State}
    {account : SourceAccountAuth.Account} {ctx : Option LedgerState.Context}
    (ok : require_auth state account ctx none = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (nonNonce : ∀ key, slot ≠ LedgerState.nonceSlot key) :
    next.store slot = state.store slot :=
  LedgerState.authorizeAddressOpt_preserves_non_nonce_slots ok slot nonNonce

theorem require_auth_address_failed_rolls_back
    (ctx : LedgerState.Context) (state : LedgerState.State)
    (addr : StrKey.Address) (args : Auth.Args RuntimeVal)
    (authenticate : Option LedgerState.AccountAuth) (err : HostError)
    (failed : require_auth_address ctx state addr args authenticate = .error err) :
    let invoke : LedgerState.State → StrKey.Address × Auth.Args RuntimeVal →
        Except HostError (Unit × LedgerState.State) :=
      fun s req => (require_auth_address ctx s req.1 req.2 authenticate).map ((), ·)
    LedgerState.runAtomic invoke state (addr, args) = (.error err, state) ∧
      (LedgerState.runAtomic invoke state (addr, args)).2.store = state.store ∧
      (LedgerState.runAtomic invoke state (addr, args)).2.signedAuthorization =
        state.signedAuthorization :=
  LedgerState.authorizeAddress_failed_rolls_back_nonce_and_store ctx state addr args authenticate err failed

end SorobanLean.SDK.Address
