import SorobanLean.Host.GuestAuth

namespace SorobanLean.SDK.Address

open SorobanLean.Host
open SorobanLean.Wasm

/-!
Models the authorization wrappers in `soroban-sdk` 29.0.1, `src/address.rs` and
`src/env.rs`. The SDK passes address and vector object handles to the host,
discards the successful void result, and traps on host failure.

The wrappers below use the guest host model. The authorization theorems
apply to its source-account path with decoded handles and aligned trackers.
-/

private def discardVoid (reply : VM.HostReply GuestAuth.State) :
    Except Trap GuestAuth.State :=
  reply.result.map fun _ => reply.state

def require_auth (state : GuestAuth.State) (memory : Option MemoryState)
    (address : GuestAuth.Word) : Except Trap GuestAuth.State :=
  discardVoid (GuestAuth.invoke ⟨"a", "0", 0⟩ #[.i64 address] memory state)

def require_auth_for_args (state : GuestAuth.State) (memory : Option MemoryState)
    (address args : GuestAuth.Word) : Except Trap GuestAuth.State :=
  discardVoid (GuestAuth.invoke ⟨"a", "_", 0⟩ #[.i64 address, .i64 args] memory state)

def sourceAccountResult (state : GuestAuth.State)
    (account : SourceAccountAuth.Account) (args : Auth.Args RuntimeVal) :
    Except Trap GuestAuth.State :=
  (SourceAccountAuth.authorize state.auth account args |>.mapError GuestAuth.authTrap
    |>.map (fun auth => { state with auth }))

theorem require_auth_source_account {state : GuestAuth.State} {memory : Option MemoryState}
    {address : GuestAuth.Word} {account : SourceAccountAuth.Account}
    (decoded : GuestObjects.readAccount state.objects address = .ok account) :
    require_auth state memory address = sourceAccountResult state account .current := by
  unfold require_auth
  rw [GuestAuth.require_auth_wire _ _ _ _ decoded]
  cases result : SourceAccountAuth.authorize state.auth account .current <;>
    simp [discardVoid, sourceAccountResult, result, Except.map, Except.mapError]

theorem require_auth_for_args_source_account
    {state : GuestAuth.State} {memory : Option MemoryState}
    {address args : GuestAuth.Word} {account : SourceAccountAuth.Account} {values : List RuntimeVal}
    (accountDecoded : GuestObjects.readAccount state.objects address = .ok account)
    (argsDecoded : GuestObjects.readVector state.objects args = .ok values) :
    require_auth_for_args state memory address args =
      sourceAccountResult state account (.explicit values) := by
  unfold require_auth_for_args
  rw [GuestAuth.require_auth_for_args_wire _ _ _ _ _ _ accountDecoded argsDecoded]
  cases result : SourceAccountAuth.authorize state.auth account (.explicit values) <;>
    simp [discardVoid, sourceAccountResult, result, Except.map, Except.mapError]

/-- A successful source-account request spends a fresh node from the
    first matching tracker. The selected path must respect its current
    matched ancestor. The SDK call retains the original invocation and
    substitutes explicit arguments only in the authorization request. -/
structure ConsumedFrame (before after : GuestAuth.State)
    (account : SourceAccountAuth.Account) (args : Auth.Args RuntimeVal) : Prop where
  source : account = before.auth.source
  spent : ∃ invocation parents earlier tracker later path,
    before.auth.frames.head? = some invocation ∧
    before.auth.trackers = earlier ++ tracker :: later ∧
    tracker.frames = ⟨invocation, none⟩ :: parents ∧
    Auth.Selected tracker.root tracker.consumed (Auth.nearestMatched parents)
      (SourceAccountAuth.allowNewRoot before.auth.trackers) (invocation.withArgs args) path ∧
    (∀ prior ∈ earlier,
      prior.extendMatch (SourceAccountAuth.allowNewRoot before.auth.trackers) args = none) ∧
    after = { before with auth := { before.auth with trackers := earlier ++
      { tracker with
        consumed := path :: tracker.consumed
        frames := ⟨invocation, some path⟩ :: parents } :: later } }

private theorem sourceAccountResult_consumes {before after : GuestAuth.State}
    {account : SourceAccountAuth.Account} {args : Auth.Args RuntimeVal}
    (aligned : SourceAccountAuth.Aligned before.auth)
    (success : sourceAccountResult before account args = .ok after) :
    ConsumedFrame before after account args := by
  cases authorized : SourceAccountAuth.authorize before.auth account args with
  | error => simp [sourceAccountResult, authorized, Except.map, Except.mapError] at success
  | ok auth =>
    simp [sourceAccountResult, authorized, Except.map, Except.mapError] at success
    subst after
    obtain ⟨source, earlier, tracker, later, path, next, old, rfl, matched, skipped⟩ :=
      SourceAccountAuth.authorize_consumes_first authorized
    obtain ⟨invocation, parents, frames, selected, rfl⟩ := tracker.extendMatch_success matched
    have member : tracker ∈ before.auth.trackers := by simp [old]
    have current := aligned tracker member
    rw [frames] at current
    refine ⟨source, invocation, parents, earlier, tracker, later, path, ?_,
      old, frames, selected, skipped, rfl⟩
    rw [← current]
    rfl

theorem require_auth_consumes_current_frame {before after : GuestAuth.State}
    {memory : Option MemoryState} {address : GuestAuth.Word} {account : SourceAccountAuth.Account}
    (aligned : SourceAccountAuth.Aligned before.auth)
    (decoded : GuestObjects.readAccount before.objects address = .ok account)
    (success : require_auth before memory address = .ok after) :
    ConsumedFrame before after account .current :=
  sourceAccountResult_consumes aligned ((require_auth_source_account decoded).symm.trans success)

theorem require_auth_for_args_consumes_projected_frame {before after : GuestAuth.State}
    {memory : Option MemoryState} {address args : GuestAuth.Word}
    {account : SourceAccountAuth.Account} {values : List RuntimeVal}
    (aligned : SourceAccountAuth.Aligned before.auth)
    (accountDecoded : GuestObjects.readAccount before.objects address = .ok account)
    (argsDecoded : GuestObjects.readVector before.objects args = .ok values)
    (success : require_auth_for_args before memory address args = .ok after) :
    ConsumedFrame before after account (.explicit values) :=
  sourceAccountResult_consumes aligned
    ((require_auth_for_args_source_account accountDecoded argsDecoded).symm.trans success)

/-- At a root with one grant, the explicit argument vector supplies the entire
    request argument list. The grant's contract and function still come from the
    invocation. -/
theorem require_auth_for_args_single_grant
    (objects : GuestObjects.Table) (memory : Option MemoryState)
    (source account : SourceAccountAuth.Account) (invocation : Auth.Invocation RuntimeVal)
    (grant : Auth.Tree RuntimeVal) (address args : GuestAuth.Word) (values : List RuntimeVal)
    (accountDecoded : GuestObjects.readAccount objects address = .ok account)
    (argsDecoded : GuestObjects.readVector objects args = .ok values) :
    require_auth_for_args ⟨SourceAccountAuth.State.start source invocation [grant], objects⟩
        memory address args =
      if account = source ∧ grant.invocation = { invocation with args := values } then
        .ok ⟨⟨source, [invocation], [⟨grant, [[]], [⟨invocation, some []⟩]⟩], []⟩, objects⟩
      else .error (GuestAuth.authTrap .invalidAction) := by
  rw [require_auth_for_args_source_account accountDecoded argsDecoded]
  simp only [sourceAccountResult, SourceAccountAuth.authorize_single_grant, Auth.Invocation.withArgs]
  split <;> simp [*, Except.map, Except.mapError]

end SorobanLean.SDK.Address
