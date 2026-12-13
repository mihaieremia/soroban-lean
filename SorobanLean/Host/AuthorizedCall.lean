import SorobanLean.Host.Dispatch

/-!
Authorization inside a decoded Dispatch action. The checks run in the target
frame, so explicit arguments, consuming a tracker and spending a nonce have
the same savepoint as the rest of the callee. The default authenticator
handles classic accounts. Contract account callbacks, credential decoding,
metering and correspondence between registry handlers and Wasm remain open.
-/
namespace SorobanLean.Host.AuthorizedCall

open LedgerState Dispatch

/-- Authorization can update nonce slots and authorization trackers, but it
cannot change the current invocation or publish an event. -/
def requireAuth (ctx : Context) (who : StrKey.Address)
    (args : Auth.Args RuntimeVal := .current) : Action Unit where
  run s := match authorizeAddress ctx s who args with
    | .error e => (.error e, s)
    | .ok next => (.ok (), next)
  effects s := by
    cases h : authorizeAddress ctx s who args with
    | error => exact Effects.refl _
    | ok t =>
      exact ⟨authorizeAddress_preserves_frames h, [],
        by simp [authorizeAddress_preserves_events h]⟩

/-- Register already decoded invoker grants on the active authorization
manager. Dispatch pushes and expires the resulting trackers on child calls. -/
def grant (trees : List (Auth.Tree RuntimeVal)) : Action Unit where
  run s := match s.signedAuthorization with
    | none => match s.auth.addInvokerGrants trees with
      | .error e => (.error (ofAuthError e), s)
      | .ok next => (.ok (), {s with auth := next})
    | some sa => match sa.addInvokerGrants trees with
      | .error e => (.error e, s)
      | .ok next => (.ok (), {s with signedAuthorization := some next})
  effects s := by
    cases h : s.signedAuthorization with
    | none =>
      unfold SourceAccountAuth.State.addInvokerGrants
      cases InvokerAuth.addGrants s.auth.frames s.auth.invokerTrackers trees with
      | none => exact Effects.refl _
      | some ts => exact ⟨by simp [State.activeFrames, h], [], by simp⟩
    | some sa =>
      simp only [SignedAuthorization.State.addInvokerGrants]
      cases InvokerAuth.addGrants sa.frames sa.invokerTrackers trees with
      | none => exact Effects.refl _
      | some ts => exact ⟨by simp [State.activeFrames, h, Option.elim], [], by simp [Option.elim]⟩

def guarded (ctx : Context) (who : StrKey.Address) (args : Auth.Args RuntimeVal)
    (body : Action RuntimeVal) : Action RuntimeVal :=
  (requireAuth ctx who args).bind fun _ => body

/-- The guarded call admits precisely the same successful results as running
the continuation from the authorized state. This includes nested invocations. -/
theorem enter_success_iff (ctx : Context) (who : StrKey.Address) (args : Auth.Args RuntimeVal)
    (s after : State) (target : Target) (body : Action RuntimeVal) (value : RuntimeVal) :
    enter s target (guarded (ctx.forContract target.contract) who args body) = (.ok value, after) ↔
    ∃ checked, authorizeAddress (ctx.forContract target.contract) (pushAuthFrame target s)
        who args = .ok checked ∧
      exitResult (body.run checked).1 = .ok value ∧ after = popAuthFrame (body.run checked).2 := by
  cases h : authorizeAddress (ctx.forContract target.contract) (pushAuthFrame target s) who args with
  | error e => simp [enter, guarded, Action.bind, requireAuth, h, exitResult, finish]
  | ok checked =>
    simp only [enter, guarded, Action.bind, requireAuth, h, Except.ok.injEq, exists_eq_left']
    cases exitResult (body.run checked).1 <;> simp [finish, eq_comm]

theorem denied (ctx : Context) (who : StrKey.Address) (args : Auth.Args RuntimeVal)
    (s : State) (target : Target) (body : Action RuntimeVal) (err : HostError)
    (h : authorizeAddress (ctx.forContract target.contract) (pushAuthFrame target s)
      who args = .error err) :
    enter s target (guarded (ctx.forContract target.contract) who args body) =
      (.error err, rollbackChild s (pushAuthFrame target s)) := by
  simp [enter, guarded, Action.bind, requireAuth, h, exitResult, finish]

/-- At the public call boundary a rejected guard rolls back all ledger and
committed event effects. The normal failed-child expiry of pending grants applies. -/
theorem invoke_denied (registry : Registry) (ctx : Context) (who : StrKey.Address)
    (args : Auth.Args RuntimeVal) (s : State) (target : Target) (body : Action RuntimeVal)
    (err : HostError)
    (resolved : prepare registry ctx s target =
      .ok (guarded (ctx.forContract target.contract) who args body))
    (h : authorizeAddress (ctx.forContract target.contract) (pushAuthFrame target s)
      who args = .error err) :
    ((invoke registry ctx target).run s).1 = .error err ∧
      Rollback s ((invoke registry ctx target).run s).2 := by
  simp only [invoke, resolved, denied ctx who args s target body err h]
  exact ⟨True.intro, rollback_of_append s _ [] (by simp [pushAuthFrame])⟩

/-- In source-account mode the direct invoker requires no extra grant.
This equality includes failed bodies as well as successful ones. -/
theorem direct_parent (ctx : Context) (s : State) (parent child : Target)
    (rest : List Target) (body : Action RuntimeVal) (unsigned : s.signedAuthorization = none)
    (active : s.auth.frames = parent :: rest) (contract : parent.isContractCall = true) :
    enter s child (guarded (ctx.forContract child.contract) (.contract parent.contract)
      .current body) = enter s child body := by
  simp only [enter, guarded, Action.bind, requireAuth,
    authorize_direct_parent ctx s parent child rest unsigned active contract]

end SorobanLean.Host.AuthorizedCall
#assert_module_standard_axioms
