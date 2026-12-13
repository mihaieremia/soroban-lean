import SorobanLean.Host.AuthorizedCall

/-!
Protocol 30 account callbacks over the decoded ledger. Only this internal call
selects the reserved export. Dispatch.invoke continues to reject reserved names.
The registry must implement the installed executable, preserve the signed manager,
and balance delegation frames. Instance writes must be flushed before self entry.
On error the enclosing authorization discards all callback effects, including
failed diagnostics. Metering, VM admission and executable fidelity remain open.
-/
namespace SorobanLean.Host.AccountCallback

open LedgerState Dispatch
abbrev Pending := SignedAuthorization.State AuthEffects

def request (id : Auth.ContractId) (check : SignedAuthorization.Check) : Target :=
  ⟨id, "__check_auth", [.bytes check.payload, check.signature, .vector check.contexts]⟩

def frame (check : SignedAuthorization.Check) : Except HostError DelegatedAccountAuth.Frame := do
  let tracker ← match check.signers with
    | none => pure none
    | some signers => ((DelegatedAccountAuth.Tracker.ofSigners signers).mapError ofDelegatedAuthError).map some
  return ⟨.bytes check.payload, .vector check.contexts, tracker⟩

/-- Install the manager supplied by authorizeBeforeNonce, including its
borrowed tracker. A fresh copy of the pre-authorization manager would lose
the borrow and the selected match. -/
def start (source : SourceAccountAuth.State) (pending : Pending)
    (delegation : DelegatedAccountAuth.Frame) : State :=
  { auth := source, signedAuthorization := some (pending.withEffects ())
    store := pending.effects.store, classic := pending.effects.classic
    contractTtl := pending.effects.contractTtl, events := pending.effects.events
    delegatedAuth := delegation :: pending.effects.delegatedAuth }

def prepareCallback (registry : Registry) (ctx : Context) (s : State) (id : Auth.ContractId)
    (check : SignedAuthorization.Check) : Except HostError (Action RuntimeVal) := do
  checkReentry .selfAllowed s.activeFrames id
  let executable ← resolve ctx s id
  let some handler := registry executable "__check_auth" | throw .unsupportedValue
  return handler (ctx.forContract id) (request id check).args

/-- A callback must return void. Pop its temporary delegation scope and
propagate changes made to the signed manager and the ledger. -/
def finishCallback (pending : Pending) (result : Except HostError RuntimeVal × State) :
    Except HostError Pending :=
  match result with
  | (.error e, _) => .error e
  | (.ok .void, s) =>
    match s.signedAuthorization with
    | none => .error Auth.internalError
    | some manager => .ok (manager.withEffects
        ⟨s.store, s.classic, pending.effects.delegatedAuth, s.contractTtl, s.events⟩)
  | (.ok _, _) => .error HostError.unexpectedType

def custom (registry : Registry) (ctx : Context) (source : SourceAccountAuth.State)
    (pending : Pending) (id : Auth.ContractId) (check : SignedAuthorization.Check) :
    Except HostError Pending := do
  let delegation ← frame check
  let s := start source pending delegation
  let action ← prepareCallback registry ctx s id check
  finishCallback pending (enter s (request id check) action)

def authenticate (registry : Registry) (ctx : Context) (source : SourceAccountAuth.State) :
    AccountAuth := fun pending check =>
  match check.address with
  | .account _ => defaultAccountAuth ctx pending check
  | .contract id => custom registry ctx source pending id check

/-- This entry includes credential selection, payload construction, callback,
expiration and both nonce writes. Only successful authorization commits. -/
def authorize (registry : Registry) (ctx : Context) (s : State) (who : StrKey.Address)
    (args : Auth.Args RuntimeVal := .current) : Except HostError State :=
  authorizeAddress ctx s who args (some (authenticate registry ctx s.auth))

def atomic (registry : Registry) (ctx : Context) (s : State) (who : StrKey.Address)
    (args : Auth.Args RuntimeVal := .current) : Except HostError Unit × State :=
  runAtomic (fun before addr => (authorize registry ctx before addr args).map ((), ·)) s who

theorem atomic_error {registry ctx s who args err}
    (h : authorize registry ctx s who args = .error err) :
    atomic registry ctx s who args = (.error err, s) := by
  apply runAtomic_error
  simp [h, Except.map]

theorem atomic_ok {registry ctx s who args t}
    (h : authorize registry ctx s who args = .ok t) :
    atomic registry ctx s who args = (.ok (), t) := by
  apply runAtomic_ok
  simp [h, Except.map]

theorem custom_success {registry ctx source pending id check checked}
    (ok : custom registry ctx source pending id check = .ok checked) :
    checked.frames = pending.frames ∧
    checked.effects.delegatedAuth = pending.effects.delegatedAuth ∧
    ∃ tail, checked.effects.events = ⟨pending.effects.events.toList ++ tail⟩ := by
  obtain ⟨delegation, _, prepared⟩ := successfulBind ok
  obtain ⟨action, _, finished⟩ := successfulBind prepared
  have effects := enter_effects (start source pending delegation) (request id check) action
  cases h : enter (start source pending delegation) (request id check) action with
  | mk res s =>
    rw [h] at effects
    change finishCallback pending (enter (start source pending delegation)
      (request id check) action) = .ok checked at finished
    rw [h] at finished
    cases res with
    | error => contradiction
    | ok val =>
      cases val <;> try contradiction
      cases signed : s.signedAuthorization with
      | none => simp [finishCallback, signed] at finished
      | some manager =>
        simp only [finishCallback, signed, Except.ok.injEq] at finished
        subst checked
        have frames : s.activeFrames = pending.frames := effects.frames
        simp only [State.activeFrames, signed] at frames
        exact ⟨frames, rfl, effects.log⟩

theorem classic (registry : Registry) (ctx : Context) (source : SourceAccountAuth.State)
    (pending : Pending) (check : SignedAuthorization.Check) (id : BitVec 256)
    (account : check.address = .account id) :
    authenticate registry ctx source pending check = defaultAccountAuth ctx pending check := by
  simp [authenticate, account]

/-- A decidable version of the Dispatch.Action invariants. This test is a
model admission check. Failure means the action cannot be represented here. -/
def admitted (s t : State) : Prop :=
  t.activeFrames = s.activeFrames ∧
  t.events.toList.take s.events.size = s.events.toList

instance (s t : State) : Decidable (admitted s t) := by
  unfold admitted
  infer_instance

theorem admitted_iff (s t : State) : admitted s t ↔ Effects s t := by
  constructor
  · rintro ⟨frames, log⟩
    refine ⟨frames, t.events.toList.drop s.events.size, ?_⟩
    have same := List.take_append_drop s.events.size t.events.toList
    rw [log] at same
    rw [same]
  · rintro ⟨frames, tail, log⟩
    refine ⟨frames, ?_⟩
    rw [log, ← show s.events.toList.length = s.events.size by simp]
    simp

/-- Compose a smart-account check in a caller's Dispatch handler. Passing
the caller's callback registry explicitly keeps all calls well-founded.
For a handler that invokes another callback use a finite registry chain. -/
def requireAuth (registry : Registry) (ctx : Context) (who : StrKey.Address)
    (args : Auth.Args RuntimeVal := .current) : Action Unit where
  run s := match authorize registry ctx s who args with
    | .error e => (.error e, s)
    | .ok t => if admitted s t then (.ok (), t) else (.error .unsupportedValue, s)
  effects s := by
    cases authorize registry ctx s who args with
    | error => exact Effects.refl _
    | ok t =>
      simp only
      split
      · exact (admitted_iff s t).mp ‹_›
      · exact Effects.refl _

theorem requireAuth_ok_iff (registry : Registry) (ctx : Context) (who : StrKey.Address)
    (args : Auth.Args RuntimeVal) (s t : State) :
    (requireAuth registry ctx who args).run s = (.ok (), t) ↔
      authorize registry ctx s who args = .ok t ∧ Effects s t := by
  cases h : authorize registry ctx s who args with
  | error => simp [requireAuth, h]
  | ok next =>
    by_cases ok : admitted s next
    · simp [requireAuth, h, ok, ← admitted_iff]
      intro eq
      exact eq ▸ ok
    · simp [requireAuth, h, ok, ← admitted_iff]
      intro eq
      exact eq ▸ ok

theorem requireAuth_failed {registry ctx who args s err}
    (h : authorize registry ctx s who args = .error err) :
    (requireAuth registry ctx who args).run s = (.error err, s) := by
  simp [requireAuth, h]

end SorobanLean.Host.AccountCallback
#assert_module_standard_axioms
