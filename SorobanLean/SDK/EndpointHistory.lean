import SorobanLean.SDK.TypedInvocation
import SorobanLean.SDK.WriteRead

/-! Heterogeneous histories of decoded SDK actions. Each step runs a new
transaction. The continuation sees its exact result, including errors.
Nested calls run inside their parent and do not start a fresh transaction.
No implicit ledger advance, external dispatch resolution or VM metering. -/
namespace SorobanLean.SDK.EndpointHistory
open SorobanLean.Host Host.LedgerState Invocation

variable {Req : Type} {Out : Req → Type} {σ α : Type}

abbrev Result (Out : Req → Type) (r : Req) := Except HostError (Out r)
abbrev Receipt (Out : Req → Type) := Σ r, Result Out r
abbrev Dispatch (Out : Req → Type) := (r : Req) → Action (Out r)
abbrev Step (Out : Req → Type) (σ : Type) := (r : Req) → σ → Result Out r × σ

/-- An endpoint tag includes its arguments. The return type may differ per
tag, so a successful read can supply the next transaction's write payload. -/
inductive Script (Out : Req → Type) where
  | done
  | send (r : Req) (next : Result Out r → Script Out)

def Script.append : Script Out → Script Out → Script Out
  | .done, tail => tail
  | .send r next, tail => .send r fun result => (next result).append tail

def run (step : Step Out σ) : Script Out → σ → List (Receipt Out) × σ
  | .done, s => ([], s)
  | .send r next, s =>
    let (result, t) := step r s
    let (tail, u) := run step (next result) t
    (⟨r, result⟩ :: tail, u)

def transact (body : Dispatch Out) : Step Out State := fun r s => runTx (body r) s

theorem append (step : Step Out σ) (xs ys : Script Out) (s : σ) :
    run step (xs.append ys) s =
      let (left, t) := run step xs s
      let (right, u) := run step ys t
      (left ++ right, u) := by
  induction xs generalizing s with
  | done => simp [Script.append, run]
  | send r next ih => simp only [Script.append, run, ih, List.cons_append]

/-- Every step is checked against the actual pre-state, typed return or
error, and post-state, including failed attempts followed by retries. -/
inductive Checked (spec : (r : Req) → State → Result Out r → State → Prop) :
    State → List (Receipt Out) → State → Prop where
  | done (s) : Checked spec s [] s
  | cons {r s result t tail u} :
      spec r s result t → Checked spec t tail u → Checked spec s (⟨r, result⟩ :: tail) u

/-- Check success on the unwrapped endpoint body and failure against its
exact rollback state. In particular failure does not erase diagnostic events. -/
theorem verify (body : Dispatch Out) (invariant : State → Prop)
    (spec : (r : Req) → State → Result Out r → State → Prop)
    (success : ∀ r s v t, invariant s → (body r).run s = (.ok v, t) →
      invariant t ∧ spec r s (.ok v) t)
    (failure : ∀ r s e t, invariant s → (body r).run s = (.error e, t) →
      invariant (rollbackChild s t) ∧ spec r s (.error e) (rollbackChild s t))
    (xs : Script Out) (s : State) (initial : invariant s) :
    let (log, last) := run (transact body) xs s
    invariant last ∧ Checked spec s log last := by
  induction xs generalizing s with
  | done => exact ⟨initial, .done s⟩
  | send r next ih =>
    simp only [run, transact, runTx]
    cases h : (body r).run s with
    | mk result t =>
      cases result with
      | ok v =>
        obtain ⟨preserved, checked⟩ := success r s v t initial h
        obtain ⟨last, tail⟩ := ih (.ok v) t preserved
        exact ⟨last, .cons checked tail⟩
      | error e =>
        obtain ⟨preserved, checked⟩ := failure r s e t initial h
        obtain ⟨last, tail⟩ := ih (.error e) _ preserved
        exact ⟨last, .cons checked tail⟩

/-- Reference execution selects its own branches. One-step correspondence
forces equality of the complete request/result log, including error codes. -/
theorem simulate (body : Dispatch Out) (reference : Step Out σ) (rel : State → σ → Prop)
    (one : ∀ r s m, rel s m →
      (runTx (body r) s).1 = (reference r m).1 ∧
      rel (runTx (body r) s).2 (reference r m).2)
    (xs : Script Out) (s : State) (m : σ) (initial : rel s m) :
    (run (transact body) xs s).1 = (run reference xs m).1 ∧
    rel (run (transact body) xs s).2 (run reference xs m).2 := by
  induction xs generalizing s m with
  | done => exact ⟨rfl, initial⟩
  | send r next ih =>
    obtain ⟨same, linked⟩ := one r s m initial
    have tail := ih (reference r m).1 _ _ linked
    simp only [run, transact, same]
    exact ⟨congrArg (List.cons _) tail.1, tail.2⟩

/-- Storage-only policies have no rollback side condition. -/
theorem cell_policy (body : Dispatch Out) (cell : TypedStorage.Cell κ ν)
    (policy : Except HostError (Option ν) → Prop)
    (commit : ∀ r s v t, policy (cell.read s) → (body r).run s = (.ok v, t) →
      policy (cell.read t))
    (xs : Script Out) (s : State) (initial : policy (cell.read s)) :
    policy (cell.read (run (transact body) xs s).2) := by
  refine (verify body (fun t => policy (cell.read t)) (fun _ _ _ _ => True)
    (fun r a v b p h => ⟨commit r a v b p h, trivial⟩) ?_ xs s initial).1
  intro r a e b p h
  have failed : runTx (body r) a = (.error e, rollbackChild a b) := by rw [runTx, h]
  exact ⟨by rw [TypedStorage.read_after_failure cell failed]; exact p, trivial⟩

/-- Continue with a child's returned value, but roll the whole caller back
to its original savepoint if any later part of the caller fails. -/
def finish (save : State) : Except HostError α × State → Except HostError α × State
  | (.ok x, t) => (.ok x, t)
  | (.error e, t) => (.error e, rollbackChild save t)

variable {s t : State} {e : HostError} {β : Type}

theorem bind_success {child : Action β} {v : β} (resume : β → Action α)
    (ok : child.run s = (.ok v, t)) :
    runTx (child >>= resume) s = finish s ((resume v).run t) := by
  have action : (child >>= resume).run s = (resume v).run t := by
    rw [ExceptT.run_bind]
    change StateT.run _ s = _
    rw [StateT.run_bind]
    simp only [StateT.run, ok, Bind.bind]
  rw [runTx, action]
  cases (resume v).run t with
  | mk r u => cases r <;> rfl

theorem bind_failure {child : Action β} (resume : β → Action α)
    (bad : child.run s = (.error e, t)) :
    runTx (child >>= resume) s = (.error e, rollbackChild s t) := by
  have action : (child >>= resume).run s = (.error e, t) := by
    rw [ExceptT.run_bind]
    change StateT.run _ s = _
    rw [StateT.run_bind]
    simp only [StateT.run, bad, Bind.bind]
    rfl
  rw [runTx, action]

open TypedInvocation
variable {ctx : Context} {target : Auth.Invocation RuntimeVal}
    {body : Context → Action RuntimeVal} {raw : RuntimeVal}
    {δ ε : Type} (decode : RuntimeVal → Except δ β)
    (error : ScError → Except InvokeError ε) (panic : HostError)

/-- Strict child success hands control to the parent after popping the child
frame. The child's saved storage is visible to the continuation. -/
theorem strict_resume (resume : β → Action α) {v : β}
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (child : (framed body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.ok raw, t))
    (decoded : decode raw = .ok v) :
    runTx (invoke_contract ctx target body decode panic >>= resume) s =
      finish s ((resume v).run (popAuthFrame t)) := by
  apply bind_success
  rw [strict_success decode panic (invoke_success allowed child), decoded]
  rfl

/-- Failed conversion in a strict call aborts before the continuation.
The parent restores its original storage, including writes by the child. -/
theorem strict_bad_result (resume : β → Action α) {cause : δ}
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (child : (framed body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.ok raw, t))
    (bad : decode raw = .error cause) :
    runTx (invoke_contract ctx target body decode panic >>= resume) s =
      (.error panic, rollbackChild s (popAuthFrame t)) := by
  apply bind_failure
  rw [strict_success decode panic (invoke_success allowed child), bad]
  rfl

/-- Recoverable child failure is a typed value for the parent. The child
rolls back first and the parent can still commit a compensating action. -/
theorem recovered_resume (resume : TryResult β δ ε → Action α) {code : ScError}
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (child : (framed body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.error e, t))
    (recovers : e.recoveryCode = some code) :
    runTx (try_invoke_contract ctx target body decode error >>= resume) s =
      finish s ((resume (.error (error code))).run (rollbackChild s t)) := by
  apply bind_success
  have rolled : (tryInvoke ctx target (framed body)).run s =
      (.ok (.error code), rollbackChild s t) := by
    change tryCall _ _ _ _ _ = _
    simp only [tryCall, call, allowed, child, recovers]
  unfold ExceptT.run at rolled
  simp only [ExceptT.run, try_invoke_contract, rolled, Except.map, convert]

/-- Fatal errors bypass the parent's continuation even for try-invocation. -/
theorem fatal_abort (resume : TryResult β δ ε → Action α)
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (child : (body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.error e, t))
    (fatal : e.recoveryCode = none) :
    runTx (try_invoke_contract ctx target body decode error >>= resume) s =
      (.error e, rollbackChild s (rollbackChild s t)) :=
  bind_failure resume (nonrecoverable decode error allowed child fatal)

end SorobanLean.SDK.EndpointHistory
#assert_module_standard_axioms
