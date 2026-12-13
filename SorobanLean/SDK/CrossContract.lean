import SorobanLean.Host.Dispatch
import SorobanLean.SDK.TypedInvocation

/-!
Typed SDK calls through the decoded host dispatcher. Each invocation resolves
the installed executable and export anew. The registry supplies handlers with
a proof of frame balance and append-only event logging. It must describe the
installed contracts. Theorems here do not identify their Wasm bytes with the
handlers, charge VM costs, or prove that a supplied decoder implements a
particular Rust conversion. This model assumes restored ledger state.
-/

namespace SorobanLean.SDK.CrossContract
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.Host.Dispatch
open SorobanLean.SDK.TypedInvocation

variable {α β δ ε : Type}

/-- Strict decoding happens after child success, in the caller's frame. -/
def strict (registry : Registry) (ctx : Context) (target : Target)
    (decode : RuntimeVal → Except δ α) (panic : HostError) : Action α where
  run s := let (rv, t) := (invoke registry ctx target).run s
           (rv.bind (fun v => (decode v).mapError (fun _ => panic)), t)
  effects := (invoke registry ctx target).effects

/-- Try decoding returns a separate caller-side result. An unsupported
registry lookup remains a host error rather than a catchable contract error. -/
def attempt (registry : Registry) (ctx : Context) (target : Target)
    (decode : RuntimeVal → Except δ α) (error : ScError → Except InvokeError ε) :
    Action (TryResult α δ ε) where
  run s := let (rv, t) := (tryInvoke registry ctx target).run s
           (rv.map (convert decode error), t)
  effects := (tryInvoke registry ctx target).effects

variable {registry : Registry} {ctx : Context} {target : Target} {s t : State}
    {body : Action RuntimeVal} {err : HostError} {v : RuntimeVal}
    (decode : RuntimeVal → Except δ α) (panic : HostError)
    (error : ScError → Except InvokeError ε)

theorem prepared_reentry (ready : prepare registry ctx s target = .ok body) :
    checkReentry .prohibited s.activeFrames target.contract = .ok () := by
  unfold prepare at ready
  obtain ⟨_, _, ready⟩ := successfulBind ready
  split at ready
  · cases ready
  obtain ⟨_, ok, _⟩ := successfulBind ready
  exact ok

theorem normalized (r : Except HostError RuntimeVal) : exitResult r = normalize r := by
  cases r with
  | error => rfl
  | ok x => cases x <;> rfl

/-- The selected handler already contains the resolved callee context and
arguments. Dispatch and the SDK must agree on every child outcome. -/
theorem prepared_call (ready : prepare registry ctx s target = .ok body) :
    (invoke registry ctx target).run s =
      (Invocation.invoke ctx target (framed (fun _ => body.toLedger))).run s := by
  simp only [invoke, ready, enter_eq_call s target body (prepared_reentry ready)]
  simp only [Invocation.invoke, ExceptT.run, Action.toLedger, normalized]
  rfl

theorem strict_agrees (ready : prepare registry ctx s target = .ok body) :
    (strict registry ctx target decode panic).run s =
      (invoke_contract ctx target (fun _ => body.toLedger) decode panic).run s := by
  simp only [strict, prepared_call ready]
  rfl

theorem prepared_try (ready : prepare registry ctx s target = .ok body) :
    (tryInvoke registry ctx target).run s =
      (Invocation.tryInvoke ctx target (framed (fun _ => body.toLedger))).run s := by
  simp only [tryInvoke, prepared_call ready, Invocation.tryInvoke, Invocation.invoke,
    ExceptT.run, tryCall]
  generalize LedgerState.call _ _ _ _ _ _ = out
  rcases out with ⟨r, t⟩
  cases r with
  | ok => rfl
  | error e => cases eq : e.recoveryCode <;> simp [recover, eq]

theorem attempt_agrees (ready : prepare registry ctx s target = .ok body) :
    (attempt registry ctx target decode error).run s =
      (try_invoke_contract ctx target (fun _ => body.toLedger) decode error).run s := by
  simp only [attempt, prepared_try ready]
  rfl

theorem unsupported (missing : prepare registry ctx s target = .error .unsupportedValue) :
    (strict registry ctx target decode panic).run s = (.error .unsupportedValue, s) ∧
    (attempt registry ctx target decode error).run s = (.error .unsupportedValue, s) := by
  simp only [strict, attempt, tryInvoke, invoke, missing]
  exact ⟨rfl, rfl⟩

theorem ordinary_return (ok : (invoke registry ctx target).run s = (.ok v, t)) :
    ∀ sc, v ≠ .error sc := by
  intro sc eq
  subst v
  simp only [invoke] at ok
  split at ok
  · cases ok
  · simp only [enter, finish] at ok
    split at ok
    · rename_i h
      cases ok
      exact exitResult_ne_error _ sc h
    · cases ok

theorem child_success (ok : (invoke registry ctx target).run s = (.ok v, t)) :
    (strict registry ctx target decode panic).run s =
      ((decode v).mapError (fun _ => panic), t) ∧
    (attempt registry ctx target decode error).run s = (.ok (.ok (decode v)), t) := by
  simp only [strict, attempt, tryInvoke, ok]
  refine ⟨rfl, ?_⟩
  have ordinary := ordinary_return ok
  cases v <;> first | rfl | exact False.elim (ordinary _ rfl)

theorem child_failure (failed : (invoke registry ctx target).run s = (.error err, t)) :
    (strict registry ctx target decode panic).run s = (.error err, t) ∧
    (attempt registry ctx target decode error).run s =
      ((match err.recoveryCode with
        | some code => .ok (.error (error code))
        | none => .error err), t) ∧
    (t = s ∨ Rollback s t) := by
  refine ⟨?_, ?_, invoke_failure failed⟩
  · simp only [strict, failed]; rfl
  · simp only [attempt, tryInvoke, failed, recover]
    cases err.recoveryCode <;> rfl

/-- The caller can compose any finite tree of certified actions. Failure at
the outer transaction boundary restores ledger entries and excludes all
descendant events from the committed log, even after successful children.
No event-prefix premise needs to be supplied by the caller. -/
theorem failed_transaction (program : Action α)
    (failed : program.run s = (.error err, t)) :
    runTx program.toLedger s = (.error err, rollbackChild s t) ∧
    Rollback s (rollbackChild s t) := by
  obtain ⟨tail, h⟩ := (program.effects s).log
  rw [failed] at h
  exact ⟨by simp [runTx, Action.toLedger, ExceptT.run, failed], rollback_of_append s t tail h⟩

theorem failed_continuation (child : Action α) (resume : α → Action β) {value : α} {u : State}
    (ok : child.run s = (.ok value, t))
    (failed : (resume value).run t = (.error err, u)) :
    runTx (child.bind resume).toLedger s = (.error err, rollbackChild s u) ∧
    Rollback s (rollbackChild s u) := by
  apply failed_transaction
  simp only [Action.bind, ok, failed]

/-- A mismatched return type has two consequences. In a strict transaction
the child effects are undone. In a try transaction the caller receives a
conversion error with the child's state still visible. -/
theorem conversion_failure {cause : δ}
    (ok : (invoke registry ctx target).run s = (.ok v, t))
    (wrong : decode v = .error cause) :
    (runTx (strict registry ctx target decode panic).toLedger s =
      (.error panic, rollbackChild s t) ∧ Rollback s (rollbackChild s t)) ∧
    runTx (attempt registry ctx target decode error).toLedger s =
      (.ok (.ok (.error cause)), t) := by
  obtain ⟨hs, ha⟩ := child_success decode panic error ok
  rw [wrong] at hs ha
  exact ⟨failed_transaction _ hs, by simp only [runTx, Action.toLedger, ExceptT.run, ha]⟩

/-- An external contract specification only constrains successful returns.
For a registry-backed handler, prove this separately for all states satisfying
the entry precondition. The frame machine supplies the failure branches. -/
def Satisfies (registry : Registry) (ctx : Context) (target : Target)
    (pre : State → Prop) (post : State → RuntimeVal → State → Prop) : Prop :=
  ∀ s, pre s → ∀ v t, (invoke registry ctx target).run s = (.ok v, t) → post s v t

/-- Reduce invariant preservation to successful executions when the
invariant is stable under the exact rollback relation. -/
theorem transaction_preserves (program : Action β) (inv : State → Prop)
    (rollback : ∀ u w, inv u → Rollback u w → inv w)
    (initial : inv s)
    (success : ∀ result out, program.run s = (.ok result, out) → inv out) :
    inv (runTx program.toLedger s).2 := by
  cases h : program.run s with
  | mk r out =>
    cases r with
    | error err =>
      obtain ⟨eq, roll⟩ := failed_transaction program h
      rw [eq]
      exact rollback _ _ initial roll
    | ok result =>
      simp only [runTx, Action.toLedger, ExceptT.run, h]
      exact success result out h

/-- A strict caller need only prove the continuation on successful typed
returns. Failed decoding and child failure both abort the transaction. -/
theorem strict_preserves (resume : α → Action β) (inv : State → Prop)
    (post : State → RuntimeVal → State → Prop)
    (callee : Satisfies registry ctx target inv post)
    (rollback : ∀ u w, inv u → Rollback u w → inv w)
    (success : ∀ u val w x result out, inv u → post u val w → decode val = .ok x →
      (resume x).run w = (.ok result, out) → inv out)
    (initial : inv s) :
    inv (runTx ((strict registry ctx target decode panic).bind resume).toLedger s).2 := by
  apply transaction_preserves _ inv rollback initial
  intro result out h
  cases hc : (invoke registry ctx target).run s with
  | mk raw w =>
    cases raw with
    | error => simp [Action.bind, strict, hc, Except.bind] at h
    | ok val =>
      cases hd : decode val with
      | error => simp [Action.bind, strict, hc, Except.bind, hd, Except.mapError] at h
      | ok x =>
        simp only [Action.bind, strict, hc, Except.bind, hd, Except.mapError] at h
        exact success s val w x result out initial (callee s initial val w hc) hd h

/-- Preserve a global invariant when the caller resumes after a try call.
A decoding error is among the successful-child continuations. A recovered
error runs the other continuation after rejection or rollback. The caller
must justify its own successful effects on both paths. Fatal failures and
failed continuations get transaction rollback without additional premises. -/
theorem attempt_preserves (resume : TryResult α δ ε → Action β) (inv : State → Prop)
    (post : State → RuntimeVal → State → Prop)
    (callee : Satisfies registry ctx target inv post)
    (rollback : ∀ u w, inv u → Rollback u w → inv w)
    (success : ∀ u val w result out, inv u → post u val w →
      (resume (.ok (decode val))).run w = (.ok result, out) → inv out)
    (recovered : ∀ w code result out, inv w →
      (resume (.error (error code))).run w = (.ok result, out) → inv out)
    (initial : inv s) :
    inv (runTx ((attempt registry ctx target decode error).bind resume).toLedger s).2 := by
  apply transaction_preserves _ inv rollback initial
  intro result out h
  cases hc : (invoke registry ctx target).run s with
  | mk raw w =>
    cases raw with
    | ok val =>
      have ha := (child_success decode HostError.unexpectedType error hc).2
      simp only [Action.bind, ha] at h
      exact success s val w result out initial (callee s initial val w hc) h
    | error err =>
      obtain ⟨_, ha, restored⟩ := child_failure decode HostError.unexpectedType error hc
      cases he : err.recoveryCode with
      | none => simp [Action.bind, ha, he] at h
      | some code =>
        simp only [Action.bind, ha, he] at h
        have hw : inv w := restored.elim (fun eq => eq.symm ▸ initial) (rollback _ _ initial)
        exact recovered w code result out hw h

end SorobanLean.SDK.CrossContract
#assert_module_standard_axioms
