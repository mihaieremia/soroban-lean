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

namespace SorobanLean.Host.Auth

/-- Decoded invoker contract authorization entry (`soroban_sdk::auth::InvokerContractAuthEntry`). -/
abbrev InvokerContractAuthEntry := Tree RuntimeVal

end SorobanLean.Host.Auth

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

/-- Install invocation-scoped sub-invocation auth grants onto the active
authorization manager (`s.auth` or `s.signedAuthorization`), returning the
pre-grant `invokerTrackers` lengths so residual grants can be cleared on exit. -/
def addScopedGrants (entries : List Auth.InvokerContractAuthEntry) (s : State) :
    Except HostError (Nat × Nat × State) :=
  match s.signedAuthorization with
  | none =>
    match s.auth.addInvokerGrants entries with
    | .error e => .error (ofAuthError e)
    | .ok nextAuth => .ok (s.auth.invokerTrackers.length, 0, { s with auth := nextAuth })
  | some sa =>
    match sa.addInvokerGrants entries with
    | .error e => .error e
    | .ok nextSa =>
      .ok (s.auth.invokerTrackers.length, sa.invokerTrackers.length,
        { s with signedAuthorization := some nextSa })

/-- Clear any residual invocation-scoped grants added beyond `(baseAuthLen, baseSaLen)`. -/
def clearScopedGrants (baseAuthLen baseSaLen : Nat) (s : State) : State :=
  { s with
    auth := { s.auth with invokerTrackers := s.auth.invokerTrackers.take baseAuthLen }
    signedAuthorization := s.signedAuthorization.map fun sa =>
      { sa with invokerTrackers := sa.invokerTrackers.take baseSaLen } }

theorem addScopedGrants_effects {entries : List Auth.InvokerContractAuthEntry}
    {s s1 : State} {b1 b2 : Nat}
    (h : addScopedGrants entries s = .ok (b1, b2, s1)) :
    s1.activeFrames = s.activeFrames ∧ s1.events = s.events ∧
      s1.store = s.store ∧ s1.contractTtl = s.contractTtl ∧
      s1.classic = s.classic ∧ s1.delegatedAuth = s.delegatedAuth := by
  unfold addScopedGrants at h
  cases hsa : s.signedAuthorization with
  | none =>
    simp only [hsa] at h
    unfold SourceAccountAuth.State.addInvokerGrants at h
    cases hadd : InvokerAuth.addGrants s.auth.frames s.auth.invokerTrackers entries with
    | none => simp [hadd] at h
    | some ts =>
      simp only [hadd, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨by simp [State.activeFrames, hsa], rfl, rfl, rfl, rfl, rfl⟩
  | some sa =>
    simp only [hsa] at h
    simp only [SignedAuthorization.State.addInvokerGrants] at h
    cases hadd : InvokerAuth.addGrants sa.frames sa.invokerTrackers entries with
    | none => simp [hadd, Option.elim] at h
    | some ts =>
      simp only [hadd, Option.elim, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h
      exact ⟨by simp [State.activeFrames, hsa], rfl, rfl, rfl, rfl, rfl⟩

theorem clearScopedGrants_activeFrames (baseAuthLen baseSaLen : Nat) (s : State) :
    (clearScopedGrants baseAuthLen baseSaLen s).activeFrames = s.activeFrames := by
  cases hsa : s.signedAuthorization <;> simp [clearScopedGrants, State.activeFrames, hsa]

theorem clearScopedGrants_events (baseAuthLen baseSaLen : Nat) (s : State) :
    (clearScopedGrants baseAuthLen baseSaLen s).events = s.events := rfl

/-- Scope sub-invocation authorization grants (`entries`) onto `s.auth` (or
`s.signedAuthorization`) during `act` and clear any residual invocation-scoped
grants on completion or rollback. -/
def withAuthGrants (entries : List Auth.InvokerContractAuthEntry) (act : Action α) : Action α :=
  if entries.isEmpty then act
  else
    { run := fun s =>
        match addScopedGrants entries s with
        | .error e => (.error e, s)
        | .ok (baseAuthLen, baseSaLen, s1) =>
          let (rv, s2) := act.run s1
          (rv, clearScopedGrants baseAuthLen baseSaLen s2)
      effects := fun s => by
        cases hadd : addScopedGrants entries s with
        | error e => exact Effects.refl s
        | ok triple =>
          rcases triple with ⟨b1, b2, s1⟩
          obtain ⟨hFr, hEv, _⟩ := addScopedGrants_effects hadd
          obtain ⟨hf, tail, hl⟩ := act.effects s1
          refine ⟨?_, tail, ?_⟩
          · rw [clearScopedGrants_activeFrames, hf, hFr]
          · rw [clearScopedGrants_events, hl, hEv] }

/-- Strict cross-contract call with scoped sub-invocation authorization grants. -/
def strictWithGrants (registry : Registry) (ctx : Context) (target : Target)
    (entries : List Auth.InvokerContractAuthEntry)
    (decode : RuntimeVal → Except δ α) (panic : HostError) : Action α :=
  withAuthGrants entries (strict registry ctx target decode panic)

/-- Recoverable cross-contract call with scoped sub-invocation authorization grants. -/
def attemptWithGrants (registry : Registry) (ctx : Context) (target : Target)
    (entries : List Auth.InvokerContractAuthEntry)
    (decode : RuntimeVal → Except δ α) (error : ScError → Except InvokeError ε) :
    Action (TryResult α δ ε) :=
  withAuthGrants entries (attempt registry ctx target decode error)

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

/-! ## Scoped Sub-Invocation Grant Preservation (`withAuthGrants`) -/

theorem withAuthGrants_nil (act : Action α) : withAuthGrants [] act = act := by
  simp [withAuthGrants]

theorem withAuthGrants_clears_residual_grants (entries : List Auth.InvokerContractAuthEntry)
    (act : Action α) (s t : State) (rv : Except HostError α)
    (h : (withAuthGrants entries act).run s = (rv, t)) (hNonEmpty : entries ≠ []) :
    t.auth.invokerTrackers.length ≤ s.auth.invokerTrackers.length ∧
      ∀ sa sa', s.signedAuthorization = some sa → t.signedAuthorization = some sa' →
        sa'.invokerTrackers.length ≤ sa.invokerTrackers.length := by
  have hNe : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hNonEmpty
  simp only [withAuthGrants, hNe, Bool.false_eq_true, ↓reduceIte] at h
  cases hadd : addScopedGrants entries s with
  | error e =>
    simp only [hadd, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun sa sa' h1 h2 => by rw [h1] at h2; cases h2; exact Nat.le_refl _⟩
  | ok triple =>
    rcases triple with ⟨b1, b2, s1⟩
    simp only [hadd] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    have hb1 : b1 = s.auth.invokerTrackers.length := by
      unfold addScopedGrants at hadd
      cases hsa : s.signedAuthorization with
      | none =>
        simp only [hsa] at hadd
        cases hOk : s.auth.addInvokerGrants entries <;> simp [hOk] at hadd
        exact hadd.1.symm
      | some sa =>
        simp only [hsa] at hadd
        cases hOk : sa.addInvokerGrants entries <;> simp [hOk] at hadd
        exact hadd.1.symm
    refine ⟨?_, fun sa sa' h1 h2 => ?_⟩
    · simp only [clearScopedGrants, List.length_take, hb1]
      exact Nat.min_le_left _ _
    · have hb2 : b2 = sa.invokerTrackers.length := by
        unfold addScopedGrants at hadd
        simp only [h1] at hadd
        cases hOk : sa.addInvokerGrants entries <;> simp [hOk] at hadd
        exact hadd.2.1.symm
      simp only [clearScopedGrants, Option.map_eq_some_iff] at h2
      obtain ⟨sa0, _, hEq⟩ := h2
      subst hEq
      simp only [List.length_take, hb2]
      exact Nat.min_le_left _ _

theorem withAuthGrants_missing_frame (entries : List Auth.InvokerContractAuthEntry)
    (act : Action α) (s : State) (hNonEmpty : entries ≠ [])
    (hNoFrame : s.signedAuthorization = none ∧ s.auth.frames = [] ∨
      ∃ sa, s.signedAuthorization = some sa ∧ sa.frames = []) :
    (withAuthGrants entries act).run s =
      (.error (if s.signedAuthorization.isNone then .hostError 2 7 else HostError.internalError), s) := by
  have hNe : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hNonEmpty
  simp only [withAuthGrants, hNe, Bool.false_eq_true, ↓reduceIte]
  rcases hNoFrame with ⟨hsa, hfr⟩ | ⟨sa, hsa, hfr⟩
  · have hadd : addScopedGrants entries s = .error (.hostError 2 7) := by
      simp [addScopedGrants, hsa, SourceAccountAuth.State.addInvokerGrants,
        InvokerAuth.addGrants, hfr, ofAuthError]
    simp [hadd, hsa]
  · have hadd : addScopedGrants entries s = .error HostError.internalError := by
      unfold addScopedGrants
      simp only [hsa]
      unfold SignedAuthorization.State.addInvokerGrants
      simp [InvokerAuth.addGrants, hfr, Option.elim, SignedAuthorization.internalError,
        Auth.internalError]
    simp [hadd, hsa]

private theorem addScopedGrants_signed_none_appends
    {entries : List Auth.InvokerContractAuthEntry} {s s1 : State} {b1 b2 : Nat}
    (hsa : s.signedAuthorization = none)
    (hadd : addScopedGrants entries s = .ok (b1, b2, s1)) :
    ∃ current ancestors, s.auth.frames = current :: ancestors ∧
      b1 = s.auth.invokerTrackers.length ∧
      s1 = { s with auth := { s.auth with invokerTrackers :=
        s.auth.invokerTrackers ++ entries.map (InvokerAuth.Tracker.start current.contract) } } := by
  unfold addScopedGrants at hadd
  simp only [hsa] at hadd
  cases hfr : s.auth.frames with
  | nil =>
    simp [SourceAccountAuth.State.addInvokerGrants, InvokerAuth.addGrants, hfr] at hadd
  | cons current ancestors =>
    rw [SourceAccountAuth.addInvokerGrants_appends s.auth current ancestors entries hfr] at hadd
    simp only [Except.ok.injEq, Prod.mk.injEq] at hadd
    obtain ⟨hb1, _, rfl⟩ := hadd
    exact ⟨current, ancestors, rfl, hb1.symm, by cases s; cases hsa; rfl⟩

private theorem addScopedGrants_signed_some_appends
    {entries : List Auth.InvokerContractAuthEntry} {s s1 : State} {sa : SignedAuthorization.State Unit}
    {b1 b2 : Nat}
    (hsa : s.signedAuthorization = some sa)
    (hadd : addScopedGrants entries s = .ok (b1, b2, s1)) :
    ∃ current ancestors, sa.frames = current :: ancestors ∧
      b1 = s.auth.invokerTrackers.length ∧ b2 = sa.invokerTrackers.length ∧
      let nextSa : SignedAuthorization.State Unit :=
        { sa with
          invokerTrackers :=
            sa.invokerTrackers ++ entries.map (InvokerAuth.Tracker.start current.contract) }
      s1 = { s with signedAuthorization := some nextSa } := by
  unfold addScopedGrants at hadd
  simp only [hsa] at hadd
  cases hfr : sa.frames with
  | nil =>
    simp [SignedAuthorization.State.addInvokerGrants, InvokerAuth.addGrants, hfr] at hadd
  | cons current ancestors =>
    simp only [SignedAuthorization.State.addInvokerGrants, InvokerAuth.addGrants, hfr,
      Option.elim, Except.ok.injEq, Prod.mk.injEq] at hadd
    obtain ⟨hb1, hb2, rfl⟩ := hadd
    exact ⟨current, ancestors, rfl, hb1.symm, hb2.symm, rfl⟩

private theorem length_dropWhile_le {β : Type _} (p : β → Bool) (xs : List β) :
    (xs.dropWhile p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.dropWhile]
    split
    · exact Nat.le_trans ih (Nat.le_succ _)
    · simp

private theorem length_expire_le (ts : InvokerAuth.TrackerSet) :
    (InvokerAuth.expire ts).length ≤ ts.length := by
  unfold InvokerAuth.expire
  rw [List.length_reverse]
  exact Nat.le_trans (length_dropWhile_le _ _) (by simp)

private theorem take_expire_append_pending {ts pending : InvokerAuth.TrackerSet}
    (hAll : ∀ t ∈ pending, InvokerAuth.Tracker.pending t = true) :
    (InvokerAuth.expire (ts ++ pending)).take ts.length = InvokerAuth.expire ts := by
  rw [InvokerAuth.expire_append_pending ts pending hAll]
  exact List.take_of_length_le (length_expire_le ts)

theorem withAuthGrants_rollbackChild_clear {entries : List Auth.InvokerContractAuthEntry}
    {s s1 failed : State} {b1 b2 : Nat}
    (hadd : addScopedGrants entries s = .ok (b1, b2, s1)) :
    clearScopedGrants b1 b2 (rollbackChild s1 failed) = rollbackChild s failed := by
  have hPend : ∀ cid, ∀ t ∈ entries.map (InvokerAuth.Tracker.start cid),
      InvokerAuth.Tracker.pending t = true := by
    intro cid t ht
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht
    rfl
  cases hsa : s.signedAuthorization with
  | none =>
    obtain ⟨current, _, _, rfl, rfl⟩ := addScopedGrants_signed_none_appends hsa hadd
    simp only [clearScopedGrants, rollbackChild, hsa, Option.map_none,
      SourceAccountAuth.State.afterFailedChild]
    congr 1
    congr 1
    exact take_expire_append_pending (hPend current.contract)
  | some sa =>
    obtain ⟨current, _, _, rfl, rfl, rfl⟩ := addScopedGrants_signed_some_appends hsa hadd
    simp only [clearScopedGrants, rollbackChild, hsa, Option.map_some,
      SourceAccountAuth.State.afterFailedChild, SignedAuthorization.State.afterFailedChild]
    congr 1
    · congr 1
      exact List.take_of_length_le (length_expire_le s.auth.invokerTrackers)
    · congr 1
      congr 1
      exact take_expire_append_pending (hPend current.contract)

theorem strictWithGrants_preserves
    (entries : List Auth.InvokerContractAuthEntry)
    (resume : α → Action β) (inv : State → Prop)
    (post : State → RuntimeVal → State → Prop)
    (callee : Satisfies registry ctx target inv post)
    (rollback : ∀ u w, inv u → Rollback u w → inv w)
    (grants : ∀ u s1 b1 b2, inv u → addScopedGrants entries u = .ok (b1, b2, s1) → inv s1)
    (postClear : ∀ u val w b1 b2, post u val w → post u val (clearScopedGrants b1 b2 w))
    (success : ∀ u val w x result out, inv u → post u val w → decode val = .ok x →
      (resume x).run w = (.ok result, out) → inv out)
    (initial : inv s) :
    inv (runTx ((strictWithGrants registry ctx target entries decode panic).bind resume).toLedger s).2 := by
  by_cases hEmpty : entries.isEmpty = true
  · have hEq : entries = [] := List.isEmpty_iff.mp hEmpty
    subst hEq
    simpa [strictWithGrants, withAuthGrants_nil] using
      strict_preserves decode panic resume inv post callee rollback success initial
  · have hNe : entries.isEmpty = false := Bool.eq_false_iff.mpr hEmpty
    apply transaction_preserves _ inv rollback initial
    intro result out h
    simp only [Action.bind, strictWithGrants, withAuthGrants, hNe, Bool.false_eq_true, ↓reduceIte] at h
    cases hadd : addScopedGrants entries s with
    | error e => simp [hadd] at h
    | ok triple =>
      rcases triple with ⟨b1, b2, s1⟩
      simp only [hadd] at h
      have hs1 : inv s1 := grants s s1 b1 b2 initial hadd
      cases hc : (invoke registry ctx target).run s1 with
      | mk raw w =>
        cases raw with
        | error => simp [strict, hc, Except.bind] at h
        | ok val =>
          cases hd : decode val with
          | error => simp [strict, hc, Except.bind, hd, Except.mapError] at h
          | ok x =>
            simp only [strict, hc, Except.bind, hd, Except.mapError] at h
            exact success s1 val (clearScopedGrants b1 b2 w) x result out hs1
              (postClear s1 val w b1 b2 (callee s1 hs1 val w hc)) hd h

theorem attemptWithGrants_preserves
    (entries : List Auth.InvokerContractAuthEntry)
    (resume : TryResult α δ ε → Action β) (inv : State → Prop)
    (post : State → RuntimeVal → State → Prop)
    (callee : Satisfies registry ctx target inv post)
    (rollback : ∀ u w, inv u → Rollback u w → inv w)
    (grants : ∀ u s1 b1 b2, inv u → addScopedGrants entries u = .ok (b1, b2, s1) → inv s1)
    (cleanup : ∀ u b1 b2, inv u → inv (clearScopedGrants b1 b2 u))
    (postClear : ∀ u val w b1 b2, post u val w → post u val (clearScopedGrants b1 b2 w))
    (success : ∀ u val w result out, inv u → post u val w →
      (resume (.ok (decode val))).run w = (.ok result, out) → inv out)
    (recovered : ∀ w code result out, inv w →
      (resume (.error (error code))).run w = (.ok result, out) → inv out)
    (initial : inv s) :
    inv (runTx ((attemptWithGrants registry ctx target entries decode error).bind resume).toLedger s).2 := by
  by_cases hEmpty : entries.isEmpty = true
  · have hEq : entries = [] := List.isEmpty_iff.mp hEmpty
    subst hEq
    simpa [attemptWithGrants, withAuthGrants_nil] using
      attempt_preserves decode error resume inv post callee rollback success recovered initial
  · have hNe : entries.isEmpty = false := Bool.eq_false_iff.mpr hEmpty
    apply transaction_preserves _ inv rollback initial
    intro result out h
    simp only [Action.bind, attemptWithGrants, withAuthGrants, hNe, Bool.false_eq_true, ↓reduceIte] at h
    cases hadd : addScopedGrants entries s with
    | error e => simp [hadd] at h
    | ok triple =>
      rcases triple with ⟨b1, b2, s1⟩
      simp only [hadd] at h
      have hs1 : inv s1 := grants s s1 b1 b2 initial hadd
      cases hc : (invoke registry ctx target).run s1 with
      | mk raw w =>
        cases raw with
        | ok val =>
          have ha := (child_success decode HostError.unexpectedType error hc).2
          simp only [ha] at h
          exact success s1 val (clearScopedGrants b1 b2 w) result out hs1
            (postClear s1 val w b1 b2 (callee s1 hs1 val w hc)) h
        | error err =>
          obtain ⟨_, ha, restored⟩ := child_failure decode HostError.unexpectedType error hc
          cases he : err.recoveryCode with
          | none => simp [ha, he] at h
          | some code =>
            simp only [ha, he] at h
            have hw : inv w := restored.elim (fun eq => eq.symm ▸ hs1) (rollback _ _ hs1)
            exact recovered (clearScopedGrants b1 b2 w) code result out (cleanup w b1 b2 hw) h

end SorobanLean.SDK.CrossContract
#assert_module_standard_axioms
