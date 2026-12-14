import SorobanLean.SDK.EndpointHistory
import SorobanLeanAeneas.HostBridge

/-! # From bridge `Result` flows to the SDK history modules

Aeneas bridge flows have the shape `EnvState → Result (β × EnvState)`, while the SDK history
modules (`EndpointHistory`, `KeyedHistory`, …) consume `Invocation.Action β =
ExceptT HostError (StateM LedgerState.State) β` endpoints run under `LedgerState.runTx`.
`toAction ctx flow` runs `flow` with a fixed context and reports any `Result` failure (a Rust
panic or an Aeneas-detected overflow) as the Wasm trap `HostError.hostError 1 6`
(`WasmVm`, `InvalidAction`) with the pre-state, the same rollback `HostBridge.runAtomic` gives.

Scope: the adapter keeps only `next.state` from the flow, so the flow must not change `ctx`
(every `HostBridge` operation preserves it). `runTx` additionally applies
`LedgerState.rollbackChild` on failure (failed-child auth bookkeeping), which `runAtomic` does not
model; `verifyFlows` states failure obligations against that exact state.
-/

namespace SorobanLeanAeneas.HistoryAdapter

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK
open SorobanLeanAeneas.HostBridge

/-- The host error a trapping contract invocation surfaces (`Error(WasmVm, InvalidAction)`). -/
def trap : HostError := .hostError 1 6

/-- Run a bridge flow as an SDK action under the fixed context `ctx`. -/
def toAction {β : Type} (ctx : LedgerState.Context) (flow : EnvState → Result (β × EnvState)) :
    Invocation.Action β := fun st =>
  match Result.match (flow ⟨ctx, st⟩) with
  | .ok (v, next) => (.ok v, next.state)
  | .vis (.fail _) _ => (.error trap, st)
  | .div => (.error trap, st)

theorem toAction_run_ok {β : Type} {ctx : LedgerState.Context}
    {flow : EnvState → Result (β × EnvState)} {st : LedgerState.State} {v : β} {next : EnvState}
    (h : flow ⟨ctx, st⟩ = ok (v, next)) :
    (toAction ctx flow).run st = (.ok v, next.state) := by
  simp [toAction, ExceptT.run, h]

theorem toAction_run_fail {β : Type} {ctx : LedgerState.Context}
    {flow : EnvState → Result (β × EnvState)} {st : LedgerState.State} {e : Error}
    (h : flow ⟨ctx, st⟩ = fail e) :
    (toAction ctx flow).run st = (.error trap, st) := by
  simp [toAction, ExceptT.run, h]

/-- Every outcome of the adapted action comes from the flow: a success is a flow success, and a
failure is the trap error with the state unchanged, and the flow did not succeed. -/
theorem toAction_run_cases {β : Type} {ctx : LedgerState.Context}
    {flow : EnvState → Result (β × EnvState)} {st t : LedgerState.State}
    {res : Except HostError β} (h : (toAction ctx flow).run st = (res, t)) :
    (∃ v next, res = .ok v ∧ flow ⟨ctx, st⟩ = ok (v, next) ∧ t = next.state) ∨
      (res = .error trap ∧ t = st ∧ ∀ v next, flow ⟨ctx, st⟩ ≠ ok (v, next)) := by
  simp only [toAction, ExceptT.run] at h
  cases hm : (flow ⟨ctx, st⟩).match with
  | ok p =>
    obtain ⟨v, next⟩ := p
    rw [hm] at h
    simp only at h; have h := Prod.mk.inj h
    exact .inl ⟨v, next, h.1.symm, Result.match.isOk.mp hm, h.2.symm⟩
  | vis e k =>
    have hVis := Result.match.isVis.mp hm
    cases e with
    | fail err =>
      rw [hm] at h
      simp only at h; have h := Prod.mk.inj h
      exact .inr ⟨h.1.symm, h.2.symm, fun v next hok => vis_not_ok (hVis.symm.trans hok)⟩
  | div =>
    have hDiv := Result.match.isDiv.mp hm
    rw [hm] at h
    simp only at h; have h := Prod.mk.inj h
    exact .inr ⟨h.1.symm, h.2.symm, fun v next hok => div_not_ok (hDiv.symm.trans hok)⟩

/-- `runTx` of a failing adapted flow returns the trap and the failed-child rollback of the
pre-state. -/
theorem runTx_toAction_fail {β : Type} {ctx : LedgerState.Context}
    {flow : EnvState → Result (β × EnvState)} {st : LedgerState.State} {e : Error}
    (h : flow ⟨ctx, st⟩ = fail e) :
    LedgerState.runTx (toAction ctx flow) st = (.error trap, LedgerState.rollbackChild st st) := by
  simp [LedgerState.runTx, toAction_run_fail h]

theorem runTx_toAction_ok {β : Type} {ctx : LedgerState.Context}
    {flow : EnvState → Result (β × EnvState)} {st : LedgerState.State} {v : β} {next : EnvState}
    (h : flow ⟨ctx, st⟩ = ok (v, next)) :
    LedgerState.runTx (toAction ctx flow) st = (.ok v, next.state) := by
  simp [LedgerState.runTx, toAction_run_ok h]

/-- `EndpointHistory.verify` for endpoints given as bridge flows: an invariant and a per-step
specification proved from flow-level lemmas hold along every script of transactions. -/
theorem verifyFlows {Req : Type} {Out : Req → Type} (ctx : LedgerState.Context)
    (flows : (r : Req) → EnvState → Result (Out r × EnvState))
    (invariant : LedgerState.State → Prop)
    (spec : (r : Req) → LedgerState.State → EndpointHistory.Result Out r → LedgerState.State → Prop)
    (success : ∀ r s v next, invariant s → flows r ⟨ctx, s⟩ = ok (v, next) →
      invariant next.state ∧ spec r s (.ok v) next.state)
    (failure : ∀ r s, invariant s → (∀ v next, flows r ⟨ctx, s⟩ ≠ ok (v, next)) →
      invariant (LedgerState.rollbackChild s s) ∧
        spec r s (.error trap) (LedgerState.rollbackChild s s))
    (xs : EndpointHistory.Script Out) (s : LedgerState.State) (initial : invariant s) :
    let (log, last) := EndpointHistory.run
      (EndpointHistory.transact fun r => toAction ctx (flows r)) xs s
    invariant last ∧ EndpointHistory.Checked spec s log last := by
  apply EndpointHistory.verify
  · intro r s v t hInv hRun
    rcases toAction_run_cases hRun with ⟨v', next, hv, hFlow, rfl⟩ | ⟨hErr, _, _⟩
    · cases hv; exact success r s v next hInv hFlow
    · cases hErr
  · intro r s e t hInv hRun
    rcases toAction_run_cases hRun with ⟨_, _, hv, _, _⟩ | ⟨hErr, hT, hNo⟩
    · cases hv
    · cases hErr; subst hT; exact failure r t hInv hNo
  · exact initial

end SorobanLeanAeneas.HistoryAdapter
