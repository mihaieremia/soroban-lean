import SorobanLean.SDK.KeyedInterleave

/-! A recovered child error may trigger a new transaction. No successful
child frame is needed when the child is known to have failed. -/
namespace SorobanLean.SDK.TypedStorage.KeyedHistory.Interleave
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.Invocation

variable {K V A X : Type} (c : Cell K V) (action : A → Action Unit)
    (external : X → External) (edit : A → Edit K V)

def retry (x : X) (fallback : ScError → A) : Script A X V :=
  .external x fun
    | .ok (.error code) => .write (fallback code) fun _ => .query fun _ => .done
    | _ => .query fun _ => .done

theorem recovered_retry (writes : ∀ a, action a = applyEdit c (edit a))
    (x : X) (fallback : ScError → A) (s failed : State) (e : HostError) (code : ScError)
    (mode : (external x).recover = true)
    (allowed : checkReentry .prohibited s.activeFrames (external x).target.contract = .ok ())
    (child : ((external x).body (c.ctx.forContract (external x).target.contract)).run
      (pushAuthFrame (external x).target s) = (.error e, failed))
    (recovers : e.recoveryCode = some code) :
    let (result, t) := runTx (action (fallback code)) (rollbackChild s failed)
    let expected := predict c (edit (fallback code)) result (c.read s)
    let (log, last) := executeScript c action external c.get (retry x fallback) s
    log = [.external x (.ok (.error code)), .write (fallback code) result, .query expected] ∧
      c.read last = expected ∧ last.store = t.store ∧ last.contractTtl = t.contractTtl := by
  have recovered : runTx ((external x).action c.ctx) s =
      (.ok (.error code), rollbackChild s failed) := by
    have raw : ((external x).action c.ctx).run s = (.ok (.error code), rollbackChild s failed) := by
      rw [External.action, ite_eq_left mode]
      change tryCall _ _ _ _ _ = _
      simp only [tryCall, call, allowed, child, recovers]
    rw [runTx, raw]
  generalize save : runTx (action (fallback code)) (rollbackChild s failed) = p
  obtain ⟨r, t⟩ := p
  simp only [retry, executeScript, recovered, save]
  rw [writes] at save
  have observed : c.read t = predict c (edit (fallback code)) r (c.read s) :=
    step c _ (s := rollbackChild s failed) save
  rw [← observed, runTx, Cell.get_run]
  cases h : c.read t <;> exact ⟨rfl, h, rfl, rfl⟩

theorem abort_no_retry (x : X) (fallback : ScError → A) (s failed : State) (e : HostError)
    (allowed : checkReentry .prohibited s.activeFrames (external x).target.contract = .ok ())
    (child : ((external x).body (c.ctx.forContract (external x).target.contract)).run
      (pushAuthFrame (external x).target s) = (.error e, failed))
    (abort : (external x).recover = false ∨ e.recoveryCode = none) :
    let (log, last) := executeScript c action external c.get (retry x fallback) s
    log = [.external x (.error e), .query (c.read s)] ∧
      c.read last = c.read s ∧ last.store = s.store ∧ last.contractTtl = s.contractTtl := by
  have raw : ((external x).action c.ctx).run s = (.error e, rollbackChild s failed) := by
    cases mode : (external x).recover with
    | false =>
      simp only [External.action, mode, Bool.false_eq_true, ite_false]
      change call .prohibited _ _ _ _ _ = _
      simp only [call, allowed, child]
    | true =>
      have fatal := abort.resolve_left (by simp [mode])
      rw [External.action, ite_eq_left mode]
      change tryCall _ _ _ _ _ = _
      simp only [tryCall, call, allowed, child, fatal]
  have result : runTx ((external x).action c.ctx) s =
      (.error e, rollbackChild s (rollbackChild s failed)) := by
    rw [runTx, raw]
  simp only [retry, executeScript, result]
  rw [runTx, Cell.get_run]
  have same : c.read (rollbackChild s (rollbackChild s failed)) = c.read s := rfl
  rw [same]
  cases h : c.read s <;> exact ⟨rfl, h, rfl, rfl⟩

end SorobanLean.SDK.TypedStorage.KeyedHistory.Interleave
#assert_module_standard_axioms
