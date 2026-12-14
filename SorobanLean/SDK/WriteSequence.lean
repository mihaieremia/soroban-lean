import SorobanLean.SDK.WriteRead

/-! Decompose a committed sequence without assuming any intermediate
put results. A failed sequence uses read_after_failure on the whole action. -/
namespace SorobanLean.SDK.TypedStorage
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.Invocation

theorem commit_run {s t : State} {act : Action Unit}
    (ok : runTx act s = (.ok (), t)) : act.run s = (.ok (), t) := by
  unfold runTx at ok
  cases h : act.run s with
  | mk r next =>
    rw [h] at ok
    cases r with
    | error => cases ok
    | ok => exact ok

theorem split_write {K V : Type} (cell : Cell K V) (v : V) {s t : State} {rest : Action Unit}
    (ok : (do cell.set v; rest : Action Unit).run s = (.ok (), t)) :
    ∃ mid, (cell.set v).run s = (.ok (), mid) ∧ rest.run mid = (.ok (), t) := by
  simp only [ExceptT.run_bind] at ok
  simp only [bind, StateT.bind] at ok
  cases h : (cell.set v).run s with
  | mk r mid =>
    rw [h] at ok
    cases r with
    | error => cases ok
    | ok u => cases u; exact ⟨mid, rfl, ok⟩

end SorobanLean.SDK.TypedStorage
#assert_module_standard_axioms
