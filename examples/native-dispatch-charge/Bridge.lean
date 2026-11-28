import NativeBudget.RefCellEffects
import NativeBudget.DispatchChargeMir
import SorobanLean.Wasm.Syntax

namespace NativeBudget.DispatchCharge

open Aeneas Aeneas.Std
open Code.budget (Budget)
open Code.host.error (HostError)
open RefCellEffects (Cell Receipt)
open SorobanLean.Host.Budget
open SorobanLean.Wasm (Trap)

private def trapOfError (error : HostError) : Trap :=
  .hostError ⟨error.error.1.bv⟩ ⟨error.error.2.bv⟩

private def toTrapResult : core.result.Result Unit HostError → Except Trap Unit
  | .Ok () => .ok ()
  | .Err error => .error (trapOfError error)

/-- Interpretation of the audited dispatcher forwarding path. The input is the
live budget cell reached through the host's budget field. -/
def run (cell : Cell) : Except Trap Unit × Receipt :=
  let receipt := RefCellEffects.run cell DispatchChargeMir.kind DispatchChargeMir.iterations none
  (toTrapResult receipt.result, receipt)

theorem matches_native_outer_result (cell : Cell) :
    Budget.bulk_charge cell DispatchChargeMir.kind DispatchChargeMir.iterations none =
      .ok (run cell).2.result :=
  RefCellEffects.run_matches_native_result cell DispatchChargeMir.kind DispatchChargeMir.iterations none

theorem contention_skips_charge (cell : Cell) (busy : cell.borrowCount ≠ 0) :
    (run cell).1 = .error (.hostError 2 7) ∧ (run cell).2.beforeDrop = none ∧
      (run cell).2.cell = cell := by
  unfold run
  rw [RefCellEffects.contention_skips_charge_and_drop _ _ _ _ busy]
  exact ⟨rfl, rfl, rfl⟩

abbrev schedule := Bridge.schedule
abbrev meter := Bridge.meter

def trapOfMeterError : MeterError → Trap
  | .internalError => .hostError 7 7
  | .exceededLimit => .hostError 7 5

/-- After a successful exclusive borrow, the exact native result, full meter and
unchanged schedule correspond for both normal and shadow charges. -/
theorem matches_modeled_charge (cell : Cell) (free : cell.borrowCount = 0) :
    let outcome := bulkCharge (schedule cell.contents) (meter cell.contents)
      CostType.dispatchHostFunction 1 none
    (run cell).1 = outcome.1.mapError trapOfMeterError ∧
      meter (run cell).2.cell.contents = outcome.2 ∧
      schedule (run cell).2.cell.contents = schedule cell.contents := by
  obtain ⟨next, nativeCharge, projected, costs⟩ := Bridge.impl_charge_meter_projection cell.contents
    DispatchChargeMir.kind DispatchChargeMir.iterations none
  have kind : Bridge.costType DispatchChargeMir.kind = CostType.dispatchHostFunction :=
    Bridge.costType_dispatchHostFunction
  have iterations : Bridge.toWord DispatchChargeMir.iterations = 1 := rfl
  simp only [kind, iterations, Option.map_none] at nativeCharge projected
  obtain ⟨held, _, _, receiptCharge, _, written⟩ :=
    RefCellEffects.charge_writes_payload_before_guard_drop
      cell DispatchChargeMir.kind DispatchChargeMir.iterations none free
  have same := Result.ok_injective (nativeCharge.symm.trans receiptCharge)
  have result := congrArg Prod.fst same
  dsimp only at result
  have contents : next = held.contents := congrArg Prod.snd same
  change _ = _ ∧ meter (RefCellEffects.run cell DispatchChargeMir.kind DispatchChargeMir.iterations none).cell.contents = _ ∧
    schedule (RefCellEffects.run cell DispatchChargeMir.kind DispatchChargeMir.iterations none).cell.contents = _
  refine ⟨?_, ?_, ?_⟩
  · change toTrapResult (RefCellEffects.run cell DispatchChargeMir.kind DispatchChargeMir.iterations none).result = _
    rw [← result]
    simp only [schedule, meter]
    cases (bulkCharge (Bridge.schedule cell.contents) (Bridge.meter cell.contents) CostType.dispatchHostFunction 1 none).1 with
    | ok value => cases value; rfl
    | error error => cases error <;> rfl
  · rw [written, ← contents]
    exact projected
  · rw [written, ← contents]
    exact costs

set_option linter.unusedVariables false in
/-- The normal counter projection used by older dispatcher proofs. -/
theorem matches_modeled_normal_charge (cell : Cell) (free : cell.borrowCount = 0)
    (normal : cell.contents.is_in_shadow_mode = false)
    (shape : (Bridge.trackerAt cell.contents DispatchChargeMir.kind).inputs = none) :
    let outcome := bulkCharge (schedule cell.contents) (meter cell.contents)
      CostType.dispatchHostFunction 1 none
    (run cell).1 = outcome.1.mapError trapOfMeterError ∧
      Bridge.normalBudget (run cell).2.cell.contents = outcome.2.normal := by
  have full := matches_modeled_charge cell free
  exact ⟨full.1, congrArg Meter.normal full.2.1⟩

end NativeBudget.DispatchCharge
