import NativeBudget.RefCellEffects
import NativeBudget.DispatchChargeMir
import SorobanLean.Wasm.Syntax

namespace NativeBudget.DispatchCharge

open Aeneas Aeneas.Std
open Code.budget (Budget BudgetImpl)
open Code.budget.dimension (BudgetDimension)
open Code.host.error (HostError)
open Code.stellar_xdr.generated.contract_cost_type (ContractCostType)
open RefCellEffects (Cell Receipt)
open SorobanLean.Host.Budget
open SorobanLean.Wasm (Trap)

private def toWord (x : U64) : UInt64 := ⟨x.bv⟩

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

private def modelAt (dimension : BudgetDimension) (kind : CostType) : CostModel :=
  let cost := dimension.cost_models.val[kind.val]'(by rw [Array.property]; exact kind.isLt)
  ⟨toWord cost.const_term, toWord cost.lin_term⟩

def schedule (budget : BudgetImpl) : Schedule :=
  ⟨modelAt budget.cpu_insns, modelAt budget.mem_bytes⟩

def meter (budget : BudgetImpl) : Meter := {
  normal := Bridge.normalBudget budget
  shadowCpu := ⟨toWord budget.cpu_insns.shadow_limit, toWord budget.cpu_insns.shadow_net_count⟩
  shadowMemory := ⟨toWord budget.mem_bytes.shadow_limit, toWord budget.mem_bytes.shadow_net_count⟩
  inShadowMode := budget.is_in_shadow_mode
  meterCount := ⟨budget.tracker.meter_count.bv⟩
  tracker := fun kind =>
    let entry := budget.tracker.cost_trackers.val[kind.val]'(by rw [Array.property]; exact kind.isLt)
    ⟨toWord entry.iterations, entry.inputs.map toWord, toWord entry.cpu, toWord entry.mem⟩
}

private theorem dispatchIndex :
    (IScalar.hcast .Usize (read_discriminant ContractCostType.DispatchHostFunction)).val =
      CostType.dispatchHostFunction.val := by
  rw [IScalar.hcast_val_eq]
  change ((4 : Int) % (2 ^ System.Platform.numBits)).toNat = 4
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

private theorem cost_matches (dimension : BudgetDimension) :
    Bridge.chargeAmount dimension DispatchChargeMir.kind DispatchChargeMir.iterations none =
      evaluate (modelAt dimension CostType.dispatchHostFunction) 1 none := by
  unfold Bridge.chargeAmount Bridge.costModelAt modelAt
  have index := dispatchIndex
  change evaluate
    ⟨toWord (dimension.cost_models.val[(IScalar.hcast .Usize
          (read_discriminant ContractCostType.DispatchHostFunction)).val]'_).const_term,
      toWord (dimension.cost_models.val[(IScalar.hcast .Usize
          (read_discriminant ContractCostType.DispatchHostFunction)).val]'_).lin_term⟩ 1 none = _
  simp only [index]

private theorem input_shape (budget : BudgetImpl)
    (shape : (Bridge.trackerAt budget DispatchChargeMir.kind).inputs = none) :
    ((meter budget).tracker CostType.dispatchHostFunction).inputs = none := by
  unfold Bridge.trackerAt at shape
  change (budget.tracker.cost_trackers.val[(IScalar.hcast .Usize
    (read_discriminant ContractCostType.DispatchHostFunction)).val]'_).inputs = none at shape
  simp only [dispatchIndex] at shape
  simp [meter, shape]

def trapOfMeterError : MeterError → Trap
  | .internalError => .hostError 7 7
  | .exceededLimit => .hostError 7 5

/-- The native dispatch charge returns the Lean budget result and agrees on the
normal CPU and memory state, including the prefix retained on a limit error. -/
theorem matches_modeled_normal_charge (cell : Cell) (free : cell.borrowCount = 0)
    (normal : cell.contents.is_in_shadow_mode = false)
    (shape : (Bridge.trackerAt cell.contents DispatchChargeMir.kind).inputs = none) :
    let outcome := bulkCharge (schedule cell.contents) (meter cell.contents)
      CostType.dispatchHostFunction 1 none
    (run cell).1 = outcome.1.mapError trapOfMeterError ∧
      Bridge.normalBudget (run cell).2.cell.contents = outcome.2.normal := by
  have model := bulkCharge_normal_projection (schedule cell.contents) (meter cell.contents)
    CostType.dispatchHostFunction 1 none normal (by rw [input_shape _ shape])
  obtain ⟨next, nativeCharge, projected⟩ := Bridge.impl_charge_normal_projection cell.contents
    DispatchChargeMir.kind DispatchChargeMir.iterations none normal (by rw [shape])
  obtain ⟨held, _, _, receiptCharge, _, written⟩ :=
    RefCellEffects.charge_writes_payload_before_guard_drop
      cell DispatchChargeMir.kind DispatchChargeMir.iterations none free
  rw [nativeCharge] at receiptCharge
  have same := Result.ok_injective receiptCharge
  have result := congrArg Prod.fst same
  dsimp only at result
  have contents : next = held.contents := congrArg Prod.snd same
  rw [cost_matches, cost_matches] at projected result
  change _ = _ ∧ Bridge.normalBudget
    (RefCellEffects.run cell DispatchChargeMir.kind DispatchChargeMir.iterations none).cell.contents = _
  constructor
  · change toTrapResult (RefCellEffects.run cell DispatchChargeMir.kind DispatchChargeMir.iterations none).result = _
    rw [← result, model.1]
    simp only [meter, schedule]
    change toTrapResult (match (charge (Bridge.normalBudget cell.contents)
      (evaluate (modelAt cell.contents.cpu_insns CostType.dispatchHostFunction) 1 none)
      (evaluate (modelAt cell.contents.mem_bytes CostType.dispatchHostFunction) 1 none)).1 with
      | .ok () => .Ok ()
      | .error .exceededLimit => .Err _) = _
    cases (charge (Bridge.normalBudget cell.contents)
      (evaluate (modelAt cell.contents.cpu_insns CostType.dispatchHostFunction) 1 none)
      (evaluate (modelAt cell.contents.mem_bytes CostType.dispatchHostFunction) 1 none)).1 with
    | ok value => cases value; rfl
    | error error => cases error; rfl
  · rw [written, ← contents, projected, model.2]
    rfl

end NativeBudget.DispatchCharge
