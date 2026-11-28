import NativeBudget.Bridge
import NativeBudget.RefCellMir

namespace NativeBudget.RefCellEffects

open Aeneas.Std
open Code.budget (Budget BudgetImpl)
open Code.host.error (HostError)
open Code.stellar_xdr.generated.contract_cost_type (ContractCostType)
open Bridge (bulkChargeWithRefCell failedBorrow implCharge)
open RefCellMir (unusedCounter acquiredCounter dropDelta)

abbrev Cell := core.cell.RefCell BudgetImpl

structure Receipt where
  result : core.result.Result Unit HostError
  beforeDrop : Option Cell
  cell : Cell

/-- Interpretation of the reviewed normal LLBC paths. The pointer cast and
dereference select the payload of the same live cell. The charge updates the
payload before drop glue changes the borrow counter. -/
def run (cell : Cell) (kind : ContractCostType) (iterations : U64)
    (input : Option U64) : Receipt :=
  if cell.borrowCount = unusedCounter then
    let (result, contents) := implCharge cell.contents kind iterations input
    let held : Cell := ⟨acquiredCounter, contents⟩
    ⟨result, some held, { held with borrowCount := held.borrowCount + dropDelta }⟩
  else
    ⟨.Err failedBorrow, none, cell⟩

theorem run_matches_cell_transition (cell : Cell) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) :
    let receipt := run cell kind iterations input
    (receipt.result, receipt.cell) = bulkChargeWithRefCell cell kind iterations input := by
  by_cases free : cell.borrowCount = 0
  · rw [Bridge.bulk_charge_releases_and_writes_back _ _ _ _ free]
    cases charged : implCharge cell.contents kind iterations input
    simp [run, free, charged, unusedCounter, acquiredCounter, dropDelta]
  · rw [Bridge.bulk_charge_contended_cell _ _ _ _ free]
    simp [run, free, unusedCounter]

theorem run_matches_native_result (cell : Cell) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) :
    Budget.bulk_charge cell kind iterations input =
      .ok (run cell kind iterations input).result := by
  rw [Bridge.bulk_charge_result_projection]
  exact congrArg (fun state => Result.ok state.1)
    (run_matches_cell_transition cell kind iterations input).symm

theorem contention_skips_charge_and_drop (cell : Cell) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) (busy : cell.borrowCount ≠ 0) :
    run cell kind iterations input = ⟨.Err failedBorrow, none, cell⟩ := by
  simp [run, busy, unusedCounter]

/-- Both Rust charge results put the updated BudgetImpl in the held cell.
Guard destruction restores availability separately from that write. -/
theorem charge_writes_payload_before_guard_drop (cell : Cell) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) (free : cell.borrowCount = 0) :
    let receipt := run cell kind iterations input
    ∃ held, receipt.beforeDrop = some held ∧ held.borrowCount = -1 ∧
      BudgetImpl.charge cell.contents kind iterations input = .ok (receipt.result, held.contents) ∧
      receipt.cell.borrowCount = 0 ∧ receipt.cell.contents = held.contents := by
  rw [Bridge.impl_charge_spec]
  cases charged : implCharge cell.contents kind iterations input
  simp [run, free, charged, unusedCounter, acquiredCounter, dropDelta]

end NativeBudget.RefCellEffects
