import NativeDispatchX2.Metering
import NativeDispatchX2.Result
import SorobanLean.ProofAudit

namespace NativeDispatchX2

open Aeneas.Std
open SorobanLean.Wasm (Trap)
open NativeFuelSettlement.Code.host.error (HostError)
open NativeWasmiFuel.Code.store (FuelError)

/-- Fuel receipts retain the host error discriminants in two 32-bit fields. -/
def fuelTrap (error : HostError) : Trap :=
  .hostError (UInt32.ofNat (error.code / 2^32)) (UInt32.ofNat error.code)

def entryTrap : Metering.EntryError → Trap
  | .settlement error => fuelTrap error
  | .dispatch trap => trap

/-- Use one caller and shared budget cell from settlement through refill.
    The ledger cell is an independent projection of the same host. -/
def run {T Env : Type} (state : Metering.State T) (wrap : FuelError → HostError)
    (wire : Wire Env) (host : NativeLedgerContext.Code.host.Host)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) :
    Result (Except Trap (BitVec 64) × Metering.State T) := do
  let entry ← Metering.enter state wrap
  match entry.result with
  | .error error => .ok (.error (entryTrap error), entry.next)
  | .ok () =>
    let pending ← prepareResult wire host ledger
    let (status, next) ← Metering.refill entry.next wrap
    .ok (match status with
      | .Ok () => (pending, next)
      | .Err error => (.error (fuelTrap error), next))

theorem run_stops_on_entry_error {T Env : Type} (state : Metering.State T) (wrap : FuelError → HostError)
    (wire : Wire Env) (host : NativeLedgerContext.Code.host.Host)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) (entry : Metering.EntryReceipt T)
    (entered : Metering.enter state wrap = .ok entry) (rejected : entry.result = .error error) :
    run state wrap wire host ledger = .ok (.error (entryTrap error), entry.next) := by
  simp [run, entered, rejected]

/-- After admission, the original getter outcome passes through the native
    budget query on the exact cell written by the charge receipt. The query's
    failure supersedes either kind of pending result. -/
theorem run_after_entry {T Env : Type} (state : Metering.State T) (wrap : FuelError → HostError)
    (wire : Wire Env) (host : NativeLedgerContext.Code.host.Host)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) (entry : Metering.EntryReceipt T)
    (entered : Metering.enter state wrap = .ok entry) (invokes : entry.result = .ok ()) :
    let receipt := Metering.settlementReceipt state
    let charged := (NativeBudget.DispatchCharge.run receipt.cell).2.cell
    let caller := Metering.resetCaller state.caller
    run state wrap wire host ledger =
      Aeneas.Std.bind (NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining charged) (fun result =>
        match result with
        | .Ok amount => .ok (pendingWord ledger, ⟨Metering.filledCaller caller amount, charged⟩)
        | .Err error => .ok (.error (fuelTrap (Metering.wrapBudgetError error)), ⟨caller, charged⟩)) := by
  simp only [run, entered, bind_ok, invokes, (prepareResult_matches wire host ledger).1,
    Metering.refill_after_entry state wrap entry entered invokes, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind _)
  funext result
  cases result <;> simp

/-- A successful dispatch charge can only acquire an idle budget and restores
    the same borrow flag after writing the post-charge payload. -/
private theorem charged_cell_idle (cell : NativeBudget.RefCellEffects.Cell)
    (admitted : (NativeBudget.DispatchCharge.run cell).1 = .ok ()) :
    (NativeBudget.DispatchCharge.run cell).2.cell.borrowCount = 0 := by
  by_cases free : cell.borrowCount = 0
  · obtain ⟨_, _, _, _, released, _⟩ := NativeBudget.RefCellEffects.charge_writes_payload_before_guard_drop
      cell NativeBudget.DispatchChargeMir.kind NativeBudget.DispatchChargeMir.iterations none free
    exact released
  · have denied := (NativeBudget.DispatchCharge.contention_skips_charge cell free).1
    rw [denied] at admitted
    cases admitted

theorem run_refills_from_charged_cell {T Env : Type} (state : Metering.State T) (wrap : FuelError → HostError)
    (wire : Wire Env) (host : NativeLedgerContext.Code.host.Host)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) (entry : Metering.EntryReceipt T)
    (entered : Metering.enter state wrap = .ok entry) (invokes : entry.result = .ok ()) :
    let charged := (NativeBudget.DispatchCharge.run (Metering.settlementReceipt state).cell).2.cell
    ∃ amount,
      NativeBudget.Code.budget.BudgetImpl.get_wasmi_fuel_remaining charged.contents = .ok (.Ok amount) ∧
      run state wrap wire host ledger =
        .ok (pendingWord ledger, ⟨Metering.filledCaller (Metering.resetCaller state.caller) amount, charged⟩) := by
  obtain ⟨_, _, admitted⟩ := Metering.enter_invokes state wrap entry entered invokes
  have idle := charged_cell_idle _ admitted
  dsimp only
  rw [run_after_entry state wrap wire host ledger entry entered invokes,
    NativeBudget.Bridge.outer_fuel_result_projection, ite_eq_left idle]
  let charged := (NativeBudget.DispatchCharge.run (Metering.settlementReceipt state).cell).2.cell
  let budget := charged.contents
  rw [NativeBudget.Bridge.get_wasmi_fuel_remaining_spec budget, bind_ok]
  exact ⟨_, rfl, rfl⟩

end NativeDispatchX2

#audit_soroban_theorem NativeDispatchX2.run_stops_on_entry_error
#audit_soroban_theorem NativeDispatchX2.run_after_entry
#audit_soroban_theorem NativeDispatchX2.run_refills_from_charged_cell
