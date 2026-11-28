import NativeDispatchX2.Model
import NativeDispatchControl.Bridge
import NativeDispatchFuelError

namespace NativeDispatchX2

open Aeneas.Std
open SorobanLean Host
open NativeFuelSettlement.Code.host.error (HostError)
open NativeWasmiFuel.Code.store (FuelError)

def wrapFuelError : FuelError → HostError
  | .FuelMeteringDisabled => ⟨NativeDispatchFuelError.receiptCode .fuelMeteringDisabled⟩
  | .OutOfFuel => ⟨NativeDispatchFuelError.receiptCode .outOfFuel⟩

theorem wrapFuelError_matches (error : FuelError) :
    fuelTrap (wrapFuelError error) = match error with
      | .FuelMeteringDisabled => (.hostError 1 6 : Wasm.Trap)
      | .OutOfFuel => .hostError 7 5 := by
  cases error
  · rw [wrapFuelError, NativeDispatchFuelError.fuel_metering_disabled.2.2.1]
    rfl
  · rw [wrapFuelError, NativeDispatchFuelError.out_of_fuel.2.2.1]
    rfl

theorem run_disabled_metering {T Env : Type} (state : Metering.State T) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (disabled : ¬ NativeWasmiFuel.Bridge.meteringEnabled state.caller.ctx.store) :
    run state wrapFuelError wire host ledger = .ok (.error (.hostError 1 6), state) := by
  have entered := Metering.enter_disabled state wrapFuelError disabled
  rw [run_stops_on_entry_error state wrapFuelError wire host ledger _ entered rfl]
  change Result.ok (Except.error (fuelTrap (wrapFuelError .FuelMeteringDisabled)), state) = _
  rw [wrapFuelError_matches]

private def ledgerHooks (ledger : NativeLedgerContext.SharedBorrow.Cell) : NativeDispatchControl.Code.host.Host where
  settle := fun state => (.ok (), state)
  charge := fun state => (.ok (), state)
  invoke := fun _ state =>
    match ledgerResult ledger with
    | .ok bits => (.ok ⟨Value.fromU32 bits⟩, state)
    | .error _ => (.error ⟨GuestError.word ⟨2, 7⟩⟩, state)
  augment := id
  validate := Except.ok
  marshal := fun word => .ok (.inr ⟨word.bv⟩)
  escalate := fun _ => .hostError 2 7
  refill := fun state => (.ok (), state)

private theorem ledgerHooks_agree (costs : Budget.Schedule) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (state : NativeDispatchControl.Code.DispatchState) :
    (ImportDispatch.run (ImportDispatch.withBudget costs
      (NativeDispatchControl.hooks (ledgerHooks ledger) .version)) #[]).run state =
    (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run state := by
  let hooks := NativeDispatchControl.hooks (ledgerHooks ledger) .version
  rw [ImportDispatch.run_nullary_untraced (ImportDispatch.withBudget costs hooks) _ rfl rfl rfl (fun _ => rfl)]
  rw [ImportDispatch.run_nullary_untraced (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) _
    rfl rfl rfl (fun _ => rfl)]
  cases available : availableVersion ledger <;> simp [hooks, ledgerHooks, ledgerResult, available,
    NativeDispatchControl.hooks, ImportDispatch.withBudget, ImportDispatch.ledgerU32]
  all_goals rfl

def observeExtractedVersion {T : Type} (state : Metering.State T)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) (guest : Option LedgerContext.Info) :
    Result (Except Wasm.Trap (BitVec 64) × NativeDispatchControl.Code.DispatchState) :=
  let costs := NativeBudget.Bridge.schedule state.cell.contents
  NativeDispatchControl.observe (NativeDispatchControl.Code.vm.dispatch.ledger_proof.get_ledger_version
    (NativeDispatchControl.withMetering costs (ledgerHooks ledger), projectState state guest))

/-- The typed Rust dispatch extract and the composed native receipts have the
    same metered observation. The extract models its live caller and cloned
    Host through the explicit ledger, meter, and fuel projection. -/
theorem extracted_dispatcher_matches {T Env : Type} (state : Metering.State T) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (guest : Option LedgerContext.Info) (enabled : NativeWasmiFuel.Bridge.meteringEnabled state.caller.ctx.store)
    (idle : state.cell.borrowCount = 0) :
    observeExtractedVersion state ledger guest = observeRun guest (run state wrapFuelError wire host ledger) := by
  dsimp only [observeExtractedVersion]
  rw [NativeDispatchControl.version_metered, run_matches_modeled state wrapFuelError wire host ledger guest enabled idle,
    ledgerHooks_agree]

end NativeDispatchX2

#audit_soroban_theorem NativeDispatchX2.wrapFuelError_matches
#audit_soroban_theorem NativeDispatchX2.run_disabled_metering
#audit_soroban_theorem NativeDispatchX2.extracted_dispatcher_matches
