import NativeDispatchX2.Dispatcher

namespace NativeDispatchX2

open Aeneas.Std
open SorobanLean Host Budget
open SorobanLean.Wasm (Trap)
open NativeWasmiFuel.Code.store (Fuel)
open NativeWasmiFuel.Bridge (budgetCounters fromWord meteringEnabled observeFuelCharge withCallerStore withFuel)

private def useCounter {T : Type} (state : Metering.State T) (counter : Fuel) : Metering.State T :=
  { state with caller := withCallerStore state.caller (withFuel state.caller.ctx.store counter) }

/-- Start at Wasmi's metered block. Exhaustion here prevents dispatcher entry.
The surrounding Soroban invocation still has its own final fuel settlement. -/
def runFromBlock {T Env : Type} (state : Metering.State T) (charge : UInt64) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : NativeLedgerContext.SharedBorrow.Cell) :
    Result (Except Trap (BitVec 64) × Metering.State T) :=
  Aeneas.Std.bind (Fuel.consume_fuel state.caller.ctx.store.inner.fuel (fromWord charge)) (fun (res, next) =>
    match res with
    | .Err _ => .ok (.error .outOfFuel, state)
    | .Ok _ => run (useCounter state next) wrapFuelError wire host ledger)

def modelFromBlock {σ : Type} (state : ImportDispatch.MeteredState σ) (costs : Schedule)
    (charge : UInt64) (ledger : NativeLedgerContext.SharedBorrow.Cell) :
    Except Trap (BitVec 64) × ImportDispatch.MeteredState σ :=
  match consumeWasmiFuel state.fuel charge with
  | (.error (), _) => (.error .outOfFuel, state)
  | (.ok (), fuel) =>
    (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run { state with fuel }

/-- The block charge and the real dispatcher use the same fuel counter.
The modeled trap path reaches no dispatcher and preserves state. -/
theorem block_and_dispatch_matches {T Env σ : Type} (state : Metering.State T)
    (charge : UInt64) (wire : Wire Env) (host : NativeLedgerContext.Code.host.Host)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) (guest : σ)
    (enabled : meteringEnabled state.caller.ctx.store) (idle : state.cell.borrowCount = 0) :
    observeRun guest (runFromBlock state charge wire host ledger) =
      .ok (modelFromBlock (projectState state guest)
        (NativeBudget.Bridge.schedule state.cell.contents) charge ledger) := by
  let counter := state.caller.ctx.store.inner.fuel
  have charge_eq := NativeWasmiFuel.Bridge.consume_fuel_projects counter (fromWord charge)
  unfold runFromBlock modelFromBlock
  change _ = Result.ok (match consumeWasmiFuel (budgetCounters counter) charge with
    | (.error (), _) => (Except.error Trap.outOfFuel, projectState state guest)
    | (.ok (), fuel) =>
      (ImportDispatch.run (ImportDispatch.ledgerU32 (NativeBudget.Bridge.schedule state.cell.contents)
        (ledgerResult ledger)) #[]).run { projectState state guest with fuel })
  change observeFuelCharge counter (fromWord charge) =
    .ok (consumeWasmiFuel (budgetCounters counter) charge) at charge_eq
  unfold observeFuelCharge at charge_eq
  change observeRun guest (Aeneas.Std.bind (Fuel.consume_fuel counter (fromWord charge)) _) = _
  have native := NativeWasmiFuel.Bridge.consume_fuel_matches counter (fromWord charge)
  by_cases enough : (fromWord charge).val ≤ counter.remaining.val
  · have accepted : ∃ remaining, Fuel.consume_fuel counter (fromWord charge) =
        .ok (.Ok remaining, { counter with remaining }) := by
      rw [native, ite_eq_left enough]
      exact ⟨_, rfl⟩
    obtain ⟨remaining, spent⟩ := accepted
    rw [spent, bind_ok] at charge_eq
    have projection : (Except.ok (), budgetCounters { counter with remaining }) =
        consumeWasmiFuel (budgetCounters counter) charge :=
      Result.ok_injective charge_eq
    rw [spent, bind_ok, ← projection]
    exact run_matches_modeled (useCounter state { counter with remaining }) wrapFuelError wire host ledger
      guest enabled idle
  · have rejected : Fuel.consume_fuel counter (fromWord charge) = .ok (.Err .OutOfFuel, counter) := by
      simpa only [ite_eq_right enough] using native
    rw [rejected, bind_ok] at charge_eq
    have projection : (Except.error (), budgetCounters counter) =
        consumeWasmiFuel (budgetCounters counter) charge :=
      Result.ok_injective charge_eq
    rw [rejected, bind_ok, ← projection]
    unfold observeRun
    change Aeneas.Std.bind (Result.ok (Except.error Trap.outOfFuel, state)) _ = _
    rw [bind_ok]
    rfl

end NativeDispatchX2

#audit_soroban_theorem NativeDispatchX2.block_and_dispatch_matches
