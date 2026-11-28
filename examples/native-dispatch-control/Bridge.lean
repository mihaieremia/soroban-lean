import NativeDispatchControl.Code.Funs
import SorobanLean.Host.ImportDispatch
import SorobanLean.ProofAudit

namespace NativeDispatchControl

open Aeneas.Std
open Code Code.vm.dispatch.ledger_proof
open SorobanLean

private def lifted (step : DispatchState → Except Code.wasmi_core.trap.Trap α × DispatchState) :
    Host.ImportDispatch.Action DispatchState α :=
  ExceptT.mk step

/-- The caller and host operations of the untraced, protocol-admitted dispatcher. -/
def hooks (host : Code.host.Host) (getter : Code.Getter) :
    Host.ImportDispatch.Hooks DispatchState Unit U64 U64 where
  checkProtocol := pure ()
  traceCall := fun _ => pure ()
  settleFuel := lifted host.settle
  chargeDispatch := lifted host.charge
  decodeArgs := fun _ => pure ()
  invoke := fun _ => host.invoke getter
  traceReturn := fun _ => pure ()
  augment := fun result state => (host.augment result, state)
  validateReturn := fun value => lifted fun state => (host.validate value, state)
  marshalReturn := fun value => lifted fun state =>
    ((host.marshal value).map fun
      | .inl word => .i32 word.bv
      | .inr word => .i64 word.bv, state)
  escalate := fun error state => (host.escalate error, state)
  refillFuel := lifted host.refill

def observe (native : Result (core.result.Result I64 Trap × Caller)) :
    Result (Except Wasm.Trap (BitVec 64) × DispatchState) := do
  let (result, _, state) ← native
  let result := match result with
    | .Ok word => .ok word.bv
    | .Err trap => .error trap
  .ok (result, state)

private theorem decode_encode (result : Except E T) : leanResult (rustResult result) = result := by
  cases result <;> rfl

private theorem lifted_run (step : DispatchState → Except Wasm.Trap α × DispatchState)
    (state : DispatchState) : (lifted step).run state = step state :=
  rfl

attribute [local simp] observe hooks lifted_run
  clone_dispatch_host settle_dispatch_fuel charge_dispatch_host
  invoke_get_ledger_version invoke_get_ledger_sequence invoke_get_max_live_until_ledger invoke_getter
  augment_dispatch_result decode_encode validate_dispatch_result marshal_dispatch_result
  escalate_dispatch_error refill_ledger_dispatch bad_dispatch_signature
  rustResult.eq_1 rustResult.eq_2 core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame
  Except.map Except.mapError Except.bind

local macro "close_dispatch_case" : tactic => `(tactic| (simp_all <;> rfl))

local macro "solve_dispatch" root:ident host:ident state:ident getter:term : tactic => `(tactic|
  (rw [Host.ImportDispatch.run_nullary_untraced _ _ rfl rfl rfl (fun _ => rfl)]
   unfold $root
   rcases settled : Code.host.Host.settle $host $state with ⟨settlement, settledState⟩
   cases settlement with
   | error trap => close_dispatch_case
   | ok settledUnit =>
     cases settledUnit
     rcases charged : Code.host.Host.charge $host settledState with ⟨chargeResult, chargedState⟩
     cases chargeResult with
     | error trap => close_dispatch_case
     | ok chargedUnit =>
       cases chargedUnit
       rcases invoked : Code.host.Host.invoke $host $getter chargedState with ⟨result, invokedState⟩
       cases augmented : Code.host.Host.augment $host result with
       | error error =>
         rcases refill : Code.host.Host.refill $host invokedState with ⟨refilled, finalState⟩
         cases refilled <;> close_dispatch_case
       | ok value =>
         cases validated : Code.host.Host.validate $host value with
         | error trap => close_dispatch_case
         | ok checked =>
           cases marshaled : Code.host.Host.marshal $host checked with
           | error trap => close_dispatch_case
           | ok word =>
             rcases refill : Code.host.Host.refill $host invokedState with ⟨refilled, finalState⟩
             cases refilled <;> cases word <;> close_dispatch_case))

set_option maxHeartbeats 800000 in
theorem version (host : Code.host.Host) (state : DispatchState) :
    observe (get_ledger_version (host, state)) =
      .ok ((Host.ImportDispatch.run (hooks host .version) #[]).run state) := by
  solve_dispatch get_ledger_version host state (.version)

set_option maxHeartbeats 800000 in
theorem sequence (host : Code.host.Host) (state : DispatchState) :
    observe (get_ledger_sequence (host, state)) =
      .ok ((Host.ImportDispatch.run (hooks host .sequence) #[]).run state) := by
  solve_dispatch get_ledger_sequence host state (.sequence)

set_option maxHeartbeats 800000 in
theorem max_live_until (host : Code.host.Host) (state : DispatchState) :
    observe (get_max_live_until_ledger (host, state)) =
      .ok ((Host.ImportDispatch.run (hooks host .maxLiveUntil) #[]).run state) := by
  solve_dispatch get_max_live_until_ledger host state (.maxLiveUntil)

/-- The three metering hooks consume and return the same transaction state. -/
def withMetering (schedule : Host.Budget.Schedule) (host : Code.host.Host) : Code.host.Host :=
  let metered := Host.ImportDispatch.withBudget schedule (hooks host .version)
  { host with
    settle := metered.settleFuel.run
    charge := metered.chargeDispatch.run
    refill := metered.refillFuel.run }

theorem version_metered (schedule : Host.Budget.Schedule) (host : Code.host.Host)
    (state : DispatchState) :
    observe (get_ledger_version (withMetering schedule host, state)) =
      .ok ((Host.ImportDispatch.run (Host.ImportDispatch.withBudget schedule (hooks host .version))
        #[]).run state) := by
  exact version _ _

/-- Dispatch rejection keeps the charged receipt even when no getter or refill runs. -/
theorem version_charge_trap (host : Code.host.Host) (state settled charged : DispatchState)
    (trap : Wasm.Trap) (settlement : host.settle state = (.ok (), settled))
    (dispatchCharge : host.charge settled = (.error trap, charged)) :
    observe (get_ledger_version (host, state)) = .ok (.error trap, charged) := by
  rw [version, Host.ImportDispatch.run_nullary_untraced _ _ rfl rfl rfl (fun _ => rfl)]
  simp [settlement, dispatchCharge]

/-- For a read-only successful getter, refill receives the entire charge receipt. -/
theorem version_refills_charge_receipt (host : Code.host.Host) (state settled charged final : DispatchState)
    (value : U64) (word : I64)
    (settlement : host.settle state = (.ok (), settled))
    (dispatchCharge : host.charge settled = (.ok (), charged))
    (invoked : host.invoke .version charged = (.ok value, charged))
    (augmented : host.augment (.ok value) = .ok value)
    (validated : host.validate value = .ok value)
    (marshaled : host.marshal value = .ok (.inr word))
    (refilled : host.refill charged = (.ok (), final)) :
    observe (get_ledger_version (host, state)) = .ok (.ok word.bv, final) := by
  rw [version, Host.ImportDispatch.run_nullary_untraced _ _ rfl rfl rfl (fun _ => rfl)]
  simp [settlement, dispatchCharge, invoked, augmented, validated, marshaled, refilled]
  rfl

/-- The metered success branch refills from the post-charge budget. -/
theorem version_refills_available_budget (schedule : Host.Budget.Schedule) (host : Code.host.Host)
    (state : DispatchState) (settled charged : Host.Budget.Meter) (value : U64) (word : I64)
    (settlement : Host.Budget.settleWasmiFuel schedule state.meter state.fuel =
      (.ok (), settled, {}))
    (dispatchCharge : Host.Budget.bulkCharge schedule settled Host.Budget.CostType.dispatchHostFunction 1 none =
      (.ok (), charged))
    (invoked : host.invoke .version { state with meter := charged, fuel := {} } =
      (.ok value, { state with meter := charged, fuel := {} }))
    (augmented : host.augment (.ok value) = .ok value)
    (validated : host.validate value = .ok value)
    (marshaled : host.marshal value = .ok (.inr word)) :
    observe (get_ledger_version (withMetering schedule host, state)) =
      .ok (.ok word.bv, { state with
        meter := charged, fuel := { total := Host.Budget.availableWasmiFuel schedule charged } }) := by
  apply version_refills_charge_receipt (withMetering schedule host) state
    { state with meter := settled, fuel := {} } { state with meter := charged, fuel := {} }
    _ value word _ _ invoked augmented validated marshaled
  · rfl
  · change (match Host.Budget.settleWasmiFuel schedule state.meter state.fuel with
      | (result, meter, fuel) => (result.mapError _, { state with meter, fuel })) = _
    simp only [settlement, Except.mapError]
  · change (match Host.Budget.bulkCharge schedule settled Host.Budget.CostType.dispatchHostFunction 1 none with
      | (result, meter) => (result.mapError _, { state with meter, fuel := {} })) = _
    simp only [dispatchCharge, Except.mapError]

end NativeDispatchControl
