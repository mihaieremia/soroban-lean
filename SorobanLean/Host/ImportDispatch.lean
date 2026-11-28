import SorobanLean.Host.BudgetFuel
import SorobanLean.Host.GuestContext

namespace SorobanLean.Host.ImportDispatch

open SorobanLean.Wasm

/-- Host-call effects retain changes made before a trap. -/
abbrev Action (σ α : Type) := ExceptT Trap (StateM σ) α

/-- Operations at the Soroban VM boundary. A returned host error is data until
the dispatcher escalates it. The other fallible operations can trap directly. -/
structure Hooks (σ Args Return HostError : Type) where
  checkProtocol : Action σ Unit
  traceCall : Array (BitVec 64) → Action σ Unit
  settleFuel : Action σ Unit
  chargeDispatch : Action σ Unit
  decodeArgs : Array (BitVec 64) → Action σ Args
  invoke : Args → StateM σ (Except HostError Return)
  traceReturn : Except HostError Return → Action σ Unit
  augment : Except HostError Return → StateM σ (Except HostError Return)
  validateReturn : Return → Action σ Return
  marshalReturn : Return → Action σ Value
  escalate : HostError → StateM σ Trap
  refillFuel : Action σ Unit

variable {σ Args Return HostError : Type}

private theorem run_bind {α β : Type} (action : Action σ α) (next : α → Action σ β) (state : σ) :
    (action >>= next).run state =
      match action.run state with
      | (.ok value, updated) => (next value).run updated
      | (.error trap, updated) => (.error trap, updated) := by
  cases step : action.run state with
  | mk result updated =>
    change action state = (result, updated) at step
    change (match action state with | (result, updated) => ExceptT.bindCont next result updated) = _
    rw [step]
    cases result <;> rfl

private theorem run_mk {α : Type} (action : StateM σ (Except Trap α)) (state : σ) :
    (ExceptT.mk action : Action σ α).run state = action state := rfl

private theorem state_pure {α : Type} (value : α) (state : σ) :
    (pure value : StateM σ α) state = (value, state) := rfl

private theorem run_pure {α : Type} (value : α) (state : σ) :
    (pure value : Action σ α).run state = (.ok value, state) := rfl

private theorem run_lift {α : Type} (action : StateM σ α) (state : σ) :
    (ExceptT.lift action : Action σ α).run state =
      let (value, updated) := action state
      (.ok value, updated) := rfl

private theorem run_liftExcept {α : Type} (result : Except Trap α) (state : σ) :
    (liftExcept result : Action σ α).run state = (result, state) := by
  cases result <;> rfl

def enter (hooks : Hooks σ Args Return HostError) (args : Array (BitVec 64)) : Action σ Args := do
  hooks.checkProtocol
  hooks.traceCall args
  hooks.settleFuel
  hooks.chargeDispatch
  hooks.decodeArgs args

private def resultWord : Value → Except Trap (BitVec 64)
  | .i64 value => .ok value
  | .i32 _ => .error .typeMismatch

private def finish (hooks : Hooks σ Args Return HostError) (result : Except HostError Return) :
    Action σ (BitVec 64) := do
  let pending ← match result with
    | .ok value => do
      let checked ← hooks.validateReturn value
      let marshaled ← hooks.marshalReturn checked
      pure (resultWord marshaled)
    | .error error => do
      let trap ← ExceptT.lift (hooks.escalate error)
      pure (.error trap)
  hooks.refillFuel
  liftExcept pending

def run (hooks : Hooks σ Args Return HostError) (args : Array (BitVec 64)) :
    Action σ (BitVec 64) := do
  let decoded ← enter hooks args
  let result ← ExceptT.lift (hooks.invoke decoded)
  hooks.traceReturn result
  let augmented ← ExceptT.lift (hooks.augment result)
  finish hooks augmented

theorem run_nullary_untraced (hooks : Hooks σ Unit Return HostError) (state : σ)
    (checkProtocol : hooks.checkProtocol = pure ())
    (traceCall : hooks.traceCall #[] = pure ())
    (decodeArgs : hooks.decodeArgs #[] = pure ())
    (traceReturn : ∀ result, hooks.traceReturn result = pure ()) :
    (run hooks #[]).run state =
      match hooks.settleFuel.run state with
      | (.error trap, next) => (.error trap, next)
      | (.ok (), next) =>
        match hooks.chargeDispatch.run next with
        | (.error trap, next) => (.error trap, next)
        | (.ok (), next) =>
          let (result, next) := hooks.invoke () next
          let (augmented, next) := hooks.augment result next
          match augmented with
          | .error error =>
            let (trap, next) := hooks.escalate error next
            let (refill, next) := hooks.refillFuel.run next
            (refill.bind (fun _ => .error trap), next)
          | .ok value =>
            match (hooks.validateReturn value).run next with
            | (.error trap, next) => (.error trap, next)
            | (.ok checked, next) =>
              match (hooks.marshalReturn checked).run next with
              | (.error trap, next) => (.error trap, next)
              | (.ok marshaled, next) =>
                let (refill, next) := hooks.refillFuel.run next
                (refill.bind (fun _ => resultWord marshaled), next) := by
  simp only [run, enter, checkProtocol, traceCall, decodeArgs, traceReturn, run_bind, run_pure]
  rcases settle : hooks.settleFuel.run state with ⟨settled, settledState⟩
  cases settled with
  | error trap => rfl
  | ok settledUnit =>
    cases settledUnit
    rcases charge : hooks.chargeDispatch.run settledState with ⟨charged, chargedState⟩
    simp only [charge]
    cases charged with
    | error trap => rfl
    | ok chargedUnit =>
      cases chargedUnit
      rcases invoke : hooks.invoke () chargedState with ⟨result, invoked⟩
      rcases augment : hooks.augment result invoked with ⟨augmented, prepared⟩
      simp only [run_lift, invoke, augment, finish]
      cases augmented with
      | error error =>
        rcases escalate : hooks.escalate error prepared with ⟨trap, escalated⟩
        rcases refill : hooks.refillFuel.run escalated with ⟨refilled, final⟩
        cases refilled <;>
          simp only [run_bind, run_lift, run_pure, run_liftExcept, escalate, refill, Except.bind]
      | ok value =>
        rcases validate : (hooks.validateReturn value).run prepared with ⟨validation, validated⟩
        simp only [run_bind, validate]
        cases validation with
        | error trap => rfl
        | ok checked =>
          rcases marshal : (hooks.marshalReturn checked).run validated with ⟨marshaling, marshaled⟩
          simp only [marshal]
          cases marshaling with
          | error trap => rfl
          | ok word =>
            rcases refill : hooks.refillFuel.run marshaled with ⟨refilled, final⟩
            cases refilled <;>
              simp only [run_pure, run_liftExcept, refill, Except.bind]

theorem run_enter_trap (hooks : Hooks σ Args Return HostError) (args : Array (BitVec 64))
    (state next : σ) (trap : Trap) (failed : (enter hooks args).run state = (.error trap, next)) :
    (run hooks args).run state = (.error trap, next) := by
  unfold run
  simp only [run_bind, failed]

theorem finish_validation_trap (hooks : Hooks σ Args Return HostError) (value : Return)
    (state next : σ) (trap : Trap)
    (failed : (hooks.validateReturn value).run state = (.error trap, next)) :
    (finish hooks (.ok value)).run state = (.error trap, next) := by
  simp only [finish, run_bind, failed]

theorem finish_marshal_trap (hooks : Hooks σ Args Return HostError) (value checked : Return)
    (state validated next : σ) (trap : Trap)
    (validation : (hooks.validateReturn value).run state = (.ok checked, validated))
    (failed : (hooks.marshalReturn checked).run validated = (.error trap, next)) :
    (finish hooks (.ok value)).run state = (.error trap, next) := by
  simp only [finish, run_bind, validation, failed]

/-- A host error reaches refill. A refill trap takes precedence over it. -/
theorem finish_host_error (hooks : Hooks σ Args Return HostError) (error : HostError)
    (state prepared next : σ) (trap : Trap) (refill : Except Trap Unit)
    (escalated : hooks.escalate error state = (trap, prepared))
    (refilled : hooks.refillFuel.run prepared = (refill, next)) :
    (finish hooks (.error error)).run state =
      ((refill.bind fun _ => .error trap), next) := by
  cases refill <;>
    simp only [finish, run_bind, run_lift, run_pure, run_liftExcept,
      escalated, refilled, Except.bind]

/-- A marshaled value of the wrong Wasm type also reaches refill. -/
theorem finish_marshaled (hooks : Hooks σ Args Return HostError) (value checked : Return)
    (marshaled : Value) (state validated prepared next : σ) (refill : Except Trap Unit)
    (validation : (hooks.validateReturn value).run state = (.ok checked, validated))
    (marshaling : (hooks.marshalReturn checked).run validated = (.ok marshaled, prepared))
    (refilled : hooks.refillFuel.run prepared = (refill, next)) :
    (finish hooks (.ok value)).run state =
      ((refill.bind fun _ => resultWord marshaled), next) := by
  cases refill <;>
    simp only [finish, run_bind, run_pure, run_liftExcept, validation, marshaling,
      refilled, Except.bind]

/-- Budget and Wasmi fuel are separate from the guest state during a host call. -/
structure MeteredState (σ : Type) where
  meter : Budget.Meter
  fuel : Budget.VmFuel
  guest : σ

private def budgetTrap : Budget.MeterError → Trap
  | .internalError => .hostError 7 7
  | .exceededLimit => .hostError 7 5

private def settle (schedule : Budget.Schedule) : Action (MeteredState σ) Unit :=
  ExceptT.mk fun state =>
    let (result, meter, fuel) := Budget.settleWasmiFuel schedule state.meter state.fuel
    (result.mapError budgetTrap, { state with meter, fuel })

private def charge (schedule : Budget.Schedule) : Action (MeteredState σ) Unit :=
  ExceptT.mk fun state =>
    let (result, meter) := Budget.bulkCharge schedule state.meter
      Budget.CostType.dispatchHostFunction 1 none
    (result.mapError budgetTrap, { state with meter })

private def refill (schedule : Budget.Schedule) : Action (MeteredState σ) Unit :=
  ExceptT.mk fun state =>
    match Budget.refillWasmiFuel schedule state.meter state.fuel with
    | .error () => (.error (.hostError 1 7), state)
    | .ok fuel => (.ok (), { state with fuel })

/-- Insert the modeled settled VM fuel, dispatch charge and VM refill operations. -/
def withBudget (schedule : Budget.Schedule) (hooks : Hooks (MeteredState σ) Args Return HostError) :
    Hooks (MeteredState σ) Args Return HostError :=
  { hooks with
    settleFuel := settle schedule
    chargeDispatch := charge schedule
    refillFuel := refill schedule }

theorem run_settlement_trap (schedule : Budget.Schedule)
    (hooks : Hooks (MeteredState σ) Args Return HostError) (args : Array (BitVec 64))
    (state checked traced : MeteredState σ) (error : Budget.MeterError)
    (meter : Budget.Meter)
    (protocol : hooks.checkProtocol.run state = (.ok (), checked))
    (trace : (hooks.traceCall args).run checked = (.ok (), traced))
    (failed : Budget.settleWasmiFuel schedule traced.meter traced.fuel =
      (.error error, meter, traced.fuel)) :
    (run (withBudget schedule hooks) args).run state =
      (.error (budgetTrap error), { traced with meter }) := by
  apply run_enter_trap
  simp only [enter, withBudget, run_bind, protocol, trace, settle, run_mk, failed, Except.mapError]

theorem run_dispatch_charge_trap (schedule : Budget.Schedule)
    (hooks : Hooks (MeteredState σ) Args Return HostError) (args : Array (BitVec 64))
    (state checked traced : MeteredState σ) (error : Budget.MeterError)
    (settled charged : Budget.Meter)
    (protocol : hooks.checkProtocol.run state = (.ok (), checked))
    (trace : (hooks.traceCall args).run checked = (.ok (), traced))
    (settlement : Budget.settleWasmiFuel schedule traced.meter traced.fuel = (.ok (), settled, {}))
    (failed : Budget.bulkCharge schedule settled Budget.CostType.dispatchHostFunction 1 none =
      (.error error, charged)) :
    (run (withBudget schedule hooks) args).run state =
      (.error (budgetTrap error), { traced with meter := charged, fuel := {} }) := by
  apply run_enter_trap
  simp only [enter, withBudget, run_bind, protocol, trace, settle, charge, run_mk,
    settlement, failed, Except.mapError]

/-- A no-argument ledger getter at an admitted protocol with tracing disabled.
The supplied result is the getter's decoded return value or host error. -/
def ledgerU32 (schedule : Budget.Schedule) (result : Except LedgerContext.Error (BitVec 32)) :
    Hooks (MeteredState σ) Unit (BitVec 32) LedgerContext.Error :=
  { checkProtocol := pure ()
    traceCall := fun _ => pure ()
    settleFuel := settle schedule
    chargeDispatch := charge schedule
    decodeArgs := fun args => if args.isEmpty then pure () else throw .typeMismatch
    invoke := fun _ => pure result
    traceReturn := fun _ => pure ()
    augment := pure
    validateReturn := pure
    marshalReturn := fun value => pure (.i64 (Value.fromU32 value))
    escalate := fun error => pure (GuestContext.errorTrap error)
    refillFuel := refill schedule }

/-- With successful resource charges, the ledger result is returned after refill.
A getter error is escalated and also goes through refill. -/
theorem ledgerU32_charged (schedule : Budget.Schedule)
    (result : Except LedgerContext.Error (BitVec 32)) (state : MeteredState σ)
    (settled charged : Budget.Meter)
    (settlement : Budget.settleWasmiFuel schedule state.meter state.fuel = (.ok (), settled, {}))
    (dispatchCharge : Budget.bulkCharge schedule settled Budget.CostType.dispatchHostFunction 1 none =
      (.ok (), charged)) :
    (run (ledgerU32 schedule result) #[]).run state =
      ((result.mapError GuestContext.errorTrap).map Value.fromU32,
        { state with meter := charged, fuel := { total := Budget.availableWasmiFuel schedule charged } }) := by
  cases result <;>
    simp only [run, ledgerU32, enter, finish, run_bind, run_lift, run_pure, run_liftExcept,
      settle, charge, refill, run_mk, state_pure, settlement, dispatchCharge, Except.mapError,
      Except.map, Array.isEmpty_empty, ite_true, Budget.refillWasmiFuel, resultWord]
  all_goals rfl

end SorobanLean.Host.ImportDispatch
