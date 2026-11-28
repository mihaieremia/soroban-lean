import NativeU256Abi
import NativeDispatchX2.Metering
import NativeDispatchFuelError
import SorobanLean.ProofAudit

namespace NativeU256Dispatch

open Aeneas.Std
open NativeFuelSettlement.Code.host.error (HostError)
open NativeWasmiFuel.Code.func.caller (Caller)
open NativeWasmiFuel.Code.store (FuelError)
open NativeU256Host (Variant Word)
open SorobanLean.Wasm (Trap)

structure State (T : Type) where
  caller : Caller T
  abi : NativeU256Abi.State

def State.metering {T : Type} (state : State T) : NativeDispatchX2.Metering.State T :=
  ⟨state.caller, state.abi.host.budget⟩

def State.withMetering {T : Type} (state : State T) (metered : NativeDispatchX2.Metering.State T) : State T :=
  { caller := metered.caller, abi := { state.abi with host := { state.abi.host with budget := metered.cell } } }

def wrapFuelError : FuelError → HostError
  | .FuelMeteringDisabled => ⟨NativeDispatchFuelError.receiptCode .fuelMeteringDisabled⟩
  | .OutOfFuel => ⟨NativeDispatchFuelError.receiptCode .outOfFuel⟩

def fuelTrap (error : HostError) : Trap :=
  .hostError (UInt32.ofNat (error.code / 2^32)) (UInt32.ofNat error.code)

def entryTrap : NativeDispatchX2.Metering.EntryError → Trap
  | .settlement error => fuelTrap error
  | .dispatch trap => trap

/-- The nullable import has a lower bound of 26. Its ledger query is a
read-only projection of the caller's live Host. -/
def guard (variant : Variant) (protocol : Except Trap UInt32) : Except Trap Unit :=
  match variant with
  | .trapping => .ok ()
  | .nullable => do
    let version ← protocol
    if version < 26 then .error (.hostError 2 1) else .ok ()

inductive BodyResult where
  | abort (trap : Trap)
  | pending (result : Except Trap Word)

def BodyResult.erase : BodyResult → Except Trap Word
  | .abort trap => .error trap
  | .pending result => result

/-- Early argument or return-arm traps bypass refill. A Host error is boxed
as a pending trap before fuel is added back to Wasmi. -/
def classify (variant : Variant) (lhs rhs : Word) (state : NativeU256Abi.State) :
    BodyResult × NativeU256Abi.State :=
  match (NativeU256Abi.operand lhs).run state with
  | (.error trap, next) => (.abort trap, next)
  | (.ok left, next) =>
    match (NativeU256Abi.operand rhs).run next with
    | (.error trap, next) => (.abort trap, next)
    | (.ok right, next) =>
      match (NativeU256Host.add variant left right).run next.host with
      | (.error trap, host) => (.pending (.error trap), { next with host })
      | (.ok value, host) =>
        match (NativeU256Abi.returnValue value).run { next with host } with
        | (.error trap, final) => (.abort trap, final)
        | (.ok result, final) => (.pending (.ok result), final)

def recover {T : Type} : Option (Caller T) → Except Trap (Caller T)
  | some caller => .ok caller
  | none => .error (.hostError 2 7)

def finish {T : Type} (body : BodyResult) (state : State T) :
    Result (Except Trap Word × State T) := do
  match body with
  | .abort trap => .ok (.error trap, state)
  | .pending pending =>
    match recover (some state.caller) with
    | .error trap => .ok (.error trap, state)
    | .ok caller =>
      let (status, metered) ← NativeDispatchX2.Metering.refill ⟨caller, state.abi.host.budget⟩ wrapFuelError
      .ok (match status with
        | .Ok () => (pending, state.withMetering metered)
        | .Err error => (.error (fuelTrap error), state.withMetering metered))

def run {T : Type} (variant : Variant) (lhs rhs : Word) (protocol : Except Trap UInt32)
    (state : State T) : Result (Except Trap Word × State T) := do
  match guard variant protocol with
  | .error trap => .ok (.error trap, state)
  | .ok () =>
    let entry ← NativeDispatchX2.Metering.enter state.metering wrapFuelError
    let admitted := state.withMetering entry.next
    match entry.result with
    | .error error => .ok (.error (entryTrap error), admitted)
    | .ok () =>
      let (result, abi) := classify variant lhs rhs admitted.abi
      finish result { admitted with abi }

theorem guard_at_protocol30 (variant : Variant) :
    guard variant (.ok 30) = .ok () := by cases variant <;> rfl

theorem guard_rejects_nullable (version : UInt32) (old : version < 26) :
    guard .nullable (.ok version) = .error (.hostError 2 1) := by
  simp [guard, old]

theorem classify_erases (variant : Variant) (lhs rhs : Word) (state : NativeU256Abi.State) :
    let (body, next) := classify variant lhs rhs state
    (body.erase, next) = (NativeU256Abi.addBody variant lhs rhs).run state := by
  simp only [NativeU256Abi.add_body_order, classify]
  cases (NativeU256Abi.operand lhs).run state with
  | mk left first => cases left with
    | error trap => rfl
    | ok left =>
      dsimp only
      cases (NativeU256Abi.operand rhs).run first with
      | mk right second => cases right with
        | error trap => rfl
        | ok right =>
          dsimp only
          cases (NativeU256Host.add variant left right).run second.host with
          | mk result host => cases result with
            | error trap => rfl
            | ok result =>
              dsimp only
              cases (NativeU256Abi.returnValue result).run { second with host } with
              | mk returned final => cases returned <;> rfl

theorem classify_host_error (variant : Variant) (lhs rhs left right : Word)
    (state first second : NativeU256Abi.State) (host : NativeU256Host.State) (trap : Trap)
    (leftArg : (NativeU256Abi.operand lhs).run state = (.ok left, first))
    (rightArg : (NativeU256Abi.operand rhs).run first = (.ok right, second))
    (invoked : (NativeU256Host.add variant left right).run second.host = (.error trap, host)) :
    classify variant lhs rhs state = (.pending (.error trap), { second with host }) := by
  simp [classify, leftArg, rightArg, invoked]

theorem classify_return_trap (variant : Variant) (lhs rhs left right value : Word)
    (state first second final : NativeU256Abi.State) (host : NativeU256Host.State) (trap : Trap)
    (leftArg : (NativeU256Abi.operand lhs).run state = (.ok left, first))
    (rightArg : (NativeU256Abi.operand rhs).run first = (.ok right, second))
    (invoked : (NativeU256Host.add variant left right).run second.host = (.ok value, host))
    (failedReturn : (NativeU256Abi.returnValue value).run { second with host } = (.error trap, final)) :
    classify variant lhs rhs state = (.abort trap, final) := by
  simp [classify, leftArg, rightArg, invoked, failedReturn]

theorem recover_admitted_caller {T : Type} (caller : Caller T) :
    recover (some caller) = .ok caller := rfl

theorem guard_failure_skips_metering {T : Type} (variant : Variant) (lhs rhs : Word)
    (protocol : Except Trap UInt32) (state : State T) (trap : Trap)
    (failure : guard variant protocol = .error trap) :
    run variant lhs rhs protocol state = .ok (.error trap, state) := by
  simp [run, failure]

theorem entry_failure_stops {T : Type} (variant : Variant) (lhs rhs : Word)
    (protocol : Except Trap UInt32) (state : State T) (entry : NativeDispatchX2.Metering.EntryReceipt T)
    (passed : guard variant protocol = .ok ())
    (entered : NativeDispatchX2.Metering.enter state.metering wrapFuelError = .ok entry)
    (rejected : entry.result = .error error) :
    run variant lhs rhs protocol state =
      .ok (.error (entryTrap error), state.withMetering entry.next) := by
  simp [run, passed, entered, rejected]

theorem run_after_entry {T : Type} (variant : Variant) (lhs rhs : Word)
    (protocol : Except Trap UInt32) (state : State T) (entry : NativeDispatchX2.Metering.EntryReceipt T)
    (passed : guard variant protocol = .ok ())
    (entered : NativeDispatchX2.Metering.enter state.metering wrapFuelError = .ok entry)
    (success : entry.result = .ok ()) :
    let admitted := state.withMetering entry.next
    let classified := classify variant lhs rhs admitted.abi
    run variant lhs rhs protocol state = finish classified.1 { admitted with abi := classified.2 } := by
  simp only [run, passed, entered, bind_ok, success]
  cases classify variant lhs rhs (state.withMetering entry.next).abi
  rfl

theorem finish_abort_skips_refill {T : Type} (state : State T) (trap : Trap) :
    finish (.abort trap) state = .ok (.error trap, state) := rfl

/-- Refill uses the cell after operand validation, Host execution and return
publication. Its error supersedes both success and pending Host traps. -/
theorem finish_reads_live_cell {T : Type} (state : State T) (pending : Except Trap Word)
    (enabled : NativeWasmiFuel.Bridge.meteringEnabled state.caller.ctx.store)
    (clean : NativeWasmiFuel.Bridge.budgetCounters state.caller.ctx.store.inner.fuel = {}) :
    finish (.pending pending) state =
      Aeneas.Std.bind (NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining state.abi.host.budget)
        (fun status => match status with
          | .Ok amount => .ok (pending, { state with caller := NativeDispatchX2.Metering.filledCaller state.caller amount })
          | .Err error => .ok (.error (fuelTrap (NativeDispatchX2.Metering.wrapBudgetError error)), state)) := by
  have refill := NativeDispatchX2.Metering.refill_enabled_clean state.metering wrapFuelError enabled clean
  simp only [finish, recover]
  change Aeneas.Std.bind (NativeDispatchX2.Metering.refill state.metering wrapFuelError) _ = _
  rw [refill, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind _)
  funext status
  cases state with
  | mk caller abi =>
    cases abi with
    | mk host relative =>
      cases host
      cases status <;> simp only [bind_ok, State.metering, State.withMetering] <;> rfl

theorem run_admitted_reads_post_body_budget {T : Type} (variant : Variant) (lhs rhs : Word)
    (state : State T) (enabled : NativeWasmiFuel.Bridge.meteringEnabled state.caller.ctx.store)
    (settled : (NativeDispatchX2.Metering.settlementReceipt state.metering).result = .Ok ())
    (charged : (NativeBudget.DispatchCharge.run (NativeDispatchX2.Metering.settlementReceipt state.metering).cell).1
      = .ok ()) :
    let settlement := NativeDispatchX2.Metering.settlementReceipt state.metering
    let charge := (NativeBudget.DispatchCharge.run settlement.cell).2
    let caller := NativeDispatchX2.Metering.resetCaller state.caller
    let initial := state.withMetering ⟨caller, charge.cell⟩
    let classified := classify variant lhs rhs initial.abi
    let terminal := { initial with abi := classified.2 }
    run variant lhs rhs (.ok 30) state = match classified.1 with
      | .abort trap => .ok (.error trap, terminal)
      | .pending pending =>
        Aeneas.Std.bind (NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining terminal.abi.host.budget)
          (fun status => match status with
            | .Ok amount => .ok (pending, { terminal with caller := NativeDispatchX2.Metering.filledCaller caller amount })
            | .Err error => .ok (.error (fuelTrap (NativeDispatchX2.Metering.wrapBudgetError error)), terminal)) := by
  let charge := (NativeBudget.DispatchCharge.run (NativeDispatchX2.Metering.settlementReceipt state.metering).cell).2
  let caller := NativeDispatchX2.Metering.resetCaller state.caller
  let entry : NativeDispatchX2.Metering.EntryReceipt T :=
    ⟨.ok (), ⟨caller, charge.cell⟩, some (NativeDispatchX2.Metering.settlementReceipt state.metering), some charge⟩
  have entered : NativeDispatchX2.Metering.enter state.metering wrapFuelError = .ok entry :=
    NativeDispatchX2.Metering.enter_success state.metering wrapFuelError enabled settled charged
  rw [run_after_entry variant lhs rhs (.ok 30) state entry (guard_at_protocol30 variant) entered rfl]
  let initial := state.withMetering ⟨caller, charge.cell⟩
  let classified := classify variant lhs rhs initial.abi
  let terminal := { initial with abi := classified.2 }
  change finish classified.1 terminal = (match classified.1 with
    | .abort trap => .ok (.error trap, terminal)
    | .pending pending =>
      Aeneas.Std.bind (NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining terminal.abi.host.budget)
        (fun status => match status with
          | .Ok amount => .ok (pending, { terminal with caller := NativeDispatchX2.Metering.filledCaller caller amount })
          | .Err error => .ok (.error (fuelTrap (NativeDispatchX2.Metering.wrapBudgetError error)), terminal)))
  dsimp only [terminal]
  cases classified with
  | mk body abi =>
    cases body with
    | abort trap => exact finish_abort_skips_refill { initial with abi } trap
    | pending result =>
      exact finish_reads_live_cell { initial with abi } result enabled
        (NativeDispatchX2.Metering.resetCaller_effects state.caller).1

end NativeU256Dispatch

#audit_soroban_theorem NativeU256Dispatch.guard_at_protocol30
#audit_soroban_theorem NativeU256Dispatch.guard_rejects_nullable
#audit_soroban_theorem NativeU256Dispatch.classify_erases
#audit_soroban_theorem NativeU256Dispatch.classify_host_error
#audit_soroban_theorem NativeU256Dispatch.classify_return_trap
#audit_soroban_theorem NativeU256Dispatch.recover_admitted_caller
#audit_soroban_theorem NativeU256Dispatch.guard_failure_skips_metering
#audit_soroban_theorem NativeU256Dispatch.entry_failure_stops
#audit_soroban_theorem NativeU256Dispatch.run_after_entry
#audit_soroban_theorem NativeU256Dispatch.finish_abort_skips_refill
#audit_soroban_theorem NativeU256Dispatch.finish_reads_live_cell
#audit_soroban_theorem NativeU256Dispatch.run_admitted_reads_post_body_budget
