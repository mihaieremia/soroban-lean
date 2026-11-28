import NativeDispatchX2.SharedHost
import NativeDispatchX2.FinalSettlement

namespace NativeDispatchX2.InvocationEntry

open Aeneas.Std
open NativeBudget.RefCellEffects (Cell Receipt readFuel)
open NativeBudget.Bridge (costType meter schedule ofMeterResult toWord)
open NativeBudget.Code.stellar_xdr.generated.contract_cost_type (ContractCostType)
open NativeFuelSettlement.Code.host.error (HostError)
open NativeWasmiFuel.Bridge (budgetCounters fromWord meteringEnabled withCallerStore)
open NativeDispatchX2.SharedHost (Caller budgetCell ledgerCell meteringState writeBudget)
open NativeDispatchX2.FinalSettlement (settlementWord)
open SorobanLean.Host
open SorobanLean.Host.Budget

abbrev Word := BitVec 64
abbrev Gate := Except Word Unit

/-- The Protocol 30 XDR discriminant for `InvokeVmFunction`. -/
def invokeVmFunction : CostType := 13

private theorem costType_invokeVmFunction :
    NativeBudget.Bridge.costType .InvokeVmFunction = invokeVmFunction := by
  apply Fin.ext
  change (IScalar.hcast .Usize
    (read_discriminant
      NativeBudget.Code.stellar_xdr.generated.contract_cost_type.ContractCostType.InvokeVmFunction : I32)).val = 13
  rw [IScalar.hcast_val_eq]
  change ((13 : Int) % (2 ^ System.Platform.numBits)).toNat = 13
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide

/-- Source-audited single charge in `Host::charge_budget` and `Budget::charge`. -/
def charge (cell : Cell) : Receipt :=
  NativeBudget.RefCellEffects.run cell .InvokeVmFunction 1#u64 none

theorem single_charge_matches (cell : Cell) (kind : ContractCostType) (input : Option U64)
    (idle : cell.borrowCount = 0) :
    let receipt := NativeBudget.RefCellEffects.run cell kind 1#u64 input
    let predicted := bulkCharge (schedule cell.contents) (meter cell.contents) (costType kind) 1 (input.map toWord)
    receipt.result = ofMeterResult predicted.1 ∧ meter receipt.cell.contents = predicted.2 ∧
      schedule receipt.cell.contents = schedule cell.contents ∧ receipt.cell.borrowCount = 0 := by
  obtain ⟨_, native, projected, costs⟩ := NativeBudget.Bridge.impl_charge_meter_projection
    cell.contents kind 1#u64 input
  have one : toWord 1#u64 = 1 := rfl
  simp only [one] at native projected
  obtain ⟨held, _, _, written, released, stored⟩ :=
    NativeBudget.RefCellEffects.charge_writes_payload_before_guard_drop cell kind 1#u64 input idle
  rw [native] at written
  have same := Result.ok_injective written
  constructor
  · exact (congrArg Prod.fst same).symm
  · exact ⟨(congrArg meter stored).trans ((congrArg meter (congrArg Prod.snd same).symm).trans projected),
      (congrArg schedule stored).trans ((congrArg schedule (congrArg Prod.snd same).symm).trans costs), released⟩

theorem charge_matches (cell : Cell) (idle : cell.borrowCount = 0) :
    let predicted := bulkCharge (schedule cell.contents) (meter cell.contents) invokeVmFunction 1 none
    (charge cell).result = ofMeterResult predicted.1 ∧
      meter (charge cell).cell.contents = predicted.2 ∧
      schedule (charge cell).cell.contents = schedule cell.contents ∧
      (charge cell).cell.borrowCount = 0 := by
  simpa only [charge, costType_invokeVmFunction, Option.map_none] using
    single_charge_matches cell .InvokeVmFunction none idle

private def errorWord (error : HostError) : Word := (settlementWord error).bv

def afterCharge {T : Type} (state : Metering.State T) : Metering.State T :=
  {state with cell := (charge state.cell).cell}

/-- With missing-as-noop disabled, preflight comprises symbol conversion,
export lookup, function conversion, and the maximum argument-count check. The second
gate is the exclusive store borrow for refill. Both gates follow the charge. -/
def enter {T : Type} (state : Metering.State T) (preflight borrowed : Gate) :
    Result (Gate × Metering.State T) := do
  let receipt := charge state.cell
  let charged := afterCharge state
  match receipt.result with
  | .Err cause => .ok (.error (errorWord (Metering.wrapBudgetError cause)), charged)
  | .Ok () =>
    match preflight with
    | .error cause => .ok (.error cause, charged)
    | .ok () =>
      match borrowed with
      | .error cause => .ok (.error cause, charged)
      | .ok () =>
        let (status, filled) ← Metering.refill charged wrapFuelError
        .ok ((match status with | .Ok () => .ok () | .Err cause => .error (errorWord cause)), filled)

theorem enter_charge_failure {T : Type} (state : Metering.State T) (preflight borrowed : Gate)
    (cause : NativeBudget.Code.host.error.HostError)
    (rejected : (charge state.cell).result = .Err cause) :
    enter state preflight borrowed =
      .ok (.error (errorWord (Metering.wrapBudgetError cause)), afterCharge state) := by
  simp [enter, rejected]

theorem enter_preflight_failure {T : Type} (state : Metering.State T) (borrowed : Gate) (cause : Word)
    (admitted : (charge state.cell).result = .Ok ()) :
    enter state (.error cause) borrowed = .ok (.error cause, afterCharge state) := by
  simp [enter, admitted]

theorem enter_borrow_failure {T : Type} (state : Metering.State T) (cause : Word)
    (admitted : (charge state.cell).result = .Ok ()) :
    enter state (.ok ()) (.error cause) = .ok (.error cause, afterCharge state) := by
  simp [enter, admitted]

private def supply (cell : Cell) : Result (core.result.Result U64 HostError) := do
  let (result, _) ← readFuel cell
  .ok (match result with | .Ok amount => .Ok amount | .Err error => .Err (Metering.wrapBudgetError error))

def dirtyFuelWord : Word := GuestError.word ⟨1, 7⟩

def disabledFuelWord : Word := GuestError.word ⟨1, 6⟩

private theorem refill_on_dirty {T : Type} (state : Metering.State T)
    (enabled : meteringEnabled state.caller.ctx.store)
    (dirty : budgetCounters state.caller.ctx.store.inner.fuel ≠ {}) :
    Metering.refill state wrapFuelError = .ok (.Err ⟨2^32 + 7⟩, state) := by
  have native := NativeFuelSettlement.Refill.caller_refill state.caller wrapFuelError (supply state.cell)
  rw [ite_eq_left enabled] at native
  change _ = (if budgetCounters state.caller.ctx.store.inner.fuel = {} then _ else _) at native
  rw [ite_eq_right dirty] at native
  have effect := congrArg (fun value => Aeneas.Std.bind value
    (fun (status, caller) => .ok (status, {state with caller}))) native
  change Metering.refill state wrapFuelError = _ at effect
  rw [effect, bind_ok]
  cases state
  rfl

private theorem refill_when_disabled {T : Type} (state : Metering.State T)
    (disabled : ¬ meteringEnabled state.caller.ctx.store) :
    Metering.refill state wrapFuelError = .ok (.Err (wrapFuelError .FuelMeteringDisabled), state) := by
  have native := NativeFuelSettlement.Refill.caller_refill state.caller wrapFuelError (supply state.cell)
  rw [ite_eq_right disabled] at native
  have effect := congrArg (fun value => Aeneas.Std.bind value
    (fun (status, caller) => .ok (status, {state with caller}))) native
  change Metering.refill state wrapFuelError = _ at effect
  rw [effect, bind_ok]

theorem enter_dirty {T : Type} (state : Metering.State T)
    (admitted : (charge state.cell).result = .Ok ())
    (enabled : meteringEnabled state.caller.ctx.store)
    (dirty : budgetCounters state.caller.ctx.store.inner.fuel ≠ {}) :
    enter state (.ok ()) (.ok ()) = .ok (.error dirtyFuelWord, afterCharge state) := by
  simp only [enter, admitted, refill_on_dirty (afterCharge state) enabled dirty, bind_ok]
  rfl

theorem enter_disabled {T : Type} (state : Metering.State T)
    (admitted : (charge state.cell).result = .Ok ()) (disabled : ¬ meteringEnabled state.caller.ctx.store) :
    enter state (.ok ()) (.ok ()) = .ok (.error disabledFuelWord, afterCharge state) := by
  simp only [enter, admitted, refill_when_disabled (afterCharge state) disabled, bind_ok]
  rfl

def quotedFuel (cell : Cell) : UInt64 :=
  availableWasmiFuel (schedule cell.contents) (meter cell.contents)

def readyCaller {T : Type} (state : Metering.State T) : Metering.State T :=
  let charged := afterCharge state
  { charged with caller := Metering.filledCaller state.caller (fromWord (quotedFuel charged.cell)) }

/-- Refill uses the native query on the charged cell and supplies exactly
its remaining fuel. The existing extracted validity checks admit zero fuel. -/
theorem enter_clean {T : Type} (state : Metering.State T)
    (admitted : (charge state.cell).result = .Ok ())
    (enabled : meteringEnabled state.caller.ctx.store) (idle : state.cell.borrowCount = 0)
    (clean : budgetCounters state.caller.ctx.store.inner.fuel = {}) :
    enter state (.ok ()) (.ok ()) = .ok (.ok (), readyCaller state) := by
  let charged := afterCharge state
  have released : charged.cell.borrowCount = 0 := (charge_matches state.cell idle).2.2.2
  have quote : NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining charged.cell =
      .ok (.Ok (fromWord (quotedFuel charged.cell))) := by
    rw [NativeBudget.Bridge.outer_fuel_result_projection, ite_eq_left released]
    exact NativeBudget.Bridge.get_wasmi_fuel_remaining_spec charged.cell.contents
  have filled := Metering.refill_enabled_clean charged wrapFuelError enabled clean
  rw [quote, bind_ok] at filled
  change Metering.refill (afterCharge state) wrapFuelError = .ok (.Ok (), readyCaller state) at filled
  simp only [enter, admitted, filled, bind_ok]
  rfl

def enterShared (caller : Caller) (preflight borrowed : Gate) : Result (Gate × Caller) := do
  let (reply, next) ← enter (meteringState caller) preflight borrowed
  let host := writeBudget caller.ctx.store.data next.cell
  .ok (reply, withCallerStore next.caller {next.caller.ctx.store with data := host})

/-- The caller at the Wasmi block boundary has the post-charge budget, zero
consumed fuel, and the quoted capacity. It retains the engine and Host/ledger
allocation identities from the original invocation. -/
theorem shared_entry_clean (caller : Caller)
    (enabled : meteringEnabled caller.ctx.store) (idle : (budgetCell caller.ctx.store.data).borrowCount = 0)
    (clean : budgetCounters caller.ctx.store.inner.fuel = {})
    (admitted : (charge (budgetCell caller.ctx.store.data)).result = .Ok ()) :
    let prior := budgetCell caller.ctx.store.data
    let predicted := bulkCharge (schedule prior.contents) (meter prior.contents) invokeVmFunction 1 none
    let nextFuel := availableWasmiFuel (schedule prior.contents) predicted.2
    ∃ final, enterShared caller (.ok ()) (.ok ()) = .ok (.ok (), final) ∧
      meter (budgetCell final.ctx.store.data).contents = predicted.2 ∧
      (budgetCell final.ctx.store.data).borrowCount = 0 ∧
      schedule (budgetCell final.ctx.store.data).contents = schedule prior.contents ∧
      budgetCounters final.ctx.store.inner.fuel = {total := nextFuel} ∧
      final.ctx.store.inner.engine = caller.ctx.store.inner.engine ∧
      NativeDispatchRc.hostLocations final.ctx.store.data = NativeDispatchRc.hostLocations caller.ctx.store.data ∧
      final.ctx.store.data.strong = caller.ctx.store.data.strong ∧
      final.ctx.store.data.payload.budget.strong = caller.ctx.store.data.payload.budget.strong ∧
      ledgerCell final.ctx.store.data = ledgerCell caller.ctx.store.data := by
  let start := meteringState caller
  let next := readyCaller start
  let updated := writeBudget caller.ctx.store.data next.cell
  let final := withCallerStore next.caller {next.caller.ctx.store with data := updated}
  obtain ⟨_, budget, costs, released⟩ := charge_matches (budgetCell caller.ctx.store.data) idle
  have receipt := enter_clean start admitted enabled idle clean
  refine ⟨final, ?_, budget, released, costs, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · rw [enterShared, receipt, bind_ok]
    rfl
  · let supplied := quotedFuel next.cell
    have quoted : supplied = availableWasmiFuel (schedule (budgetCell caller.ctx.store.data).contents)
        (bulkCharge (schedule (budgetCell caller.ctx.store.data).contents)
          (meter (budgetCell caller.ctx.store.data).contents) invokeVmFunction 1 none).2 := by
      unfold supplied quotedFuel
      change availableWasmiFuel (schedule (charge (budgetCell caller.ctx.store.data)).cell.contents)
        (meter (charge (budgetCell caller.ctx.store.data)).cell.contents) = _
      rw [budget, costs]
    change ({ consumed := supplied - supplied, total := supplied } : VmFuel) = _
    simp only [UInt64.sub_self, quoted]

end NativeDispatchX2.InvocationEntry

#audit_soroban_theorem NativeDispatchX2.InvocationEntry.single_charge_matches
#audit_soroban_theorem NativeDispatchX2.InvocationEntry.charge_matches
#audit_soroban_theorem NativeDispatchX2.InvocationEntry.enter_charge_failure
#audit_soroban_theorem NativeDispatchX2.InvocationEntry.enter_preflight_failure
#audit_soroban_theorem NativeDispatchX2.InvocationEntry.enter_borrow_failure
#audit_soroban_theorem NativeDispatchX2.InvocationEntry.enter_dirty
#audit_soroban_theorem NativeDispatchX2.InvocationEntry.enter_disabled
#audit_soroban_theorem NativeDispatchX2.InvocationEntry.enter_clean
#audit_soroban_theorem NativeDispatchX2.InvocationEntry.shared_entry_clean
