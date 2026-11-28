import NativeWasmiFuel.Code.Funs
import SorobanLean.Host.BudgetFuel

namespace NativeWasmiFuel.Bridge

open Aeneas.Std
open Code.store (Fuel Store FuelError)
open Code.func.caller (Caller)
open SorobanLean.Host.Budget

private def toWord (x : U64) : UInt64 := ⟨x.bv⟩

def fromWord (x : UInt64) : U64 := ⟨x.toBitVec⟩

private theorem fromWord_toWord (x : U64) : fromWord (toWord x) = x := by
  cases x
  rfl

def budgetCounters (counter : Fuel) : VmFuel :=
  { consumed := toWord counter.total - toWord counter.remaining, total := toWord counter.total }

theorem fuel_consumed_matches (counter : Fuel) :
    Fuel.fuel_consumed counter = .ok (fromWord (budgetCounters counter).consumed) := by
  rfl

theorem reset_fuel_matches (counter : Fuel) :
    Fuel.reset_fuel counter = .ok { remaining := 0#u64, total := 0#u64 } := by
  rfl

theorem consume_fuel_matches (counter : Fuel) (delta : U64) :
    Fuel.consume_fuel counter delta =
      if delta.val ≤ counter.remaining.val then
        let next := fromWord (toWord counter.remaining - toWord delta)
        .ok (.Ok next, { counter with remaining := next })
      else
        .ok (.Err .OutOfFuel, counter) := by
  have checked := U64.checked_sub_bv_spec counter.remaining delta
  rw [Fuel.consume_fuel]
  cases sub : U64.checked_sub counter.remaining delta with
  | none =>
    rw [sub] at checked
    simp [lift, bind_ok, Nat.not_le.mpr checked, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some remaining =>
    rw [sub] at checked
    obtain ⟨enough, _, bits⟩ := checked
    have value : remaining = fromWord (toWord counter.remaining - toWord delta) :=
      U64.bv_eq_imp_eq _ _ bits
    simp [lift, bind_ok, enough, value, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch]

private theorem remaining_matches (counter : Fuel) :
    (budgetCounters counter).total - (budgetCounters counter).consumed = toWord counter.remaining := by
  apply UInt64.toBitVec_inj.mp
  change counter.total.bv - (counter.total.bv - counter.remaining.bv) = counter.remaining.bv
  rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc]
  simp

def observeFuelCharge (counter : Fuel) (delta : U64) : Result (Except Unit Unit × VmFuel) :=
  Aeneas.Std.bind (Fuel.consume_fuel counter delta) (fun (result, next) =>
    let status := match result with
      | .Ok _ => Except.ok ()
      | .Err _ => Except.error ()
    .ok (status, budgetCounters next))

/-- A translated Wasmi block charge updates the VM's consumed count, or
leaves both counters intact on an out-of-fuel trap. -/
theorem consume_fuel_projects (counter : Fuel) (delta : U64) :
    observeFuelCharge counter delta =
      .ok (consumeWasmiFuel (budgetCounters counter) (toWord delta)) := by
  unfold observeFuelCharge
  rw [consume_fuel_matches, consumeWasmiFuel, remaining_matches]
  have bound : toWord delta ≤ toWord counter.remaining ↔ delta.val ≤ counter.remaining.val :=
    UInt64.le_iff_toNat_le
  by_cases enough : delta.val ≤ counter.remaining.val
  · simp only [ite_eq_left enough, ite_eq_left (bound.mpr enough), bind_ok]
    have consumed : toWord counter.total -
        (toWord counter.remaining - toWord delta) =
        (toWord counter.total - toWord counter.remaining) + toWord delta := by
      apply UInt64.toBitVec_inj.mp
      change counter.total.bv - (counter.remaining.bv - delta.bv) =
        (counter.total.bv - counter.remaining.bv) + delta.bv
      rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    exact congrArg
      (fun value => Result.ok ((Except.ok (), ⟨value, toWord counter.total⟩) : Except Unit Unit × VmFuel))
      consumed
  · simp only [ite_eq_right enough, ite_eq_right (mt bound.mp enough), bind_ok]

theorem add_fuel_matches (counter : Fuel) (delta : U64) :
    Fuel.add_fuel counter delta =
      if counter.total.val + delta.val ≤ U64.max then
        .ok { remaining := fromWord (toWord counter.remaining + toWord delta),
              total := fromWord (toWord counter.total + toWord delta) }
      else .fail .panic := by
  have checked := U64.checked_add_bv_spec counter.total delta
  rw [Fuel.add_fuel]
  cases added : U64.checked_add counter.total delta with
  | none =>
    rw [added] at checked
    simp [lift, bind_ok, core.option.Option.unwrap_or_else,
      Code.store.Fuel.add_fuel.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once,
      core.fmt.rt.Argument.new_display, core.fmt.Arguments.new, Nat.not_le.mpr checked]
    change Aeneas.Std.bind (.ok ()) (fun _ => Aeneas.Std.bind (.ok ())
      (fun _ => Aeneas.Std.bind (.ok ()) (fun _ => Result.fail .panic))) = _
    simp only [bind_ok]
  | some total =>
    rw [added] at checked
    obtain ⟨fits, _, bits⟩ := checked
    have total_matches : total = fromWord (toWord counter.total + toWord delta) :=
      U64.bv_eq_imp_eq _ _ bits
    simp [lift, bind_ok, core.option.Option.unwrap_or_else, fits, total_matches]
    rfl

theorem add_fuel_clean_counter (counter : Fuel) (amount : U64) (clean : budgetCounters counter = {}) :
    Fuel.add_fuel counter amount = .ok { remaining := amount, total := amount } := by
  have totalWord : toWord counter.total = 0 := congrArg VmFuel.total clean
  have remainingWord : toWord counter.remaining = 0 := by
    have consumed := congrArg VmFuel.consumed clean
    change toWord counter.total - toWord counter.remaining = 0 at consumed
    rw [totalWord] at consumed
    have cancelled := congrArg (fun value => value + toWord counter.remaining) consumed
    simpa only [UInt64.sub_add_cancel, UInt64.zero_add] using cancelled.symm
  have totalZero : counter.total = 0#u64 := by
    rw [← fromWord_toWord counter.total, totalWord]
    rfl
  have fits : counter.total.val + amount.val ≤ U64.max := by
    rw [totalZero, U64.max_eq]
    have bound := amount.bv.isLt
    change amount.val < 2^64 at bound
    change 0 + amount.val ≤ _
    omega
  rw [add_fuel_matches, ite_eq_left fits, totalWord, remainingWord]
  simp [fromWord_toWord]

theorem refill_clean_counter (counter : Fuel) (schedule : Schedule) (meter : Meter)
    (clean : budgetCounters counter = {}) :
    Fuel.add_fuel counter (fromWord (availableWasmiFuel schedule meter)) =
      .ok { remaining := fromWord (availableWasmiFuel schedule meter),
            total := fromWord (availableWasmiFuel schedule meter) } :=
  add_fuel_clean_counter counter _ clean

/-- Metering follows the engine configuration stored alongside the counters. -/
def meteringEnabled {T : Type} (state : Store T) : Bool :=
  state.inner.engine.inner.config.consume_fuel

private theorem check_metering {T : Type} (state : Store T) :
    Store.check_fuel_metering_enabled state =
      .ok (if meteringEnabled state then .Ok () else .Err .FuelMeteringDisabled) := by
  have gate : Store.is_fuel_metering_enabled state = .ok (meteringEnabled state) := by
    rw [Store.is_fuel_metering_enabled, Store.engine, Code.store.StoreInner.impl.engine,
      bind_ok, Code.engine.Engine.config, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
      bind_ok, Code.engine.EngineInner.impl.config, bind_ok,
      Code.engine.config.Config.get_consume_fuel]
    rfl
  rw [Store.check_fuel_metering_enabled, gate, bind_ok]
  cases meteringEnabled state <;> simp [FuelError.fuel_metering_disabled, bind_ok]

def withFuel {T : Type} (state : Store T) (counter : Fuel) : Store T :=
  { state with inner := { state.inner with fuel := counter } }

theorem store_reset_fuel_matches {T : Type} (state : Store T) :
    Store.reset_fuel state =
      .ok (if meteringEnabled state then
          (.Ok (), withFuel state { remaining := 0#u64, total := 0#u64 })
        else (.Err .FuelMeteringDisabled, state)) := by
  by_cases enabled : meteringEnabled state <;>
    simp [Store.reset_fuel, check_metering, enabled, bind_ok, reset_fuel_matches, withFuel,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem store_add_fuel_matches {T : Type} (state : Store T) (delta : U64) :
    Store.add_fuel state delta =
      if meteringEnabled state then
        (do
          let counter ← Fuel.add_fuel state.inner.fuel delta
          Result.ok (.Ok (), withFuel state counter))
      else .ok (.Err .FuelMeteringDisabled, state) := by
  by_cases enabled : meteringEnabled state <;>
    simp [Store.add_fuel, check_metering, enabled, bind_ok, withFuel,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Wasmi exposes the consumed counter only with fuel metering enabled. -/
theorem store_fuel_consumed_matches {T : Type} (state : Store T) :
    Store.fuel_consumed state =
      .ok (if meteringEnabled state then some (fromWord (budgetCounters state.inner.fuel).consumed)
        else none) := by
  by_cases enabled : meteringEnabled state <;>
    simp [Store.fuel_consumed, check_metering, enabled, bind_ok, fuel_consumed_matches,
      core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- The supplied total stays visible when all supplied fuel is still unspent. -/
theorem store_fuel_total_matches {T : Type} (state : Store T) :
    Store.fuel_total state =
      .ok (if meteringEnabled state then some (fromWord (budgetCounters state.inner.fuel).total)
        else none) := by
  by_cases enabled : meteringEnabled state <;>
    simp [Store.fuel_total, check_metering, enabled, bind_ok, budgetCounters, fromWord_toWord,
      core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

def withCallerStore {T : Type} (caller : Caller T) (state : Store T) : Caller T :=
  { caller with ctx := { store := state } }

theorem caller_fuel_consumed_matches {T : Type} (caller : Caller T) :
    Caller.fuel_consumed caller = Store.fuel_consumed caller.ctx.store := rfl

theorem caller_fuel_total_matches {T : Type} (caller : Caller T) :
    Caller.fuel_total caller = Store.fuel_total caller.ctx.store := rfl

/-- Wasmi gives the caller its updated store and retains the caller metadata. -/
theorem caller_add_fuel_matches {T : Type} (caller : Caller T) (delta : U64) :
    Caller.add_fuel caller delta = (do
      let (result, updated) ← Store.add_fuel caller.ctx.store delta
      .ok (result, withCallerStore caller updated,
        fun caller' => withCallerStore caller caller'.ctx.store)) := by
  rfl

theorem caller_reset_fuel_matches {T : Type} (caller : Caller T) :
    Caller.reset_fuel caller = (do
      let (result, updated) ← Store.reset_fuel caller.ctx.store
      .ok (result, withCallerStore caller updated,
        fun caller' => withCallerStore caller caller'.ctx.store)) := by
  rfl

end NativeWasmiFuel.Bridge
