import StoreCore

namespace CallerFuel
open Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_wasmi.store soroban_wasmi.func.caller soroban_wasmi.engine

variable {T : Type}

def on (c : Caller T) : Bool := c.ctx.store.inner.engine.inner.value.config.consume_fuel

def counter (c : Caller T) : Fuel := c.ctx.store.inner.fuel

def put (c : Caller T) (f : Fuel) : Caller T :=
  { c with ctx := { store := { c.ctx.store with inner := { c.ctx.store.inner with fuel := f } } } }

def back (c post : Caller T) : Caller T := { c with ctx := post.ctx }

theorem enabled (c : Caller T) : c.ctx.store.check_fuel_metering_enabled =
    .ok (if on c then .Ok () else .Err .FuelMeteringDisabled) := by
  simp only [Store.check_fuel_metering_enabled, Store.is_fuel_metering_enabled,
    Store.engine, StoreInner.impl.engine, Engine.config,
    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, EngineInner.impl.config,
    config.Config.get_consume_fuel, bind_ok, FuelError.fuel_metering_disabled, on]
  split
  · rename_i h; simp only [h, ite_true]
  · rename_i h; simp only [h]; rfl

theorem consumed (c : Caller T) : c.fuel_consumed =
    .ok (if on c then some (ProductionFlow.used (counter c)) else none) := by
  simp only [Caller.fuel_consumed, Store.fuel_consumed, enabled, bind_ok]
  split <;> simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    ProductionMeter.consumed, bind_ok]
  rfl

theorem total (c : Caller T) : c.fuel_total =
    .ok (if on c then some (counter c).total else none) := by
  simp only [Caller.fuel_total, Store.fuel_total, enabled, bind_ok]
  split <;> simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    bind_ok]
  rfl

theorem propagate (e : FuelError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame FuelError) (.Err e) = .ok (.Err e) :=
  bind_ok e (fun x => Result.ok (core.result.Result.Err x : core.result.Result Unit FuelError))

theorem reset (c : Caller T) : c.reset_fuel =
    .ok (if on c then (.Ok (), put c zero, back c)
         else (.Err .FuelMeteringDisabled, c, back c)) := by
  simp only [Caller.reset_fuel, Store.reset_fuel, enabled, bind_ok]
  split <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, propagate, Fuel.reset_fuel] <;> rfl

theorem add (c : Caller T) (n : U64) : c.add_fuel n =
    (if on c then do
       let f ← (counter c).add_fuel n
       Result.ok (core.result.Result.Ok (), put c f, back c)
     else Result.ok (.Err .FuelMeteringDisabled, c, back c)) := by
  simp only [Caller.add_fuel, Store.add_fuel, enabled, bind_ok]
  split
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Std.bind_assoc]
    rfl
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, propagate]
    rfl

end CallerFuel
#assert_module_standard_axioms
#emit_soroban_theorem_type CallerFuel.enabled
#emit_soroban_theorem_type CallerFuel.consumed
#emit_soroban_theorem_type CallerFuel.total
#emit_soroban_theorem_type CallerFuel.reset
#emit_soroban_theorem_type CallerFuel.add
