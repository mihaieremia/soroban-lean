import HostMethods

namespace CallerFuel
set_option linter.concreteInstances false
open Aeneas Aeneas.Std srbl_host30 ProductionFlow
open soroban_wasmi.store soroban_wasmi.func.caller soroban_env_host.host
open soroban_env_host.vm.fuel_refillable

abbrev C := Caller Host

def disabled (c : C) (e : Xdr) : Option Xdr := if on c then none else some e

def write (c : C) (out : Reply Unit × Fuel) := (out.1, put c out.2, back c)

variable [p : StoreProjection] (base : Methods) (c : C) (e : Xdr)
    (conversion : on c = false → p.convert .FuelMeteringDisabled = .ok e)

include conversion

theorem read_used :
    CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.fuel_consumed c =
    (store base (disabled c e)).fuel_consumed (counter c) := by
  simp only [CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.fuel_consumed,
    consumed, bind_ok, disabled, store]
  cases h : on c <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    core.option.Option.ok_or_else, bind_ok, ProductionMeter.consumed]
  · have hc : FuelRefillableCallerAHost.fuel_consumed.closure.Insts.CoreOpsFunctionFnOnceTupleHostError.call_once
        () () = .ok e := conversion h
    simp only [hc, bind_ok]
    rfl
  · rfl

theorem read_total :
    CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.fuel_total c =
    (store base (disabled c e)).fuel_total (counter c) := by
  simp only [CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.fuel_total,
    total, bind_ok, disabled, store]
  cases h : on c <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    core.option.Option.ok_or_else, bind_ok]
  · have hc : FuelRefillableCallerAHost.fuel_total.closure.Insts.CoreOpsFunctionFnOnceTupleHostError.call_once
        () () = .ok e := conversion h
    simp only [hc, bind_ok]
    rfl
  · rfl

theorem write_reset :
    CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.reset_fuel c =
    (do let out ← (store base (disabled c e)).reset_fuel (counter c)
        Result.ok (write c out)) := by
  simp only [CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.reset_fuel,
    reset, disabled, store]
  cases h : on c <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_ok,
    core.result.Result.map_err, Fuel.reset_fuel]
  · change (do
      let r ← (do
        let mapped ← p.convert .FuelMeteringDisabled
        Result.ok (core.result.Result.Err mapped : Reply Unit))
      Result.ok (r, c, back c)) = _
    simp only [conversion h, Std.bind_tc_ok]
    rfl
  · exact bind_ok (core.result.Result.Ok () : Reply Unit)
      (fun r => Result.ok (r, put c ProductionMeter.zero, back c))

theorem write_add (n : U64) :
    CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.add_fuel c n =
    (do let out ← (store base (disabled c e)).add_fuel (counter c) n
        Result.ok (write c out)) := by
  simp only [CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.add_fuel,
    add, disabled, store]
  cases h : on c <;> simp only [Bool.false_eq_true, ite_false, ite_true, bind_ok,
    core.result.Result.map_err, Std.bind_assoc]
  · change (do
      let r ← (do
        let mapped ← p.convert .FuelMeteringDisabled
        Result.ok (core.result.Result.Err mapped : Reply Unit))
      Result.ok (r, c, back c)) = _
    simp only [conversion h, Std.bind_tc_ok]
    rfl
  · congr 1
    funext f
    exact bind_ok (core.result.Result.Ok () : Reply Unit)
      (fun r => Result.ok (r, put c f, back c))

end CallerFuel
#assert_module_standard_axioms
#emit_soroban_theorem_type CallerFuel.read_used
#emit_soroban_theorem_type CallerFuel.read_total
#emit_soroban_theorem_type CallerFuel.write_add
#emit_soroban_theorem_type CallerFuel.write_reset
