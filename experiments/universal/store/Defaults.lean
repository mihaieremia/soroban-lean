import Alignment

namespace CallerFuel
open Aeneas Aeneas.Std srbl_host30 ProductionFlow
open soroban_env_host.budget soroban_wasmi.store soroban_wasmi.func.caller soroban_env_host.host
open soroban_env_host.vm.fuel_refillable
open CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable
set_option linter.concreteInstances false

variable [p : StoreProjection] (src : FuelRefillable C) (base : Methods) (c : C) (e : Xdr)
    (conversion : on c = false → p.convert .FuelMeteringDisabled = .ok e)

def unpack (c : C) (v : Result (Reply Unit × Fuel)) : Result (Reply Unit × C) := do
  let out ← v
  Result.ok (out.1, put c out.2)

def direct (src : FuelRefillable C) : FuelRefillable C :=
  {src with fuel_consumed := fuel_consumed, fuel_total := fuel_total,
            reset_fuel := fun c => do
              let out ← reset_fuel c
              Result.ok (out.1, out.2.1)
            add_fuel := fun c n => do
              let out ← add_fuel c n
              Result.ok (out.1, out.2.1)}

def installed (src : FuelRefillable C) : FuelRefillable C :=
  {direct src with is_clean := FuelRefillable.is_clean.default (direct src)}

include conversion

theorem clean_eq :
    (installed src).is_clean c = (methods base (disabled c e)).is_clean (counter c) := by
  simp only [installed, FuelRefillable.is_clean.default, direct, methods,
    read_used base c e conversion, read_total base c e conversion]

theorem settle_eq (b : Budget) :
    FuelRefillable.return_fuel_to_host.default (installed src) c b =
    unpack c (FuelRefillable.return_fuel_to_host.default (methods base (disabled c e)) (counter c) b) := by
  simp only [FuelRefillable.return_fuel_to_host.default, installed, direct, methods, unpack,
    read_used base c e conversion, write_reset base c e conversion, Std.bind_assoc, bind_ok, write]
  congr 1
  funext r
  congr 1
  funext cf
  cases cf <;> simp only [Std.bind_assoc, bind_ok]
  all_goals try rfl
  repeat
    first | (congr 1; funext x) | (split <;> simp only [Std.bind_assoc, bind_ok]; rfl)

theorem replenish_eq (b : Budget) :
    FuelRefillable.add_fuel_to_vm.default (installed src) c b =
    unpack c (FuelRefillable.add_fuel_to_vm.default (methods base (disabled c e)) (counter c) b) := by
  simp only [FuelRefillable.add_fuel_to_vm.default, clean_eq src base c e conversion]
  simp only [
    installed, direct, methods, unpack, write_add base c e conversion, Std.bind_assoc, bind_ok, write]
  repeat
    first | (congr 1; funext x) | split
  all_goals simp only [Std.bind_assoc, bind_ok]
  all_goals try rfl
  repeat
    first | (congr 1; funext x) | (split <;> simp only [Std.bind_assoc, bind_ok]; rfl)

end CallerFuel
#assert_module_standard_axioms
#emit_soroban_theorem_type CallerFuel.clean_eq
#emit_soroban_theorem_type CallerFuel.settle_eq
#emit_soroban_theorem_type CallerFuel.replenish_eq
