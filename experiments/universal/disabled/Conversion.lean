import DisabledPath
import Defaults
import SorobanLean.Host.GuestAbi

namespace DisabledMeter
open Aeneas Aeneas.Std SorobanLean.Host DisabledExtract
open soroban_env_common.val soroban_env_common.error
open soroban_env_host.vm.fuel_refillable

theorem packed :
    Error.Insts.CoreConvertFromError.from (.Store .FuelMeteringDisabled) =
      .ok 25769804035#u64 := by
  simp only [Error.Insts.CoreConvertFromError.from, DisabledExtract.soroban_env_common.error.Error.from_type_and_code,
    Error.from_major_minor, Val.from_major_minor_and_tag, Val.from_body_and_tag, TAG_BITS, MINOR_BITS,
    lift, bind_ok, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
    UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true]
  rfl

theorem host (D : Type) :
    FuelRefillableCallerAHost.fuel_consumed.closure.Insts.CoreOpsFunctionFnOnceTupleHostError.call_once
        (D := D) () () = .ok ⟨25769804035#u64, none⟩ := by
  simp only [FuelRefillableCallerAHost.fuel_consumed.closure.Insts.CoreOpsFunctionFnOnceTupleHostError.call_once,
    DisabledExtract.soroban_env_host.host.error.HostError.Insts.CoreConvertFrom.from, core.convert.IntoFrom.into,
    packed, bind_ok]

abbrev projection : srbl_host30.StoreProjection := ⟨fun fe => do
  let word ← Error.Insts.CoreConvertFromError.from (.Store fe)
  match GuestAbi.immediate word.bv with
  | .ok (.error e) => Result.ok (e.kind.toNat, e.code.toNat)
  | _ => Result.fail .panic⟩

theorem projected : projection.convert .FuelMeteringDisabled = .ok (1, 6) := by
  unfold projection
  dsimp only
  rw [packed]
  simp only [bind_ok]
  rfl

theorem excluded : projection.convert .OutOfFuel = .fail .panic := by
  unfold projection
  dsimp only
  simp only [Error.Insts.CoreConvertFromError.from, bind_fail]

end DisabledMeter

namespace DisabledMeter
open Aeneas Aeneas.Std srbl_host30 ProductionFlow CallerFuel
open soroban_wasmi.func.caller soroban_env_host.vm.fuel_refillable
local instance : StoreProjection := projection
variable (base : Methods) (c : C)

theorem read_used :
    CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.fuel_consumed c =
    (store base (disabled c (1, 6))).fuel_consumed (counter c) :=
  CallerFuel.read_used base c (1, 6) (fun _ => projected)

theorem read_total :
    CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.fuel_total c =
    (store base (disabled c (1, 6))).fuel_total (counter c) :=
  CallerFuel.read_total base c (1, 6) (fun _ => projected)

theorem write_reset :
    CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.reset_fuel c =
    (do let out ← (store base (disabled c (1, 6))).reset_fuel (counter c)
        Result.ok (write c out)) :=
  CallerFuel.write_reset base c (1, 6) (fun _ => projected)

theorem write_add (n : U64) :
    CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable.add_fuel c n =
    (do let out ← (store base (disabled c (1, 6))).add_fuel (counter c) n
        Result.ok (write c out)) :=
  CallerFuel.write_add base c (1, 6) (fun _ => projected) n

open soroban_env_host.budget
variable (src : FuelRefillable C)

theorem clean_eq :
    (installed src).is_clean c = (methods base (disabled c (1, 6))).is_clean (counter c) :=
  CallerFuel.clean_eq src base c (1, 6) (fun _ => projected)

theorem settle_eq (b : Budget) :
    FuelRefillable.return_fuel_to_host.default (installed src) c b =
    unpack c (FuelRefillable.return_fuel_to_host.default (methods base (disabled c (1, 6))) (counter c) b) :=
  CallerFuel.settle_eq src base c (1, 6) (fun _ => projected) b

theorem replenish_eq (b : Budget) :
    FuelRefillable.add_fuel_to_vm.default (installed src) c b =
    unpack c (FuelRefillable.add_fuel_to_vm.default (methods base (disabled c (1, 6))) (counter c) b) :=
  CallerFuel.replenish_eq src base c (1, 6) (fun _ => projected) b

end DisabledMeter
#assert_module_standard_axioms
#emit_soroban_theorem_type DisabledMeter.packed
#emit_soroban_theorem_type DisabledMeter.host
#emit_soroban_theorem_type DisabledMeter.excluded
#emit_soroban_theorem_type DisabledMeter.projected
#emit_soroban_theorem_type DisabledMeter.read_used
#emit_soroban_theorem_type DisabledMeter.read_total
#emit_soroban_theorem_type DisabledMeter.write_add
#emit_soroban_theorem_type DisabledMeter.write_reset
#emit_soroban_theorem_type DisabledMeter.clean_eq
#emit_soroban_theorem_type DisabledMeter.settle_eq
#emit_soroban_theorem_type DisabledMeter.replenish_eq
