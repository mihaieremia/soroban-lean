import DefaultMethods

namespace ProductionFlow
open Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget soroban_wasmi.store
open stellar_xdr.generated.contract_cost_type

abbrev Xdr := Nat × Nat
abbrev Reply (α : Type) := core.result.Result α Xdr

def conflict : Xdr := (2,7)
def dirty : Xdr := (1,7)

/-- The shared budget access result, deliberately separate from its post-state. -/
def debit (b : Budget) (ty : ContractCostType) (n : U64) : Reply Unit :=
  if b.available then (ProductionMeter.charge b.snapshot ty n).1 else .Err conflict

def price (b : Budget) : U64 :=
  scalar ((budget b.snapshot).fuelRemaining
    (host (rate b.snapshot.cpu_insns .WasmInsnExec).const_term))

private theorem residual (T : Type) (e : Xdr) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (soroban_env_host.host.error.HostError.Insts.CoreConvertFrom
        (core.convert.FromSame soroban_env_common.error.Error)) (.Err e) = .ok (.Err e) := by
  change (do let v ← Result.ok e; Result.ok (core.result.Result.Err v : Reply T)) = _
  exact bind_ok e (fun v => Result.ok (core.result.Result.Err v : Reply T))

theorem bulk (b : Budget) (ty : ContractCostType) (n : U64) :
    b.bulk_charge ty n none = .ok (debit b ty n) := by
  cases h : b.available <;>
    simp only [Budget.bulk_charge, FlowAccess.deref, FlowAccess.borrow, h, Bool.false_eq_true,
      ↓reduceIte, Aeneas.Std.uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      FlowAccess.write, charge_refines, residual, debit, conflict]

theorem single (b : Budget) (ty : ContractCostType) :
    b.charge ty none = .ok (debit b ty 1#u64) := by
  cases h : b.available <;>
    simp only [Budget.charge, FlowAccess.deref, FlowAccess.borrow, h, Bool.false_eq_true,
      ↓reduceIte, Aeneas.Std.uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      FlowAccess.write, charge_refines, residual, debit, conflict]

theorem remaining (b : Budget) :
    b.get_wasmi_fuel_remaining = .ok (if b.available then .Ok (price b) else .Err conflict) := by
  obtain ⟨c, h, get⟩ := replenish b.snapshot
  have hc : rate b.snapshot.cpu_insns .WasmInsnExec = c := (List.getElem?_eq_some_iff.mp h).choose_spec
  cases a : b.available <;>
    simp only [Budget.get_wasmi_fuel_remaining, FlowAccess.deref, FlowAccess.borrow,
      Bool.false_eq_true, a, ↓reduceIte, Aeneas.Std.uncurry, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, FlowAccess.read, residual, conflict, price, hc, get]
end ProductionFlow
#assert_module_standard_axioms
#emit_soroban_theorem_type ProductionFlow.bulk
#emit_soroban_theorem_type ProductionFlow.single
#emit_soroban_theorem_type ProductionFlow.remaining
