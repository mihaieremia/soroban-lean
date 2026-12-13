import Access

namespace ProductionFlow
open Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget soroban_wasmi.store
open soroban_env_host.vm.fuel_refillable

abbrev Methods := FuelRefillable Fuel

/-- Only the store methods used by the default implementations are replaced.
The other fields are arbitrary. A disabled meter supplies its projected error. -/
def store (base : Methods) (disabled : Option Xdr) : Methods :=
  { base with
    fuel_consumed := fun f => do
      match disabled with
      | some e => Result.ok (.Err e)
      | none =>
        let used ← f.fuel_consumed
        Result.ok (.Ok used)
    fuel_total := fun f =>
      Result.ok (match disabled with | some e => .Err e | none => .Ok f.total)
    add_fuel := fun f n => do
      match disabled with
      | some e => Result.ok (.Err e, f)
      | none =>
        let fresh ← f.add_fuel n
        Result.ok (.Ok (), fresh)
    reset_fuel := fun f => do
      match disabled with
      | some e => Result.ok (.Err e, f)
      | none =>
        let fresh ← f.reset_fuel
        Result.ok (.Ok (), fresh) }

def methods (base : Methods) (disabled : Option Xdr) : Methods :=
  let m := store base disabled
  { m with is_clean := FuelRefillable.is_clean.default m }

def used (f : Fuel) := scalar (FuelCounter.consumed (counter f))

def clean (f : Fuel) := decide (used f = 0#u64 ∧ f.total = 0#u64)

private theorem propagate (T : Type) (e : Xdr) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame soroban_env_host.host.error.HostError) (.Err e) = .ok (.Err e) :=
  bind_ok e (fun x => Result.ok (core.result.Result.Err x : Reply T))

theorem is_clean (base : Methods) (disabled : Option Xdr) (f : Fuel) :
    (methods base disabled).is_clean f =
      .ok (match disabled with | some e => .Err e | none => .Ok (clean f)) := by
  cases disabled <;>
    simp only [methods, FuelRefillable.is_clean.default, store, consumed, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, propagate, clean, used]
  split <;> simp_all only [true_and, false_and, decide_false]

def refund (b : Budget) (disabled : Option Xdr) (f : Fuel) : Reply Unit × Fuel :=
  match disabled with
  | some e => (.Err e, f)
  | none =>
    match debit b .WasmInsnExec (used f) with
    | .Err e => (.Err e, f)
    | .Ok _ => (.Ok (), zero)

theorem returned (base : Methods) (disabled : Option Xdr) (b : Budget) (f : Fuel) :
    FuelRefillable.return_fuel_to_host.default (methods base disabled) f b =
      .ok (refund b disabled f) := by
  cases disabled <;>
    simp only [FuelRefillable.return_fuel_to_host.default, methods, store, consumed,
      bind_ok, core.result.Result.Insts.CoreOpsTry.branch, propagate,
      soroban_env_host.host.Host.Insts.Soroban_env_hostBudgetAsBudget.as_budget,
      soroban_env_host.host.Host.budget_ref, bulk, refund, used]
  cases debit b .WasmInsnExec (scalar (FuelCounter.consumed (counter f))) <;>
    simp only [bind_ok, propagate, (reset f).1]

theorem clean_zero (f : Fuel) : clean f = true ↔ f = zero := by
  constructor
  · intro h
    obtain ⟨hu, ht⟩ := of_decide_eq_true h
    cases f with
    | mk r t =>
      change t = 0#u64 at ht
      subst t
      have eq : r = 0#u64 := by
        rw [UScalar.eq_equiv_bv_eq]
        rw [UScalar.eq_equiv_bv_eq] at hu
        change 0#64 - r.bv = 0#64 at hu
        simpa using hu
      subst r
      rfl
  · rintro rfl
    rfl

def refill (b : Budget) (disabled : Option Xdr) (f : Fuel) : Reply Unit × Fuel :=
  match disabled with
  | some e => (.Err e, f)
  | none =>
    if clean f then
      if b.available then (.Ok (), ⟨price b, price b⟩)
      else (.Err conflict, f)
    else (.Err dirty, f)

theorem supplied (base : Methods) (disabled : Option Xdr) (b : Budget) (f : Fuel) :
    FuelRefillable.add_fuel_to_vm.default (methods base disabled) f b =
      .ok (refill b disabled f) := by
  cases disabled <;>
    simp only [FuelRefillable.add_fuel_to_vm.default, is_clean, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, propagate,
      soroban_env_host.host.Host.Insts.Soroban_env_hostBudgetAsBudget.as_budget,
      soroban_env_host.host.Host.budget_ref, remaining, refill]
  split
  · rename_i h
    rw [clean_zero] at h
    subst f
    cases b.available <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, methods, store, supply, propagate]
  · simp only [lift, bind_ok, soroban_env_host.host.error.Host.err]; rfl

end ProductionFlow
#assert_module_standard_axioms
#emit_soroban_theorem_type ProductionFlow.is_clean
#emit_soroban_theorem_type ProductionFlow.clean_zero
#emit_soroban_theorem_type ProductionFlow.returned
#emit_soroban_theorem_type ProductionFlow.supplied
