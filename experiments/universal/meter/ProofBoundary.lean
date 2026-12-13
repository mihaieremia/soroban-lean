import ProofCharge

namespace ProductionMeter
open Aeneas Aeneas.Std srbl_host30 SorobanLean.Host
open soroban_env_host.budget dimension soroban_wasmi.store
open stellar_xdr.generated.contract_cost_type

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def component (d : BudgetDimension) (ty : ContractCostType) : Budget.Component :=
  ⟨host (rate d ty).const_term, host (rate d ty).lin_term⟩

def request (b : BudgetImpl) (ty : ContractCostType) (n : U64) : Budget.Request :=
  ⟨component b.cpu_insns ty, component b.mem_bytes ty,
    (tracker b ty).inputs.isSome, host n, none⟩

def result : Status → Except HostError Unit
  | .Ok _ => .ok ()
  | .Err (t, c) => .error (.hostError t.toUInt32 c.toUInt32)

theorem project_after (d : BudgetDimension) (x : U64) :
    project (post d false x) = (project d).add (host x) := by
  have add : ∀ a b : U64, core.num.U64.saturating_add a b =
      scalar (Budget.saturate (a.val + b.val)) := by
    intro a b
    unfold core.num.U64.saturating_add UScalar.saturating_add
    rw [min_comm]
    rw [show UScalar.max UScalarTy.U64 = Budget.ceiling by simp [U64.max, U64.numBits, Budget.ceiling]]
    rfl
  have peak : ∀ a b : U64, host (core.cmp.impls.OrdU64.max a b) = max (host a) (host b) := by
    intro a b
    rw [← UInt64.toNat_inj, UInt64.toNat_max]
    exact core.cmp.impls.OrdU64.max_val a b
  simp only [project, post, Bool.false_eq_true, ↓reduceIte, peak, add]
  rfl

theorem over (d : BudgetDimension) (x : U64) :
    exceeded (post d false x) false =
      decide (((project d).add (host x)).net > (project d).limit) := by
  rw [← project_after]
  rfl

theorem ordinary (b : BudgetImpl) (ty : ContractCostType) (n : U64)
    (mode : b.is_in_shadow_mode = false) :
    (result (charge b ty n).1, budget (charge b ty n).2) =
      Budget.charge (budget b) (request b ty n) := by
  have h (d : BudgetDimension) : (component d ty).evaluate (host n) none =
      host (fee d ty n) := rfl
  cases a : (tracker b ty).inputs <;>
    simp only [charge, check, mode, a, Bool.not_false, Bool.true_and, Option.isSome_none,
      Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Budget.charge, request, ne_eq,
      Budget.Request.cpuAfter, Budget.Request.memoryAfter, budget, h, over,
      decide_eq_true_eq, not_true_eq_false, not_false_eq_true]
  all_goals repeat' split
  all_goals simp only [result, project_after]
  all_goals rfl

inductive Stage where
  | settlementError (code : Nat × Nat)
  | dispatchError (code : Nat × Nat)
  | enterGetter

abbrev Snapshot := Stage × BudgetImpl × Fuel

/-- Composition of extracted primitives for direct enabled store and budget access.
The dispatcher and RefCell calls are separate obligations. -/
def before (b : BudgetImpl) (f : Fuel) : Result Snapshot := do
  let used ← f.fuel_consumed
  let (s,q) ← b.charge .WasmInsnExec used none
  match s with
  | .Err e => Result.ok (.settlementError e, q, f)
  | .Ok _ =>
    let empty ← f.reset_fuel
    let (t,r) ← q.charge .DispatchHostFunction 1#u64 none
    match t with
    | .Err e => Result.ok (.dispatchError e, r, empty)
    | .Ok _ => Result.ok (.enterGetter, r, empty)

def expected (b : BudgetImpl) (f : Fuel) : Snapshot :=
  let used := scalar (FuelCounter.consumed (counter f))
  let (s,q) := charge b .WasmInsnExec used
  match s with
  | .Err e => (.settlementError e, q, f)
  | .Ok _ =>
    let (t,r) := charge q .DispatchHostFunction 1#u64
    match t with
    | .Err e => (.dispatchError e, r, zero)
    | .Ok _ => (.enterGetter, r, zero)

theorem before_refines (b : BudgetImpl) (f : Fuel) : before b f = .ok (expected b f) := by
  simp only [before, expected, consumed, bind_ok, charge_refines, (reset f).1, Aeneas.Std.uncurry]
  cases charge b .WasmInsnExec (scalar (FuelCounter.consumed (counter f))) with
  | mk s q =>
    cases s with
    | Err => rfl
    | Ok =>
      cases charge q .DispatchHostFunction 1#u64 with
      | mk t r => cases t <;> rfl

/-- Refill after a normal host result or escalation, with any intervening budget.
The early exits that bypass this operation are outside the suffix. -/
def after (b : BudgetImpl) : Result (core.result.Result Fuel (Nat × Nat)) := do
  let v ← b.get_wasmi_fuel_remaining
  match v with
  | .Err e => Result.ok (.Err e)
  | .Ok delta =>
    let out ← zero.add_fuel delta
    Result.ok (.Ok out)

theorem after_refines (b : BudgetImpl) :
    let price := host (rate b.cpu_insns .WasmInsnExec).const_term
    ∃ out, after b = .ok (.Ok out) ∧ counter out = FuelCounter.fresh (budget b) price := by
  obtain ⟨c, h, get⟩ := replenish b
  have hc : rate b.cpu_insns .WasmInsnExec = c := (List.getElem?_eq_some_iff.mp h).choose_spec
  simp only [after, get, bind_ok, supply, hc]
  exact ⟨_,rfl,rfl⟩

end ProductionMeter
#assert_module_standard_axioms
#emit_soroban_theorem_type ProductionMeter.ordinary
#emit_soroban_theorem_type ProductionMeter.before_refines
#emit_soroban_theorem_type ProductionMeter.after_refines
