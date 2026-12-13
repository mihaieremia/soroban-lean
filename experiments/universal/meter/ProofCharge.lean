import ProofFuel

namespace ProductionMeter
open Aeneas Aeneas.Std srbl_host30 SorobanLean.Host
open soroban_env_host.budget dimension
open stellar_xdr.generated.contract_cost_type

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def rate (d : BudgetDimension) (ty : ContractCostType) : model.MeteredCostComponent :=
  d.cost_models.to_slice.val[(index ty).val]'(by
    have length : d.cost_models.to_slice.val.length = 95 := by simp
    rw [length]; exact index_lt ty)

def fee (d : BudgetDimension) (ty : ContractCostType) (n : U64) : U64 :=
  scalar (Budget.saturate ((rate d ty).const_term.val * n.val))

def post (d : BudgetDimension) (shadow : Bool) (x : U64) : BudgetDimension :=
  if shadow then { d with shadow_net_count := core.num.U64.saturating_add d.shadow_net_count x }
  else
    let used := core.num.U64.saturating_add d.net_count x
    { d with net_count := used, peak_count := core.cmp.impls.OrdU64.max d.peak_count used }

def exceeded (d : BudgetDimension) (shadow : Bool) : Bool :=
  if shadow then decide (d.shadow_net_count > d.shadow_limit)
  else decide (d.net_count > d.limit)

abbrev Status := core.result.Result Unit (Nat × Nat)

def check (d : BudgetDimension) (sh : Bool) : Status :=
  if exceeded d sh then .Err (7,5) else .Ok ()

theorem debit (d : BudgetDimension) (ty : ContractCostType) (n : U64) (cpu sh : Bool) :
    d.charge ty n none cpu sh =
      .ok (.Ok (fee d ty n), post d sh (fee d ty n)) := by
  obtain ⟨c, h, get⟩ := lookup d ty
  have hc : rate d ty = c := (List.getElem?_eq_some_iff.mp h).choose_spec
  cases sh <;> simp only [BudgetDimension.charge, get, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    model.MeteredCostComponent.Insts.Soroban_env_hostBudgetModelHostCostModel.evaluate,
    core.num.U64.saturating_mul, lift, Bool.false_eq_true, ↓reduceIte, fee, hc, post] <;> rfl

theorem limit (d : BudgetDimension) (sh : Bool) :
    d.check_budget_limit sh = .ok (check d sh) := by
  cases sh <;> simp only [BudgetDimension.check_budget_limit, Bool.false_eq_true,
    ↓reduceIte, bind_ok, check, exceeded] <;> split <;>
    simp only [core.convert.IntoFrom.into,
      soroban_env_host.host.error.HostError.Insts.CoreConvertFrom.from,
      soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from,
      soroban_env_common.error.Error.from_type_and_code, bind_ok] <;> rfl

def tracker (b : BudgetImpl) (ty : ContractCostType) : CostTracker :=
  b.tracker.cost_trackers.to_slice.val[(index ty).val]'(by
    have length : b.tracker.cost_trackers.to_slice.val.length = 95 := by simp
    rw [length]; exact index_lt ty)

def write (b : BudgetImpl) (ty : ContractCostType) (t : CostTracker) : BudgetTracker :=
  let a := b.tracker.cost_trackers
  { b.tracker with
    meter_count := if b.is_in_shadow_mode then b.tracker.meter_count
      else core.num.U32.saturating_add b.tracker.meter_count 1#u32
    cost_trackers := Array.from_slice a (a.to_slice.set_opt (index ty) (some t)) }

theorem read (b : BudgetImpl) (ty : ContractCostType) :
    b.tracker.cost_trackers.to_slice.val[(index ty).val]? = some (tracker b ty) :=
  List.getElem?_eq_getElem _

/-- Exact retained counters and tracker fields, including failure states.
The callback uses no input-dependent pricing for either charge. -/
def charge (b : BudgetImpl) (ty : ContractCostType) (n : U64) : Status × BudgetImpl :=
  let sh := b.is_in_shadow_mode
  let t := tracker b ty
  let initial := if sh then t else {t with iterations := core.num.U64.saturating_add t.iterations n}
  if !sh && t.inputs.isSome then
    (.Err (7,7), {b with tracker := write b ty initial})
  else
    let x := fee b.cpu_insns ty n
    let cpu := post b.cpu_insns sh x
    let middle := if sh then t else {initial with cpu := core.num.U64.saturating_add t.cpu x}
    if exceeded cpu sh then
      (.Err (7,5), {b with cpu_insns := cpu, tracker := write b ty middle})
    else
      let y := fee b.mem_bytes ty n
      let mem := post b.mem_bytes sh y
      let last := if sh then t else {middle with mem := core.num.U64.saturating_add t.mem y}
      (check mem sh, {b with cpu_insns := cpu, mem_bytes := mem, tracker := write b ty last})

private theorem residual (e : Nat × Nat) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame soroban_env_host.host.error.HostError) (.Err e) = .ok (.Err e) :=
  bind_ok e (fun x => Result.ok (core.result.Result.Err x : Status))

theorem charge_refines (b : BudgetImpl) (ty : ContractCostType) (n : U64) :
    b.charge ty n none = .ok (charge b ty n) := by
  have found := read b ty
  unfold index at found
  have opt (t : CostTracker) :
      srbl_host30.core.option.Option.ok_or_else
        BudgetImpl.charge.closure.Insts.CoreOpsFunctionFnOnceTupleHostError
        (some t) () = .ok (.Ok t) := by
    simp only [srbl_host30.core.option.Option.ok_or_else, bind_ok]; rfl
  cases sh : b.is_in_shadow_mode <;> cases arg : (tracker b ty).inputs <;>
    simp only [BudgetImpl.charge, Array.to_slice_mut, lift, bind_ok,
      core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
      Slice.getElem?_Usize_eq, Aeneas.Std.uncurry, found, opt, core.result.Result.Insts.CoreOpsTry.branch,
      sh, arg, Bool.false_eq_true, ↓reduceIte, debit, limit, charge, write, Bool.not_false,
      Bool.not_true, Option.isSome_none, Option.isSome_some, Bool.true_and, Bool.false_and]
  all_goals cases hit : exceeded (post b.cpu_insns b.is_in_shadow_mode (fee b.cpu_insns ty n)) b.is_in_shadow_mode <;>
    rw [sh] at hit <;> simp only [check, hit, Bool.false_eq_true, ↓reduceIte, bind_ok,
      residual,
      core.convert.IntoFrom.into, soroban_env_host.host.error.HostError.Insts.CoreConvertFrom.from,
      soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from,
      soroban_env_common.error.Error.from_type_and_code] <;> rfl
end ProductionMeter
#assert_module_standard_axioms
#emit_soroban_theorem_type ProductionMeter.debit
#emit_soroban_theorem_type ProductionMeter.limit
#emit_soroban_theorem_type ProductionMeter.charge_refines
