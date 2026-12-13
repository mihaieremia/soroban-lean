import Cost

namespace HostBudgetProof
open Aeneas Aeneas.Std Result srbl_host30 SorobanLean.Host.Budget HostCostProof
open dimension stellar_xdr.generated.contract_cost_type

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def project (d : BudgetDimension) : Dimension :=
  ⟨host d.limit, host d.net_count, host d.peak_count⟩

def component (c : model.MeteredCostComponent) : Component :=
  ⟨host c.const_term, host c.lin_term⟩

def index (ty : ContractCostType) : Usize :=
  IScalar.hcast .Usize (read_discriminant ty)

theorem index_lt (ty : ContractCostType) : (index ty).val < 95 := by
  rw [index, IScalar.hcast_val_eq, UScalarTy.Usize_numBits_eq]
  have h : 0 ≤ (read_discriminant ty : Std.I32).val ∧
      (read_discriminant ty : Std.I32).val < 95 := by cases ty <;> decide
  have b : (95 : Int) ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with he | he <;> rw [he] <;> decide
  rw [Int.emod_eq_of_lt h.1 (lt_of_lt_of_le h.2 b)]
  omega

theorem lookup (d : BudgetDimension) (ty : ContractCostType) :
    ∃ c, d.cost_models.to_slice.val[(index ty).val]? = some c ∧
      d.get_cost_model ty = ok (.Ok c) := by
  have length : d.cost_models.to_slice.val.length = 95 := by simp
  have bound : (index ty).val < d.cost_models.to_slice.val.length := by rw [length]; exact index_lt ty
  let c := d.cost_models.to_slice.val[(index ty).val]
  have h := List.getElem?_eq_getElem bound
  exact ⟨c, h, by simp only [BudgetDimension.get_cost_model, lift, bind_ok, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq]; unfold index at h; rw [h]; rfl⟩

theorem remaining_refines (d : BudgetDimension) :
    remaining d = ok (scalar (project d).remaining) := by
  simp only [remaining, BudgetDimension.get_remaining, core.num.U64.saturating_sub,
    UScalar.saturating_sub, Nat.zero_max]
  rfl

theorem refund_refines (d : BudgetDimension) (n : Std.U64) (cpu : Dimension) :
    (do
      let d' ← srbl_host30.refund d n
      ok (State.mk cpu (project d'))) = ok (State.refund ⟨cpu, project d⟩ (host n)) := by
  simp only [srbl_host30.refund, BudgetDimension.refund, core.num.U64.saturating_sub,
    UScalar.saturating_sub, Nat.zero_max, lift, bind_ok]
  rfl

theorem check_refines (d : BudgetDimension) :
    srbl_host30.check d false =
      ok (if (project d).net > (project d).limit then .Err (7, 5) else .Ok ()) := by
  by_cases h : d.net_count > d.limit
  · rw [ite_eq_left (show (project d).net > (project d).limit from h)]
    simp only [srbl_host30.check, BudgetDimension.check_budget_limit, Bool.false_eq_true,
      ↓reduceIte, bind_ok, h, decide_true]
    simp only [core.convert.IntoFrom.into,
      soroban_env_host.host.error.HostError.Insts.CoreConvertFrom.from,
      soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from,
      soroban_env_common.error.Error.from_type_and_code, bind_ok]
    rfl
  · rw [ite_eq_right (show ¬(project d).net > (project d).limit from h)]
    simp only [srbl_host30.check, BudgetDimension.check_budget_limit, Bool.false_eq_true,
      ↓reduceIte, bind_ok, h, decide_false]

theorem evaluate (c : model.MeteredCostComponent) (n : Std.U64) (x : Option Std.U64) :
    model.MeteredCostComponent.Insts.Srbl_host30ModelHostCostModel.evaluate c n x =
      ok (.Ok (scalar ((component c).evaluate (host n) (x.map host)))) := by
  exact charge_refines c.const_term c.lin_term n x

private theorem peak (x y : Std.U64) :
    host (core.cmp.impls.OrdU64.max x y) = max (host x) (host y) := by
  have h := core.cmp.impls.OrdU64.max_val x y
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_max]
  exact h

theorem debit_refines (d : BudgetDimension) (ty : ContractCostType)
    (n : Std.U64) (x : Option Std.U64) (cpu : Bool) :
    ∃ c, d.cost_models.to_slice.val[(index ty).val]? = some c ∧
    let amount := (component c).evaluate (host n) (x.map host)
    let next := (project d).add amount
    debit d ty n x cpu false = ok (.Ok (scalar amount),
      {d with net_count := scalar next.net, peak_count := scalar next.peak}) := by
  obtain ⟨c, get, h⟩ := lookup d ty
  refine ⟨c, get, ?_⟩
  simp only [debit, BudgetDimension.charge, h, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    evaluate, lift, Bool.false_eq_true, ↓reduceIte, addition]
  rw [show ∀ x y, core.cmp.impls.OrdU64.max x y = scalar (max (host x) (host y))
      from fun x y => congrArg scalar (peak x y)]
  rfl

theorem shadow_refines (d : BudgetDimension) (ty : ContractCostType)
    (n : Std.U64) (x : Option Std.U64) (cpu : Bool) :
    ∃ c, d.cost_models.to_slice.val[(index ty).val]? = some c ∧
    let amount := (component c).evaluate (host n) (x.map host)
    debit d ty n x cpu true = ok (.Ok (scalar amount),
      {d with shadow_net_count := scalar (saturate (d.shadow_net_count.val + amount.toNat))}) := by
  obtain ⟨c, get, h⟩ := lookup d ty
  refine ⟨c, get, ?_⟩
  simp only [debit, BudgetDimension.charge, h, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    evaluate, lift, ↓reduceIte, addition]
  rfl

/-- The production dimension is debited before checking its limit. The
    state survives either outcome. This composes the two extracted calls,
    separately from BudgetImpl's tracker bookkeeping and input checks. -/
theorem debit_and_limit (d : BudgetDimension) (ty : ContractCostType)
    (n : Std.U64) (x : Option Std.U64) (cpu : Bool) :
    ∃ c, d.cost_models.to_slice.val[(index ty).val]? = some c ∧
    let amount := (component c).evaluate (host n) (x.map host)
    let next := (project d).add amount
    (do
      let (r, updated) ← debit d ty n x cpu false
      let outcome ← srbl_host30.check updated false
      ok (r, project updated, outcome)) =
    ok (.Ok (scalar amount), next,
        if next.net > (project d).limit then .Err (7, 5) else .Ok ()) := by
  obtain ⟨c, get, h⟩ := debit_refines d ty n x cpu
  refine ⟨c, get, ?_⟩
  simp only [h, check_refines, bind_ok]
  rfl

end HostBudgetProof
#assert_module_standard_axioms
#emit_soroban_theorem_type HostBudgetProof.index_lt
#emit_soroban_theorem_type HostBudgetProof.lookup
#emit_soroban_theorem_type HostBudgetProof.remaining_refines
#emit_soroban_theorem_type HostBudgetProof.refund_refines
#emit_soroban_theorem_type HostBudgetProof.check_refines
#emit_soroban_theorem_type HostBudgetProof.evaluate
#emit_soroban_theorem_type HostBudgetProof.debit_refines
#emit_soroban_theorem_type HostBudgetProof.shadow_refines
#emit_soroban_theorem_type HostBudgetProof.debit_and_limit
