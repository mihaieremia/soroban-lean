import LiveProof

namespace EventPush
open Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget dimension
open stellar_xdr.generated.contract_cost_type

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def mul (x y : U64) : U64 := ⟨BitVec.ofNat 64 (min (x.val * y.val) (2^64 - 1))⟩

def inputFee (d : BudgetDimension) (ty : ContractCostType) (n i : U64) : U64 :=
  let c := rate d ty
  let base := mul c.const_term n
  if c.lin_term = 0#u64 then base else
  let scaled := mul (mul c.lin_term i) n
  core.num.U64.saturating_add base ⟨scaled.bv >>> 7⟩

theorem inputDebit (d : BudgetDimension) (ty : ContractCostType) (n i : U64) (cpu sh : Bool) :
    d.charge ty n (some i) cpu sh =
      .ok (.Ok (inputFee d ty n i), post d sh (inputFee d ty n i)) := by
  obtain ⟨c, h, get⟩ := lookup d ty
  have hc : rate d ty = c := (List.getElem?_eq_some_iff.mp h).choose_spec
  cases sh <;> by_cases lin : c.lin_term = 0#u64 <;>
    simp only [BudgetDimension.charge, get, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      model.MeteredCostComponent.Insts.Soroban_env_hostBudgetModelHostCostModel.evaluate,
      model.ScaledU64.is_zero, model.ScaledU64.saturating_mul, model.ScaledU64.unscale,
      model.COST_MODEL_LIN_TERM_SCALE_BITS, core.num.U64.saturating_mul, lift, Bool.false_eq_true,
      ↓reduceIte, inputFee, hc, post, lin, decide_true, decide_false, mul, HShiftRight.hShiftRight,
      UScalar.shiftRight_UScalar, UScalar.shiftRight, UScalar.ofNatCore_val_eq,
      UScalarTy.U64_numBits_eq, Nat.reduceLT]

def inputCharge (b : BudgetImpl) (ty : ContractCostType) (n i : U64) : Status × BudgetImpl :=
  let sh := b.is_in_shadow_mode
  let t := tracker b ty
  let initial := if sh then t else
    {t with
      iterations := core.num.U64.saturating_add t.iterations n,
      inputs := t.inputs.map fun old => core.num.U64.saturating_add old (mul i n)}
  if !sh && t.inputs.isNone then
    (.Err (7,7), {b with tracker := write b ty initial})
  else
    let x := inputFee b.cpu_insns ty n i
    let cpu := post b.cpu_insns sh x
    let middle := if sh then t else {initial with cpu := core.num.U64.saturating_add t.cpu x}
    if exceeded cpu sh then
      (.Err (7,5), {b with cpu_insns := cpu, tracker := write b ty middle})
    else
      let y := inputFee b.mem_bytes ty n i
      let mem := post b.mem_bytes sh y
      let last := if sh then t else {middle with mem := core.num.U64.saturating_add t.mem y}
      (check mem sh, {b with cpu_insns := cpu, mem_bytes := mem, tracker := write b ty last})

private theorem residual (e : Nat × Nat) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
      (core.convert.FromSame soroban_env_host.host.error.HostError) (.Err e) = .ok (.Err e) :=
  bind_ok e (fun x => Result.ok (core.result.Result.Err x : Status))

theorem inputCharge_refines (b : BudgetImpl) (ty : ContractCostType) (n i : U64) :
    b.charge ty n (some i) = .ok (inputCharge b ty n i) := by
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
      sh, arg, Bool.false_eq_true, ↓reduceIte, inputDebit, limit, inputCharge, write, Bool.not_false,
      Bool.not_true, Option.isNone_none, Option.isNone_some, Option.map, core.num.U64.saturating_mul, mul, Bool.true_and, Bool.false_and]
  all_goals cases hit : exceeded (post b.cpu_insns b.is_in_shadow_mode (inputFee b.cpu_insns ty n i)) b.is_in_shadow_mode <;>
    rw [sh] at hit <;> simp only [check, hit, Bool.false_eq_true, ↓reduceIte, bind_ok,
      residual,
      core.convert.IntoFrom.into, soroban_env_host.host.error.HostError.Insts.CoreConvertFrom.from,
      soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from,
      soroban_env_common.error.Error.from_type_and_code] <;> rfl
end EventPush
#assert_module_standard_axioms
#emit_soroban_theorem_type EventPush.inputDebit
#emit_soroban_theorem_type EventPush.inputCharge_refines
