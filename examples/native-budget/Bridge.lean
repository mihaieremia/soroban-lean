import NativeBudget.Code.Funs
import SorobanLean.Host.BudgetFuel

namespace NativeBudget.Bridge

open Aeneas Aeneas.Std
open Code.budget.model
open Code.budget.dimension (BudgetDimension IsCpu)
open SorobanLean.Host.Budget

def toWord (x : U64) : UInt64 := ⟨x.bv⟩

private def fromWord (x : UInt64) : U64 := ⟨x.toBitVec⟩

private theorem fromWord_toWord (x : U64) : fromWord (toWord x) = x := by
  cases x
  rfl

private theorem toWord_fromWord (x : UInt64) : toWord (fromWord x) = x := by
  cases x
  rfl

private theorem eq_of_bits {x y : U64} (bits : x.bv = y.bv) : x = y := by
  cases x
  cases y
  congr

private theorem mul_matches (x y : U64) :
    core.num.U64.saturating_mul x y = .ok (fromWord (satMul (toWord x) (toWord y))) := by
  have checked := U64.checked_mul_bv_spec x y
  have sat := satMul_spec (toWord x) (toWord y)
  change (satMul (toWord x) (toWord y)).toNat = min (x.val * y.val) maxU64 at sat
  rw [core.num.U64.saturating_mul]
  cases product : U64.checked_mul x y with
  | none =>
    rw [product, U64.max_eq] at checked
    have bound : maxU64 ≤ x.val * y.val := Nat.le_of_lt checked
    rw [Nat.min_eq_right bound] at sat
    congr 1
    apply eq_of_bits
    change (18446744073709551615#u64).bv = (satMul (toWord x) (toWord y)).toBitVec
    exact BitVec.toNat_inj.mp sat.symm
  | some z =>
    rw [product, U64.max_eq] at checked
    obtain ⟨bound, value, _⟩ := checked
    rw [Nat.min_eq_left (show x.val * y.val ≤ maxU64 from bound)] at sat
    congr 1
    apply eq_of_bits
    change z.bv = (satMul (toWord x) (toWord y)).toBitVec
    exact BitVec.toNat_inj.mp (value.trans sat.symm)

private theorem add_matches (x y : U64) :
    core.num.U64.saturating_add x y = fromWord (satAdd (toWord x) (toWord y)) := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  apply eq_of_bits
  change BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + y.val)) =
    (satAdd (toWord x) (toWord y)).toBitVec
  rw [UScalar.max_UScalarTy_U64_eq, satAdd, UInt64.toBitVec_ofNat', show U64.max = maxU64 from U64.max_eq,
    Nat.min_comm]
  rfl

theorem from_unscaled_u64_spec (x : U64) :
    ScaledU64.from_unscaled_u64 x = .ok (fromWord (satMul (toWord x) 128)) := by
  have scale : COST_MODEL_LIN_TERM_SCALE = .ok (128#u64) := by
    rw [COST_MODEL_LIN_TERM_SCALE, COST_MODEL_LIN_TERM_SCALE_BITS]
    rfl
  rw [ScaledU64.from_unscaled_u64, scale, bind_ok, mul_matches, bind_ok]
  rfl

theorem unscale_spec (x : ScaledU64) :
    ScaledU64.unscale x = .ok (fromWord (toWord x / 128)) := by
  rw [ScaledU64.unscale, COST_MODEL_LIN_TERM_SCALE_BITS]
  change Result.ok (⟨x.bv.ushiftRight 7⟩ : U64) = _
  congr 1
  apply eq_of_bits
  change x.bv.ushiftRight 7 = (toWord x / 128).toBitVec
  apply BitVec.toNat_inj.mp
  change (x.bv >>> 7).toNat = (toWord x / 128).toBitVec.toNat
  rw [BitVec.toNat_ushiftRight]
  change x.val >>> 7 = (toWord x / 128).toNat
  rw [UInt64.toNat_div, Nat.shiftRight_eq_div_pow]
  rfl

theorem is_zero_spec (x : ScaledU64) :
    ScaledU64.is_zero x = .ok (decide (toWord x = 0)) := by
  change Result.ok (decide (x = 0#u64)) = _
  have zero : x = 0#u64 ↔ toWord x = 0 := by
    constructor
    · intro h
      rw [h]
      rfl
    · intro h
      exact (fromWord_toWord x).symm.trans (congrArg fromWord h)
  by_cases isZero : toWord x = 0
  · rw [decide_eq_true (zero.mpr isZero), decide_eq_true isZero]
  · rw [decide_eq_false (fun h => isZero (zero.mp h)), decide_eq_false isZero]

theorem saturating_mul_spec (x : ScaledU64) (y : U64) :
    ScaledU64.saturating_mul x y = .ok (fromWord (satMul (toWord x) (toWord y))) := by
  rw [ScaledU64.saturating_mul, mul_matches, bind_ok]

/-- The fixed-point division helper returns zero for a zero divisor. -/
theorem safe_div_spec (x : ScaledU64) (y : U64) :
    ScaledU64.safe_div x y = .ok (fromWord (toWord x / toWord y)) := by
  have checked := U64.checked_div_bv_spec x y
  rw [ScaledU64.safe_div]
  cases divided : U64.checked_div x y with
  | none =>
    rw [divided] at checked
    simp only [lift, bind_ok]
    congr 1
    apply eq_of_bits
    change (0#u64).bv = (toWord x / toWord y).toBitVec
    apply BitVec.toNat_inj.mp
    change 0 = (toWord x / toWord y).toNat
    rw [UInt64.toNat_div]
    change 0 = x.val / y.val
    simp [checked]
  | some q =>
    rw [divided] at checked
    simp only [lift, bind_ok]
    obtain ⟨_, _, bits⟩ := checked
    congr 1
    exact eq_of_bits bits

/-- For every coefficient, iteration count and optional input, the translated
host method returns the same word as the budget cost model. -/
theorem evaluate_matches_host (cost : MeteredCostComponent) (iterations : U64)
    (input : Option U64) :
    MeteredCostComponent.Insts.Soroban_env_hostBudgetModelHostCostModel.evaluate cost iterations input =
      .ok (.Ok (fromWord (evaluate ⟨toWord cost.const_term, toWord cost.lin_term⟩
        (toWord iterations) (input.map toWord)))) := by
  rw [MeteredCostComponent.Insts.Soroban_env_hostBudgetModelHostCostModel.evaluate, mul_matches, bind_ok]
  cases input with
  | none => rfl
  | some input =>
    simp only [is_zero_spec, bind_ok, Option.map_some]
    by_cases zero : toWord cost.lin_term = 0
    · have mul_zero (x : UInt64) : satMul 0 x = 0 := by
        simp [satMul]
      have add_zero (x : UInt64) : satAdd x 0 = x := by
        apply UInt64.toNat_inj.mp
        rw [satAdd_spec]
        have bounds : x.toNat ≤ maxU64 := by
          have := x.toBitVec.isLt
          change x.toNat < 2^64 at this
          unfold maxU64
          omega
        simp only [UInt64.toNat_zero, Nat.add_zero, Nat.min_eq_left bounds]
      simp [zero, evaluate, mul_zero, add_zero]
    · simp only [zero, decide_false, Bool.false_eq_true, ite_false, saturating_mul_spec,
        bind_ok, unscale_spec, lift, add_matches, toWord_fromWord, evaluate]

private theorem sub_matches (x y : U64) :
    core.num.U64.saturating_sub x y = fromWord (UInt64.ofNat (x.val - y.val)) := by
  unfold core.num.U64.saturating_sub UScalar.saturating_sub
  simp only [Nat.zero_le, max_eq_right]
  rfl

/-- Available budget saturates at zero when the net usage exceeds the limit. -/
theorem get_remaining_spec (dimension : BudgetDimension) :
    BudgetDimension.get_remaining dimension =
      .ok (fromWord (UInt64.ofNat (dimension.limit.val - dimension.net_count.val))) := by
  rw [BudgetDimension.get_remaining, sub_matches]

/-- A refund subtracts from net usage and preserves every other field,
including the peak and the shadow usage. -/
theorem refund_spec (dimension : BudgetDimension) (amount : U64) :
    BudgetDimension.refund dimension amount = .ok {
      dimension with net_count := fromWord (UInt64.ofNat (dimension.net_count.val - amount.val)) } := by
  rw [BudgetDimension.refund, sub_matches, lift, bind_ok]

open Code.budget (Budget BudgetImpl)
open Code.core.cell.RefCell.Insts.Soroban_env_hostHostErrorTryBorrowOrErr (try_borrow_mut_or_err)
open Code.stellar_xdr.generated.contract_cost_type (ContractCostType)
open Code.stellar_xdr.generated.sc_error_type (ScErrorType)
open Code.stellar_xdr.generated.sc_error_code (ScErrorCode)

private def costIndex (kind : ContractCostType) : Usize :=
  IScalar.hcast .Usize (read_discriminant kind)

private def arrayCapacity {α β : Type} {size : Usize} (_ : β → Array α size) : Usize := size

private abbrev nativeCostCount : Nat := (arrayCapacity BudgetDimension.cost_models).val

private theorem costIndex_bound (kind : ContractCostType) : (costIndex kind).val < nativeCostCount := by
  have range : 0 ≤ (read_discriminant kind : I32).val ∧
      (read_discriminant kind : I32).val < nativeCostCount := by
    cases kind <;> decide
  rw [costIndex, IScalar.hcast_val_eq]
  change ((read_discriminant kind : I32).val % (2 ^ System.Platform.numBits)).toNat < nativeCostCount
  have size : (nativeCostCount : Int) ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
  rw [Int.emod_eq_of_lt range.1 (lt_of_lt_of_le range.2 size)]
  omega

def costModelAt (dimension : BudgetDimension) (kind : ContractCostType) :
    MeteredCostComponent :=
  dimension.cost_models.val[(costIndex kind).val]'(by
    rw [Array.property]
    exact costIndex_bound kind)

/-- Every native XDR cost discriminant indexes the native model table. -/
theorem get_cost_model_spec (dimension : BudgetDimension) (kind : ContractCostType) :
    BudgetDimension.get_cost_model dimension kind = .ok (.Ok (costModelAt dimension kind)) := by
  unfold BudgetDimension.get_cost_model
  simp only [lift, bind_ok, core.slice.Slice.get, core.slice.index.Usize.get,
    Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val]
  change core.option.Option.ok_or_else _ dimension.cost_models.val[(costIndex kind).val]? () = _
  rw [List.getElem?_eq_getElem (i := (costIndex kind).val) (l := dimension.cost_models.val)
    (by rw [Array.property]; exact costIndex_bound kind)]
  rfl

def wasmInsnCost (dimension : BudgetDimension) : MeteredCostComponent :=
  costModelAt dimension .WasmInsnExec

private theorem max_matches (x y : U64) :
    core.cmp.impls.OrdU64.max x y = fromWord (max (toWord x) (toWord y)) := by
  rw [core.cmp.impls.OrdU64.max, UInt64.max_def]
  have ordered : y < x ↔ ¬ toWord x ≤ toWord y := by
    rw [UInt64.le_iff_toNat_le]
    change y.val < x.val ↔ ¬ x.val ≤ y.val
    omega
  by_cases le : toWord x ≤ toWord y
  · have notLt : ¬ y < x := fun h => ordered.mp h le
    rw [ite_eq_right notLt, ite_eq_left le, fromWord_toWord]
  · rw [ite_eq_left (ordered.mpr le), ite_eq_right le, fromWord_toWord]

def normalDimension (dimension : BudgetDimension) : Dimension :=
  ⟨toWord dimension.limit, toWord dimension.net_count, toWord dimension.peak_count⟩

def chargeAmount (dimension : BudgetDimension) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) : UInt64 :=
  let cost := costModelAt dimension kind
  evaluate ⟨toWord cost.const_term, toWord cost.lin_term⟩
    (toWord iterations) (input.map toWord)

/-- Normal charging applies the Lean budget transition and preserves the limits,
shadow count, and cost table. -/
theorem charge_normal_spec (dimension : BudgetDimension) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) (isCpu : IsCpu) :
    let amount := chargeAmount dimension kind iterations input
    let next := (normalDimension dimension).charge amount
    BudgetDimension.charge dimension kind iterations input isCpu false =
      .ok (.Ok (fromWord amount), {
        dimension with net_count := fromWord next.consumed, peak_count := fromWord next.peak }) := by
  simp only [BudgetDimension.charge, get_cost_model_spec, evaluate_matches_host, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ite_false, lift,
    add_matches, max_matches, toWord_fromWord,
    chargeAmount, normalDimension, Dimension.charge]

/-- Shadow charging saturates the shadow counter and preserves the normal
counters, limits, and cost table. -/
theorem charge_shadow_spec (dimension : BudgetDimension) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) (isCpu : IsCpu) :
    let amount := chargeAmount dimension kind iterations input
    BudgetDimension.charge dimension kind iterations input isCpu true =
      .ok (.Ok (fromWord amount), {
        dimension with shadow_net_count := fromWord (satAdd (toWord dimension.shadow_net_count) amount) }) := by
  simp only [BudgetDimension.charge, get_cost_model_spec, evaluate_matches_host, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ite_true, lift, add_matches, toWord_fromWord,
    chargeAmount]

private theorem lt_matches (x y : U64) : x < y ↔ toWord x < toWord y := by
  rw [UInt64.lt_iff_toNat_lt]
  rfl

private def budgetError (code : ScErrorCode) : Code.host.error.HostError := {
  error := (read_discriminant ScErrorType.Budget, read_discriminant code)
  info := none
}

private theorem budgetError_matches (code : ScErrorCode) :
    Code.host.error.HostError.Insts.CoreConvertFrom.from
      Code.soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode
      (ScErrorType.Budget, code) = .ok (budgetError code) := by
  simp only [Code.host.error.HostError.Insts.CoreConvertFrom.from, core.convert.IntoFrom.into,
    soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from,
    soroban_env_common.error.Error.from_type_and_code, budgetError, bind_ok]

/-- The separate limit check rejects usage strictly above the selected limit. -/
theorem check_budget_limit_spec (dimension : BudgetDimension) (isShadow : Bool) :
    let limit := if isShadow then dimension.shadow_limit else dimension.limit
    let consumed := if isShadow then dimension.shadow_net_count else dimension.net_count
    BudgetDimension.check_budget_limit dimension isShadow =
      .ok (if toWord limit < toWord consumed then .Err (budgetError .ExceededLimit) else .Ok ()) := by
  cases isShadow <;>
    simp only [BudgetDimension.check_budget_limit, Bool.false_eq_true, ite_false, ite_true,
      bind_ok, decide_eq_true_eq, lt_matches, core.convert.IntoFrom.into, budgetError_matches] <;>
    split <;> rfl

private def nativeAdd (x y : U64) : U64 :=
  fromWord (satAdd (toWord x) (toWord y))

private def chargedDimension (dimension : BudgetDimension) (isShadow : Bool)
    (amount : UInt64) : BudgetDimension :=
  if isShadow then
    { dimension with shadow_net_count := fromWord (satAdd (toWord dimension.shadow_net_count) amount) }
  else
    let next := (normalDimension dimension).charge amount
    { dimension with net_count := fromWord next.consumed, peak_count := fromWord next.peak }

private theorem charge_dimension_matches (dimension : BudgetDimension) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) (isCpu : IsCpu) (isShadow : Bool) :
    let amount := chargeAmount dimension kind iterations input
    BudgetDimension.charge dimension kind iterations input isCpu isShadow =
      .ok (.Ok (fromWord amount), chargedDimension dimension isShadow amount) := by
  cases isShadow <;> first
    | exact charge_normal_spec dimension kind iterations input isCpu
    | exact charge_shadow_spec dimension kind iterations input isCpu

private def overLimit (dimension : BudgetDimension) (isShadow : Bool) : Bool :=
  let limit := if isShadow then dimension.shadow_limit else dimension.limit
  let consumed := if isShadow then dimension.shadow_net_count else dimension.net_count
  decide (toWord limit < toWord consumed)

private def limitResult (dimension : BudgetDimension) (isShadow : Bool) :
    core.result.Result Unit Code.host.error.HostError :=
  if overLimit dimension isShadow then .Err (budgetError .ExceededLimit) else .Ok ()

private theorem check_limit_matches (dimension : BudgetDimension) (isShadow : Bool) :
    BudgetDimension.check_budget_limit dimension isShadow = .ok (limitResult dimension isShadow) := by
  simpa only [limitResult, overLimit, decide_eq_true_eq] using check_budget_limit_spec dimension isShadow

def trackerAt (budget : BudgetImpl) (kind : ContractCostType) : Code.budget.CostTracker :=
  budget.tracker.cost_trackers.val[(costIndex kind).val]'(by
    rw [Array.property]
    exact costIndex_bound kind)

private theorem lookup_tracker (budget : BudgetImpl) (kind : ContractCostType) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Code.budget.CostTracker)
      (Array.to_slice budget.tracker.cost_trackers) (costIndex kind) =
      .ok (some (trackerAt budget kind), (Array.to_slice budget.tracker.cost_trackers).set_opt (costIndex kind)) := by
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
    Slice.getElem?_Usize_eq, Array.to_slice, Slice.from_val]
  rw [List.getElem?_eq_getElem (i := (costIndex kind).val) (l := budget.tracker.cost_trackers.val)
    (by rw [Array.property]; exact costIndex_bound kind)]
  rfl

private def trackerWriteback (budget : BudgetImpl) (kind : ContractCostType)
    (entry : Code.budget.CostTracker) :=
  let entries := budget.tracker.cost_trackers
  Array.from_slice entries ((Array.to_slice entries).set_opt (costIndex kind) (some entry))

private theorem set_opt_some {α : Type} (entries : List α) (index : Nat) (value : α) :
    entries.set_opt index (some value) = entries.set index value := by
  induction entries generalizing index with
  | nil => rfl
  | cons _ _ ih =>
    cases index <;> simp [List.set_opt, List.set, ih]

private theorem trackerWriteback_self (budget : BudgetImpl) (kind : ContractCostType) :
    trackerWriteback budget kind (trackerAt budget kind) = budget.tracker.cost_trackers := by
  apply Aeneas.Std.Array.ext
  have bound : (costIndex kind).val < budget.tracker.cost_trackers.val.length := by
    rw [Array.property]
    exact costIndex_bound kind
  unfold trackerWriteback
  simp only [Array.from_slice, Slice.set_opt_val_eq, Array.to_slice, Slice.from_val,
    set_opt_some, List.length_set, Array.property, ↓reduceDIte, Array.from_val]
  exact List.set_getElem_self bound

private def putTracker (budget : BudgetImpl) (kind : ContractCostType) (count : U32)
    (entry : Option Code.budget.CostTracker) : BudgetImpl :=
  match entry with
  | none => budget
  | some tracked =>
    { budget with tracker := { budget.tracker with
        meter_count := count, cost_trackers := trackerWriteback budget kind tracked } }

private def chargeResources (budget : BudgetImpl) (kind : ContractCostType) (iterations : U64)
    (input : Option U64) (count : U32) (tracked : Option Code.budget.CostTracker) :
    core.result.Result Unit Code.host.error.HostError × BudgetImpl :=
  let shadow := budget.is_in_shadow_mode
  let cpuAmount := chargeAmount budget.cpu_insns kind iterations input
  let cpu := chargedDimension budget.cpu_insns shadow cpuAmount
  let cpuTracker := tracked.map fun entry => { entry with cpu := nativeAdd entry.cpu (fromWord cpuAmount) }
  if overLimit cpu shadow then
    (.Err (budgetError .ExceededLimit), putTracker { budget with cpu_insns := cpu } kind count cpuTracker)
  else
    let memAmount := chargeAmount budget.mem_bytes kind iterations input
    let mem := chargedDimension budget.mem_bytes shadow memAmount
    let memTracker := cpuTracker.map fun entry => { entry with mem := nativeAdd entry.mem (fromWord memAmount) }
    (limitResult mem shadow, putTracker { budget with cpu_insns := cpu, mem_bytes := mem } kind count memTracker)

/-- Exact budget and reporting state after charging CPU and then memory.
The CPU limit is checked before any memory charge. A limit error retains the
resource and reporting updates already performed. -/
def implCharge (budget : BudgetImpl) (kind : ContractCostType) (iterations : U64)
    (input : Option U64) : core.result.Result Unit Code.host.error.HostError × BudgetImpl :=
  if budget.is_in_shadow_mode then
    chargeResources budget kind iterations input budget.tracker.meter_count none
  else
    let count := core.num.U32.saturating_add budget.tracker.meter_count 1#u32
    let original := trackerAt budget kind
    let started := { original with iterations := nativeAdd original.iterations iterations }
    match original.inputs, input with
    | none, none => chargeResources budget kind iterations input count (some started)
    | some total, some size =>
      let measured := nativeAdd total (fromWord (satMul (toWord size) (toWord iterations)))
      chargeResources budget kind iterations input count (some { started with inputs := some measured })
    | _, _ => (.Err (budgetError .InternalError), putTracker budget kind count (some started))

set_option maxHeartbeats 1000000 in
/-- The pinned implementation preserves both the ordered resource charges and
the reporting state, including on an input-shape failure or a limit error. -/
theorem impl_charge_spec (budget : BudgetImpl) (kind : ContractCostType) (iterations : U64)
    (input : Option U64) :
    BudgetImpl.charge budget kind iterations input = .ok (implCharge budget kind iterations input) := by
  unfold BudgetImpl.charge
  simp only [Array.to_slice_mut, lift, bind_ok]
  change Aeneas.Std.bind (core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Code.budget.CostTracker)
      (Array.to_slice budget.tracker.cost_trackers) (costIndex kind)) _ = _
  rw [lookup_tracker]
  simp only [bind_ok, core.option.Option.ok_or_else_mut, core.option.Option.ok_or_else,
    core.result.Result.Insts.CoreOpsTry.branch_mut, core.result.Result.Insts.CoreOpsTry.branch,
    uncurry_apply_pair]
  cases shadow : budget.is_in_shadow_mode <;>
    simp only [shadow, implCharge, chargeResources, limitResult, Bool.false_eq_true, ite_false, ite_true,
      charge_dimension_matches, check_limit_matches,
      bind_ok, uncurry_apply_pair, add_matches, mul_matches, nativeAdd, Option.map_none, Option.map_some]
  · cases cpuExceeded : overLimit
      (chargedDimension budget.cpu_insns false (chargeAmount budget.cpu_insns kind iterations input)) false <;>
      cases tracked : (trackerAt budget kind).inputs <;> cases input <;>
      simp_all [budgetError_matches, putTracker, trackerWriteback,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · have unchanged := trackerWriteback_self budget kind
    unfold trackerWriteback at unchanged
    cases cpuExceeded : overLimit
      (chargedDimension budget.cpu_insns true (chargeAmount budget.cpu_insns kind iterations input)) true <;>
      simp_all [putTracker,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

def normalBudget (budget : BudgetImpl) : State :=
  ⟨normalDimension budget.cpu_insns, normalDimension budget.mem_bytes⟩

private theorem normal_chargedDimension (dimension : BudgetDimension) (amount : UInt64) :
    normalDimension (chargedDimension dimension false amount) =
      (normalDimension dimension).charge amount := by
  simp [chargedDimension, normalDimension, Dimension.charge, toWord_fromWord]

private theorem normal_overLimit (dimension : BudgetDimension) :
    overLimit dimension false = true ↔
      (normalDimension dimension).limit < (normalDimension dimension).consumed := by
  simp [overLimit, normalDimension]

/-- A well-shaped normal charge agrees with the two-dimensional Lean budget
transition, including the resource state and exceeded-limit result. -/
theorem impl_charge_normal_projection (budget : BudgetImpl) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) (normal : budget.is_in_shadow_mode = false)
    (shape : (trackerAt budget kind).inputs.isSome = input.isSome) :
    let expected := charge (normalBudget budget)
      (chargeAmount budget.cpu_insns kind iterations input)
      (chargeAmount budget.mem_bytes kind iterations input)
    ∃ next, BudgetImpl.charge budget kind iterations input =
      .ok ((match expected.1 with
        | .ok () => .Ok ()
        | .error .exceededLimit => .Err (budgetError .ExceededLimit)), next) ∧
      normalBudget next = expected.2 := by
  rw [impl_charge_spec]
  refine ⟨(implCharge budget kind iterations input).2, ?_, ?_⟩
  all_goals
    cases tracked : (trackerAt budget kind).inputs <;> cases input <;>
      simp_all [implCharge, chargeResources, putTracker, normalBudget, limitResult, charge,
        normal_overLimit, normal_chargedDimension]
  all_goals
    split <;> simp_all [-UInt64.not_lt, normal_chargedDimension]
  all_goals
    split <;> simp_all [-UInt64.not_lt]

/-- Native discriminants embed into the shared cost-table index. -/
def costType (kind : ContractCostType) : CostType :=
  ⟨(costIndex kind).val, Nat.lt_of_lt_of_le (costIndex_bound kind) (by decide : nativeCostCount ≤ 95)⟩

private def toWord32 (x : U32) : UInt32 := ⟨x.bv⟩

private def projectCostModel (dimension : BudgetDimension) (kind : CostType) : CostModel :=
  if h : kind.val < dimension.cost_models.val.length then
    let entry := dimension.cost_models.val[kind.val]'h
    ⟨toWord entry.const_term, toWord entry.lin_term⟩
  else ⟨0, 0⟩

def schedule (budget : BudgetImpl) : Schedule :=
  ⟨projectCostModel budget.cpu_insns, projectCostModel budget.mem_bytes⟩

private def projectTracker (entry : Code.budget.CostTracker) : CostTracker :=
  ⟨toWord entry.iterations, entry.inputs.map toWord, toWord entry.cpu, toWord entry.mem⟩

private def projectTrackerTable (table : List Code.budget.CostTracker) (kind : CostType) : CostTracker :=
  (table[kind.val]?.map projectTracker).getD
    { inputs := if kind.takesInput then some 0 else none }

def meter (budget : BudgetImpl) : Meter := {
  normal := normalBudget budget
  shadowCpu := ⟨toWord budget.cpu_insns.shadow_limit, toWord budget.cpu_insns.shadow_net_count⟩
  shadowMemory := ⟨toWord budget.mem_bytes.shadow_limit, toWord budget.mem_bytes.shadow_net_count⟩
  inShadowMode := budget.is_in_shadow_mode
  meterCount := toWord32 budget.tracker.meter_count
  tracker := projectTrackerTable budget.tracker.cost_trackers.val
}

@[simp] theorem costType_wasmInsnExec : costType .WasmInsnExec = CostType.wasmInsnExec := by
  apply Fin.ext
  change (costIndex .WasmInsnExec).val = 0
  rw [costIndex, IScalar.hcast_val_eq]
  change ((0 : Int) % (2 ^ System.Platform.numBits)).toNat = 0
  simp

@[simp] theorem costType_dispatchHostFunction : costType .DispatchHostFunction = CostType.dispatchHostFunction := by
  apply Fin.ext
  change (costIndex .DispatchHostFunction).val = 4
  rw [costIndex, IScalar.hcast_val_eq]
  change ((4 : Int) % (2 ^ System.Platform.numBits)).toNat = 4
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

private theorem evaluate_projectCostModel (dimension : BudgetDimension) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) :
    evaluate (projectCostModel dimension (costType kind)) (toWord iterations) (input.map toWord) =
      chargeAmount dimension kind iterations input := by
  have within : (costType kind).val < dimension.cost_models.val.length := by
    rw [Array.property]
    exact costIndex_bound kind
  simp only [projectCostModel, dite_eq_left within]
  rfl

private theorem meter_tracker (budget : BudgetImpl) (kind : ContractCostType) :
    (meter budget).tracker (costType kind) = projectTracker (trackerAt budget kind) := by
  have within : (costType kind).val < budget.tracker.cost_trackers.val.length := by
    rw [Array.property]
    exact costIndex_bound kind
  simp only [meter, projectTrackerTable, List.getElem?_eq_getElem within, Option.map_some, Option.getD_some]
  rfl

private theorem meter_putTracker (budget : BudgetImpl) (kind : ContractCostType) (count : U32)
    (entry : Code.budget.CostTracker) :
    meter (putTracker budget kind count (some entry)) = { meter budget with
      meterCount := toWord32 count
      tracker := fun other => if other = costType kind then projectTracker entry else (meter budget).tracker other } := by
  simp only [putTracker, meter]
  congr 1
  funext other
  simp only [projectTrackerTable, trackerWriteback, Array.from_slice, Slice.set_opt_val_eq,
    Array.to_slice, Slice.from_val, set_opt_some, List.length_set, Array.property, ↓reduceDIte, Array.from_val]
  by_cases same : other = costType kind
  · subst other
    have inRange : (costIndex kind).val < budget.tracker.cost_trackers.val.length := by
      rw [Array.property]
      exact costIndex_bound kind
    simp [costType, List.getElem?_set_self inRange]
  · have distinct : (costIndex kind).val ≠ other.val := fun equal => same (Fin.ext equal.symm)
    simp only [ite_eq_right same, List.getElem?_set_ne distinct]

private theorem meterCount_step (x : U32) :
    toWord32 (core.num.U32.saturating_add x 1#u32) = nextMeterCount (toWord32 x) := by
  have limit : x.val < 4294967296 := x.bv.isLt
  unfold nextMeterCount
  apply UInt32.toNat_inj.mp
  have lhs : (toWord32 (core.num.U32.saturating_add x 1#u32)).toNat = min 4294967295 (x.val + 1) := by
    unfold toWord32 core.num.U32.saturating_add UScalar.saturating_add
    rw [UInt32.toNat_ofBitVec]
    change (BitVec.ofNat 32 (min (UScalar.max .U32) (x.val + 1))).toNat = _
    rw [UScalar.max, UScalarTy.numBits, BitVec.toNat_ofNat]
    change (min 4294967295 (x.val + 1)) % 4294967296 = _
    exact Nat.mod_eq_of_lt (by omega)
  rw [lhs]
  split
  · rename_i maximum
    have bits := congrArg UInt32.toNat maximum
    change x.val = 4294967295 at bits
    change _ = x.val
    omega
  · rename_i notMaximum
    have bits : x.val ≠ 4294967295 := fun equal => notMaximum (UInt32.toNat_inj.mp equal)
    rw [UInt32.toNat_add]
    change _ = (x.val + 1) % 4294967296
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

def ofMeterResult : Except MeterError Unit → core.result.Result Unit Code.host.error.HostError
  | .ok () => .Ok ()
  | .error .internalError => .Err (budgetError .InternalError)
  | .error .exceededLimit => .Err (budgetError .ExceededLimit)

private theorem putTracker_schedule (budget : BudgetImpl) (kind : ContractCostType) (count : U32)
    (tracked : Option Code.budget.CostTracker) :
    schedule (putTracker budget kind count tracked) = schedule budget := by
  cases tracked <;> rfl

private theorem projectCostModel_chargedDimension (dimension : BudgetDimension) (shadow : Bool)
    (amount : UInt64) : projectCostModel (chargedDimension dimension shadow amount) =
      projectCostModel dimension := by
  cases shadow <;> rfl

private theorem chargeResources_schedule (budget : BudgetImpl) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) (count : U32) (tracked : Option Code.budget.CostTracker) :
    schedule (chargeResources budget kind iterations input count tracked).2 = schedule budget := by
  cases tracked <;> cases exceeded : overLimit
    (chargedDimension budget.cpu_insns budget.is_in_shadow_mode
      (chargeAmount budget.cpu_insns kind iterations input)) budget.is_in_shadow_mode <;>
    simp [chargeResources, exceeded, putTracker, schedule, projectCostModel_chargedDimension]

/-- Charging preserves the CPU and memory cost tables in every return branch. -/
theorem impl_charge_preserves_schedule (budget : BudgetImpl) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) :
    schedule (implCharge budget kind iterations input).2 = schedule budget := by
  cases shadow : budget.is_in_shadow_mode
  · cases tracked : (trackerAt budget kind).inputs <;> cases input <;>
      simp [implCharge, shadow, tracked, putTracker_schedule, chargeResources_schedule]
  · simp [implCharge, shadow, chargeResources_schedule]

set_option maxHeartbeats 2000000 in
private theorem implCharge_meter (budget : BudgetImpl) (kind : ContractCostType) (iterations : U64)
    (input : Option U64) :
    let expected := bulkCharge (schedule budget) (meter budget) (costType kind) (toWord iterations) (input.map toWord)
    ((implCharge budget kind iterations input).1, meter (implCharge budget kind iterations input).2) =
      (ofMeterResult expected.1, expected.2) := by
  simp only [bulkCharge, schedule, evaluate_projectCostModel]
  have mode : (meter budget).inShadowMode = budget.is_in_shadow_mode := rfl
  rw [mode]
  cases shadow : budget.is_in_shadow_mode
  · simp only [shadow, Bool.false_eq_true, ite_false, chargeNormal, implCharge, meter_tracker]
    cases tracked : (trackerAt budget kind).inputs <;> cases input <;>
      simp only [tracked, projectTracker, Option.map_none, Option.map_some, chargeResources, shadow,
        meter_putTracker, ofMeterResult, meterCount_step, record, limitResult, finish]
    all_goals
      try split
    all_goals
      try simp only [meter_putTracker]
      simp_all (config := { contextual := true }) [projectTracker, normalBudget, meter,
        chargedDimension, overLimit, normalDimension, Dimension.charge, nativeAdd, toWord_fromWord,
        meterCount_step, -UInt64.not_lt]
    all_goals split <;> simp_all [-UInt64.not_lt]
  · simp only [shadow, ite_true, chargeShadow, implCharge, chargeResources,
      Option.map_none, putTracker, limitResult, finish]
    simp [meter, normalBudget, chargedDimension, shadow, overLimit, normalDimension, toWord_fromWord]
    split
    · simp_all [toWord_fromWord, ofMeterResult]
    · simp_all [toWord_fromWord]
      split <;> simp_all [ofMeterResult]

/-- Results and the complete Lean meter agree for any native cost type,
including retained writes on input mismatch and resource-limit failures. -/
theorem impl_charge_meter_projection (budget : BudgetImpl) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) :
    let expected := bulkCharge (schedule budget) (meter budget) (costType kind) (toWord iterations) (input.map toWord)
    ∃ next, BudgetImpl.charge budget kind iterations input = .ok (ofMeterResult expected.1, next) ∧
      meter next = expected.2 ∧ schedule next = schedule budget := by
  dsimp only
  rw [impl_charge_spec]
  have transition := implCharge_meter budget kind iterations input
  exact ⟨_, congrArg (fun result => Result.ok (result.1, (implCharge budget kind iterations input).2)) transition,
    congrArg Prod.snd transition, impl_charge_preserves_schedule budget kind iterations input⟩

private def borrowErrorCode : soroban_env_common.error.Error :=
  (read_discriminant ScErrorType.Context, read_discriminant ScErrorCode.InternalError)

def failedBorrow : Code.host.error.HostError :=
  { error := borrowErrorCode, info := none }

/-- The original host helper maps borrow contention to `Context/InternalError`.
The borrow primitive is modeled on one live RefCell. -/
theorem try_borrow_mut_or_err_spec {T : Type} (cell : core.cell.RefCell T) :
    try_borrow_mut_or_err cell = .ok (
      if cell.borrowCount = 0 then .Ok ⟨cell.contents⟩ else .Err borrowErrorCode,
      fun _ => ()) := by
  by_cases available : cell.borrowCount = 0 <;>
    simp [try_borrow_mut_or_err, core.cell.RefCell.try_borrow_mut,
      core.cell.RefCell.acquireMut, available, core.result.Result.map_err_refmut,
      core.result.Result.map_err,
      Code.host.error.TryBorrowOrErrRefCellT.try_borrow_mut_or_err.closure.Insts.CoreOpsFunctionFnOnceTupleBorrowMutErrorError.call_once,
      soroban_env_common.error.Error.from_type_and_code, borrowErrorCode]

/-- The state model exposes acquisition, the charge's BudgetImpl writeback,
and release of the sole mutable guard. -/
def bulkChargeWithRefCell (cell : core.cell.RefCell BudgetImpl) (kind : ContractCostType)
    (iterations : U64) (input : Option U64) :
    core.result.Result Unit Code.host.error.HostError × core.cell.RefCell BudgetImpl :=
  match cell.acquireMut with
  | none => (.Err failedBorrow, cell)
  | some (held, guard) =>
    let (output, next) := implCharge guard.contents kind iterations input
    (output, held.releaseMut ⟨next⟩)

/-- The Aeneas extraction observes the returned Rust result. The companion
cell state is supplied by the modeled lifecycle. -/
theorem bulk_charge_result_projection (cell : core.cell.RefCell BudgetImpl)
    (kind : ContractCostType) (iterations : U64) (input : Option U64) :
    Budget.bulk_charge cell kind iterations input =
      .ok (bulkChargeWithRefCell cell kind iterations input).1 := by
  by_cases available : cell.borrowCount = 0 <;>
    simp [Budget.bulk_charge, alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref,
      try_borrow_mut_or_err_spec, core.result.Result.Insts.CoreOpsTry.branch_mut,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut,
      impl_charge_spec, bulkChargeWithRefCell, core.cell.RefCell.acquireMut, available,
      Code.host.error.HostError.Insts.CoreConvertFrom.from, core.convert.FromSame.from, failedBorrow]
  cases implCharge cell.contents kind iterations input
  rfl

theorem bulk_charge_contended_cell (cell : core.cell.RefCell BudgetImpl)
    (kind : ContractCostType) (iterations : U64) (input : Option U64) (busy : cell.borrowCount ≠ 0) :
    bulkChargeWithRefCell cell kind iterations input = (.Err failedBorrow, cell) := by
  simp [bulkChargeWithRefCell, core.cell.RefCell.acquireMut, busy]

/-- The modeled guard publishes the inner state on either charge result. -/
theorem bulk_charge_releases_and_writes_back (cell : core.cell.RefCell BudgetImpl)
    (kind : ContractCostType) (iterations : U64) (input : Option U64) (free : cell.borrowCount = 0) :
    let charged := implCharge cell.contents kind iterations input
    bulkChargeWithRefCell cell kind iterations input =
      (charged.1, ⟨0, charged.2⟩) := by
  simp [bulkChargeWithRefCell, core.cell.RefCell.acquireMut, core.cell.RefCell.releaseMut, free]

/-- The native outer return, modeled guard writeback, and shared meter agree
on every exclusive charge, including rejection after partial charging. -/
theorem bulk_charge_meter_projection (cell : core.cell.RefCell BudgetImpl)
    (kind : ContractCostType) (iterations : U64) (input : Option U64) (free : cell.borrowCount = 0) :
    let expected := bulkCharge (schedule cell.contents) (meter cell.contents)
      (costType kind) (toWord iterations) (input.map toWord)
    ∃ next, Budget.bulk_charge cell kind iterations input = .ok (ofMeterResult expected.1) ∧
      bulkChargeWithRefCell cell kind iterations input = (ofMeterResult expected.1, ⟨0, next⟩) ∧
      meter next = expected.2 ∧ schedule next = schedule cell.contents := by
  dsimp only
  obtain ⟨next, returned, metered, unchanged⟩ :=
    impl_charge_meter_projection cell.contents kind iterations input
  rw [impl_charge_spec] at returned
  have charged := Result.ok_injective returned
  have released := bulk_charge_releases_and_writes_back cell kind iterations input free
  dsimp only at released
  rw [charged] at released
  exact ⟨next, (bulk_charge_result_projection cell kind iterations input).trans
    (congrArg (fun result => Result.ok result.1) released), released, metered, unchanged⟩

/-- The outer fuel query borrows the same budget cell exclusively. The
translated result exposes a borrow failure without evaluating the fuel quote. -/
theorem outer_fuel_result_projection (cell : core.cell.RefCell BudgetImpl) :
    Budget.get_wasmi_fuel_remaining cell =
      if cell.borrowCount = 0 then BudgetImpl.get_wasmi_fuel_remaining cell.contents
      else .ok (.Err failedBorrow) := by
  by_cases available : cell.borrowCount = 0 <;>
    simp [Budget.get_wasmi_fuel_remaining, alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref,
      try_borrow_mut_or_err_spec, core.result.Result.Insts.CoreOpsTry.branch_mut,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.cell.RefMut.Insts.CoreOpsDerefDeref.deref, available,
      Code.host.error.HostError.Insts.CoreConvertFrom.from, core.convert.FromSame.from, failedBorrow]

/-- The native CPU budget-to-fuel conversion uses the Wasm instruction rate
and a denominator of at least one. -/
theorem get_wasmi_fuel_remaining_spec (budget : BudgetImpl) :
    BudgetImpl.get_wasmi_fuel_remaining budget =
      .ok (.Ok (fromWord (UInt64.ofNat
        (budget.cpu_insns.limit.val - budget.cpu_insns.net_count.val) /
        max (toWord (wasmInsnCost budget.cpu_insns).const_term) 1))) := by
  rw [BudgetImpl.get_wasmi_fuel_remaining, get_remaining_spec, bind_ok, get_cost_model_spec, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, max_matches, lift]
  let remaining := fromWord (UInt64.ofNat
    (budget.cpu_insns.limit.val - budget.cpu_insns.net_count.val))
  let rate := fromWord (max (toWord (wasmInsnCost budget.cpu_insns).const_term) 1)
  have divided := safe_div_spec remaining rate
  change Result.ok (core.result.Result.Ok (E := Code.host.error.HostError)
    (core.option.Option.unwrap_or (U64.checked_div remaining rate) 0#u64)) =
    Result.ok (core.result.Result.Ok (E := Code.host.error.HostError)
      (fromWord (toWord remaining / toWord rate)))
  rw [ScaledU64.safe_div] at divided
  cases checked : U64.checked_div remaining rate <;>
    simp only [checked, lift, bind_ok, core.option.Option.unwrap_or] at divided ⊢ <;>
    rw [Result.ok_injective divided]

/-- The Lean fuel model reads the translated budget through its CPU limit,
usage and Wasm instruction rate. -/
theorem available_wasmi_fuel_matches_host (budget : BudgetImpl)
    (schedule : Schedule) (meter : Meter)
    (limit : meter.normal.cpu.limit = toWord budget.cpu_insns.limit)
    (usage : meter.normal.cpu.consumed = toWord budget.cpu_insns.net_count)
    (rate : (schedule.cpu CostType.wasmInsnExec).constant =
      toWord (wasmInsnCost budget.cpu_insns).const_term) :
    BudgetImpl.get_wasmi_fuel_remaining budget =
      .ok (.Ok (fromWord (availableWasmiFuel schedule meter))) := by
  rw [get_wasmi_fuel_remaining_spec, availableWasmiFuel, limit, usage, rate]
  rfl

end NativeBudget.Bridge
