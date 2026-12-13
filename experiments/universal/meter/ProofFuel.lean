import Meter.Funs
import FuelCounter

namespace ProductionMeter
open Aeneas Aeneas.Std srbl_host30 SorobanLean.Host
open soroban_env_host.budget dimension soroban_wasmi.store
open stellar_xdr.generated.contract_cost_type

def host (x : Std.U64) : UInt64 := ⟨x.bv⟩
def scalar (x : UInt64) : Std.U64 := ⟨x.toBitVec⟩
def project (d : BudgetDimension) : Budget.Dimension :=
  ⟨host d.limit, host d.net_count, host d.peak_count⟩
def budget (b : BudgetImpl) : Budget.State := ⟨project b.cpu_insns, project b.mem_bytes⟩
def counter (f : Fuel) : FuelCounter.Counter := ⟨host f.remaining, host f.total⟩

theorem consumed (f : Fuel) :
    f.fuel_consumed = .ok (scalar (FuelCounter.consumed (counter f))) := by rfl

def zero : Fuel := ⟨0#u64, 0#u64⟩

theorem reset (f : Fuel) : f.reset_fuel = .ok zero ∧
    counter zero = FuelCounter.reset (counter f) := by exact ⟨rfl, rfl⟩

theorem supply (v : Std.U64) : zero.add_fuel v = .ok ⟨v, v⟩ := by
  have h : U64.checked_add 0#u64 v = some v := by
    have hc := core.num.checked_add_UScalar_bv_spec 0#u64 v
    unfold U64.checked_add
    split at hc
    · rename_i z eq
      rw [eq, Option.some.injEq, UScalar.eq_equiv_bv_eq, hc.2.2]
      exact BitVec.zero_add _
    · have lt := U64.le_max v
      rw [show UScalar.max UScalarTy.U64 = 18446744073709551615 by simp [U64.max,U64.numBits], show (0#u64).val = 0 by rfl] at hc
      omega
  simp only [Fuel.add_fuel, zero, lift, h, bind_ok, srbl_host30.core.option.Option.unwrap_or_else]
  have hw : core.num.U64.wrapping_add 0#u64 v = v := by
    rw [UScalar.eq_equiv_bv_eq]
    exact BitVec.zero_add _
  rw [hw]
  exact bind_ok v (fun i => Result.ok (Fuel.mk v i))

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
      d.get_cost_model ty = Result.ok (.Ok c) := by
  have length : d.cost_models.to_slice.val.length = 95 := by simp
  have bound : (index ty).val < d.cost_models.to_slice.val.length := by rw [length]; exact index_lt ty
  let c := d.cost_models.to_slice.val[(index ty).val]
  have h := List.getElem?_eq_getElem bound
  exact ⟨c, h, by simp only [BudgetDimension.get_cost_model, lift, bind_ok, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq]; unfold index at h; rw [h]; simp only [srbl_host30.core.option.Option.ok_or_else, bind_ok]; rfl⟩


theorem remaining (d : BudgetDimension) :
    d.get_remaining = .ok (scalar (project d).remaining) := by
  simp only [BudgetDimension.get_remaining, core.num.U64.saturating_sub,
    UScalar.saturating_sub, Nat.zero_max]
  rfl

theorem replenish (b : BudgetImpl) :
    ∃ c, b.cpu_insns.cost_models.to_slice.val[(index .WasmInsnExec).val]? = some c ∧
      b.get_wasmi_fuel_remaining = .ok (.Ok (scalar
        ((budget b).fuelRemaining (host c.const_term)))) := by
  obtain ⟨c, h, get⟩ := lookup b.cpu_insns .WasmInsnExec
  refine ⟨c,h,?_⟩
  simp only [BudgetImpl.get_wasmi_fuel_remaining, remaining, get, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, lift, U64.checked_div]
  let d := core.cmp.impls.OrdU64.max c.const_term 1#u64
  have maxval : d.val = max c.const_term.val 1 :=
    core.cmp.impls.OrdU64.max_val c.const_term 1#u64
  have div := core.num.checked_div_UScalar_bv_spec (scalar (project b.cpu_insns).remaining) d
  split at div
  · rename_i val eq
    rw [eq]
    have hv : host d = max (host c.const_term) 1 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_max]
      exact maxval
    have hc : val = scalar ((budget b).fuelRemaining (host c.const_term)) := by
      rw [Budget.State.fuelRemaining, ← hv, UScalar.eq_equiv_bv_eq]
      exact div.2.2
    rw [hc]
    rfl
  · omega

end ProductionMeter
#assert_module_standard_axioms
#emit_soroban_theorem_type ProductionMeter.consumed
#emit_soroban_theorem_type ProductionMeter.reset
#emit_soroban_theorem_type ProductionMeter.supply
#emit_soroban_theorem_type ProductionMeter.lookup
#emit_soroban_theorem_type ProductionMeter.replenish
