import EndpointScan
import SorobanLean.Host.Budget

open Aeneas Aeneas.Std Result srbl_host30 SorobanLean.Host.Budget

namespace HostCostProof

def host (x : Std.U64) : UInt64 := ⟨x.bv⟩
def scalar (x : UInt64) : Std.U64 := ⟨x.toBitVec⟩

theorem product (x y : Std.U64) :
    core.num.U64.saturating_mul x y = ok (scalar (saturate (x.val * y.val))) := by
  rfl

theorem addition (x y : Std.U64) :
    core.num.U64.saturating_add x y = scalar (saturate (x.val + y.val)) := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  rw [min_comm]
  rw [show UScalar.max UScalarTy.U64 = ceiling by simp [U64.max, U64.numBits, ceiling]]
  rfl

theorem divide (x : Std.U64) :
    model.ScaledU64.unscale x = ok (scalar (host x >>> 7)) := by
  unfold model.ScaledU64.unscale model.COST_MODEL_LIN_TERM_SCALE_BITS
  rfl

theorem charge_refines (c l n : Std.U64) (input : Option Std.U64) :
    srbl_host30.charge c l n input =
      ok (core.result.Result.Ok (scalar
        (Component.evaluate ⟨host c, host l⟩ (host n) (input.map host)))) := by
  cases input with
  | none =>
    simp only [srbl_host30.charge,
      model.MeteredCostComponent.Insts.Srbl_host30ModelHostCostModel.evaluate, product, bind_ok, Option.map, Component.evaluate]
    rfl
  | some x =>
    simp only [srbl_host30.charge, model.MeteredCostComponent.Insts.Srbl_host30ModelHostCostModel.evaluate,
      model.ScaledU64.saturating_mul, model.ScaledU64.is_zero, product, bind_ok, decide_eq_true_eq]
    split
    · rename_i h
      subst l
      have again (a : Nat) : saturate (saturate a).toNat = saturate a := by
        rw [saturate_spec, saturate, saturate, min_assoc, min_self]
      simp only [Component.evaluate, Option.map, show host 0#u64 = 0 by rfl,
        UInt64.toNat_zero, Nat.zero_mul, show saturate 0 = 0 by rfl,
        show (0 : UInt64) >>> 7 = 0 by rfl, Nat.add_zero, again]
      rfl
    · simp only [divide, bind_ok, lift, addition]
      rfl

end HostCostProof
#audit_local_soroban_theorem HostCostProof.charge_refines
#emit_soroban_theorem_type HostCostProof.charge_refines
#assert_module_standard_axioms
