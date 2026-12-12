"""One checked shape for a scaled charge. The requirement owner chooses the policy."""
import re

from .execution import require

FEE = re.compile(r"fee-(floor|ceiling)-([1-9][0-9]{0,9})")


def parameters(operation):
    match = FEE.fullmatch(operation)
    if not match:
        return None
    scale = int(match[2])
    if not 2 <= scale < 2**32:
        return None
    return match[1], scale


def rule(module, root, endpoint, operation, source):
    require(parameters(operation), "select floor or ceiling and a scale between 2 and 4294967295")
    rounding, scale = parameters(operation)
    ceiling = rounding == "ceiling"
    offset = scale - 1
    statement = (f"{endpoint} returns (net, charge) totaling amount. Charge equals the {rounding} "
                 f"of amount times rate divided by {scale} for rates from zero through {scale}.")
    common = dict(id="u32-" + operation, kind="rule", endpoints=[endpoint], statement=statement)
    goal = dict(**common, requires=["extracted_source"], source=source,
                inputs=f"Every u32 amount followed by a u32 rate at most {scale}.",
                assumptions=["The extracted method uses no host effects. Env is modeled by Unit."],
                observations=["net", "charge"], failure="Failure is forbidden in the stated domain.",
                witness="Total success includes amount one and rate one.")
    name = "ScalarRule.exact"
    header = f"""import {module}
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result

"""
    product = "amount.val * rate.val"
    numerator = f"({product} + {offset})" if ceiling else product
    claim = f"""∀ (env : soroban_sdk_aeneas_shim.Env) (amount rate : Std.U32),
  rate.val ≤ {scale} →
  {root} env amount rate ⦃ net charged =>
    net.val + charged.val = amount.val ∧ charged.val = {numerator} / {scale} ⦄"""
    signature = header + f"""example : soroban_sdk_aeneas_shim.Env = Unit := rfl
def {name} : Prop :=
  {claim}
"""
    dividend = "numerator" if ceiling else "product"
    adjust = f"""  apply WP.spec_bind (Std.U64.add_spec (x := product) (y := {offset}#u64) (by
    rw [Std.U64.max_eq]
    change product.val + {offset} ≤ 2^64 - 1
    omega))
  intro numerator hnumerator
  change numerator.val = product.val + {offset} at hnumerator
""" if ceiling else ""
    proof = header + f"""private theorem widen (x : Std.U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have bound : x.val < 2^32 := x.bv.isLt
  apply Nat.mod_eq_of_lt
  change x.val < 2^64
  omega

theorem {name} : {claim} := by
  intro env amount rate valid
  unfold {root}
  simp only [lift, bind_ok]
  try
    split
    · rename_i h
      change rate.val > {scale} at h
      omega
  have ha : amount.val < 2^32 := amount.bv.isLt
  have lim := Nat.mul_le_mul_left amount.val valid
  have fits : (UScalar.cast .U64 amount).val * (UScalar.cast .U64 rate).val ≤ Std.U64.max := by
    rw [widen, widen, Std.U64.max_eq]
    change amount.val * rate.val ≤ 2^64 - 1
    omega
  apply WP.spec_bind (Std.U64.mul_spec (x := UScalar.cast .U64 amount) (y := UScalar.cast .U64 rate) fits)
  intro product hp
  rw [widen, widen] at hp
{adjust}  apply WP.spec_bind (Std.U64.div_spec {dividend} (y := {scale}#u64) (by decide))
  intro quotient hq
  change quotient.val = {dividend}.val / {scale} at hq
  have cast : (UScalar.cast .U32 quotient).val = quotient.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    change quotient.val < 2^32
    omega
  apply WP.spec_bind (Std.U32.sub_spec (x := amount) (y := UScalar.cast .U32 quotient) (by omega))
  intro net hn
  simp [WP.spec_ok, WP.uncurry']
  omega
"""
    return dict(**common, theorem=name), goal, signature, proof


def witness(root, operation):
    rounding, scale = parameters(operation)
    charge = int(rounding == "ceiling")
    # At (1,1), floor = 0 and ceiling = 1 for every supported denominator.
    expected, opposite = [1 - charge, charge], [charge, 1 - charge]
    net, paid = opposite
    numerator = scale if paid else 1
    addition = (f"    have adjust : (1#u64 + {scale-1}#u64 : Result Std.U64) = ok {scale}#u64 := by rfl\n"
                if paid else "")
    proof = f"""  have observed := valid () 1#u32 1#u32 (by decide)
  have computed : {root} () 1#u32 1#u32 = ok ({net}#u32, {paid}#u32) := by
    have widen : UScalar.cast .U64 1#u32 = 1#u64 := by rfl
    have mul : (1#u64 * 1#u64 : Result Std.U64) = ok 1#u64 := by rfl
{addition}    have div : ({numerator}#u64 / {scale}#u64 : Result Std.U64) = ok {paid}#u64 := by rfl
    have down : UScalar.cast .U32 {paid}#u64 = {paid}#u32 := by rfl
    have sub : (1#u32 - {paid}#u32 : Result Std.U32) = ok {net}#u32 := by rfl
    simp [{root}, lift, bind_ok, widen, mul, {"adjust, " if paid else ""}div, down, sub]
  rw [computed, WP.spec_ok] at observed
  have mismatch : ({opposite[1]} : Nat) = {charge} := observed.2
  omega
"""
    return [1, 1], expected, opposite, proof
