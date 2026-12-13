"""Infer a total capped split and prove it against a native extraction."""

from .infer import _Expr, _IDENT, _Unsupported, _check, method_parser
from .manifest import IDENT


def _match(source, endpoint, inputs):
    p = method_parser(source, endpoint)
    p.expect("(")
    env = p.take()
    _check(_IDENT.fullmatch(env))
    p.expect(":")
    if p.accept("soroban_sdk"):
        p.expect("::")
    p.expect("Env", ",")
    amount = p.name()
    p.expect(":", "u32", ",")
    requested = p.name()
    _check([amount, requested] == [arg.get("name") for arg in inputs])
    p.expect(":", "u32")
    p.accept(",")
    p.expect(")", "->", "(", "u32", ",", "u32", ")", "{", "let")
    fee = p.name()
    _check(len({env, amount, requested, fee}) == 4)
    if p.accept(":"):
        p.expect("u32")
    p.expect("=")
    _check(p.peek() == "if" and p.expr({amount: _Expr("x"), requested: _Expr("y")}).term == "min(x,y)")
    p.expect(";")
    explicit = p.accept("return")
    p.expect("(", amount, "-", fee, ",", fee, ")")
    if explicit:
        p.expect(";")
    p.expect("}")


def capped_rule(source: str, abi: dict, root: str) -> tuple | None:
    """Match the ABI and complete Rust method. Only Lean decides the proof."""
    endpoint, inputs = abi.get("name"), abi.get("inputs")
    if not (isinstance(endpoint, str) and _IDENT.fullmatch(endpoint)
            and IDENT.fullmatch(root) and root.endswith("." + endpoint)
            and isinstance(inputs, list) and len(inputs) == 2
            and all(isinstance(arg, dict) and arg.get("type") == "u32" for arg in inputs)
            and abi.get("outputs") == [{"tuple": {"value_types": ["u32", "u32"]}}]):
        return None
    try:
        _match(source, endpoint, inputs)
    except (_Unsupported, RecursionError):
        return None
    name = "ScalarRule.exact"
    common = dict(id="u32-capped-fee", kind="rule", endpoints=[endpoint],
                  statement=f"{endpoint} succeeds and returns net and charge totaling the first input. "
                            "The charge equals the smaller input.")
    prop = dict(**common, theorem=name)
    goal = dict(**common, requires=["extracted_source"], source="Inferred from the Rust capped split.",
                inputs="Every pair of u32 arguments in ABI order.", observations=["net", "charge"],
                assumptions=["The extracted method uses no host effects. Env is modeled by Unit."],
                failure="Failure is forbidden.", witness="All inputs succeed, including (0, 0).")
    header = """import EndpointScan
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result

"""
    claim = f"""∀ (env : soroban_sdk.env.Env) (amount requested : Std.U32),
    {root} env amount requested ⦃ net charged =>
      net.val + charged.val = amount.val ∧ charged.val = min amount.val requested.val ∧
      charged.val ≤ requested.val ⦄"""
    signature = header + f"""example : soroban_sdk.env.Env = Unit := rfl
def {name} : Prop :=
  {claim}
"""
    proof = header + f"""theorem {name} : {claim} := by
  intro env amount requested
  unfold {root}
  split <;> simp only [bind_ok] <;>
    apply WP.spec_bind (Std.U32.sub_spec (by scalar_tac)) <;>
    intro net hNet <;> simp [WP.spec_ok, WP.uncurry'] <;> scalar_tac
"""
    return prop, goal, signature, proof
