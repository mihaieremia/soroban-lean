"""Generate exact success laws for small pure methods in native SDK extractions."""
import re

from .infer import _Unsupported, _check, method_parser
from .manifest import IDENT

_TYPES = {k: "Std." + k.upper() for k in ("u32", "u64", "u128", "i32", "i64", "i128")}
_TYPES["bool"] = "Bool"
_COMPARE = {"==": "=", "!=": "≠", "<": "<", "<=": "≤", ">": ">", ">=": "≥"}
_HEADER = """import EndpointScan
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result

"""


def _atom(token, variables, kind):
    if token in variables:
        name, typ = variables[token]
        _check(kind == typ)
        return name if kind == "bool" else name + ".val"
    if kind == "bool":
        _check(token in ("true", "false"))
        return token
    _check(re.fullmatch(r"[0-9][0-9_]{0,76}(?:" + kind + ")?", token))
    n = int(token.removesuffix(kind).replace("_", ""))
    _check(n < 2 ** (int(kind[1:]) - kind.startswith("i")))
    return str(n)


def _condition(parser, variables):
    neg = parser.accept("!")
    a = parser.take()
    if parser.peek() not in _COMPARE:
        value = _atom(a, variables, "bool")
        if neg:
            value = f"(decide (¬ {value}))"
        if parser.peek() in ("&", "|"):
            op = parser.take()
            parser.expect(op)
            value = f"({value} {op * 2} {_atom(parser.take(), variables, 'bool')})"
        return value
    _check(not neg)
    op = _COMPARE[parser.take()]
    b = parser.take()
    kind = variables[a if a in variables else b][1]
    return f"decide ({_atom(a, variables, kind)} {op} {_atom(b, variables, kind)})"


def _body(parser, variables, kind):
    """Return Lean output, domain hypotheses, and a witness for checked arithmetic."""
    if parser.accept("if"):
        cond = _condition(parser, variables)
        parser.expect("{")
        yes = _atom(parser.take(), variables, kind)
        parser.expect("}", "else", "{")
        no = _atom(parser.take(), variables, kind)
        parser.expect("}")
        return f"(if {cond} then {yes} else {no})", [], 0
    if kind == "bool":
        return _condition(parser, variables), [], 0
    a = _atom(parser.take(), variables, kind)
    if parser.peek() not in ("+", "-", "*"):
        return a, [], 0
    op = parser.take()
    b = _atom(parser.take(), variables, kind)
    _check(not (a.isdigit() and b.isdigit()))
    value = f"({a} {op} {b})"
    maximum = f"{value} ≤ {_TYPES[kind]}.max"
    if kind.startswith("i"):
        return value, [f"{_TYPES[kind]}.min ≤ {value}", maximum], 0
    if op == "-":
        return value, [f"{b} ≤ {a}"], int(b) if b.isdigit() else 0
    return value, [maximum], 0


def _generate(source, abi, root):
    ep = abi["name"]
    _check(IDENT.fullmatch(root) and root.split(".")[-1] == ep)
    kind, = abi["outputs"]
    _check(kind in _TYPES and len(abi["inputs"]) <= 8)
    parser = method_parser(source, ep)
    parser.expect("(")
    variables = {}
    binders = {}
    env = None
    if parser.peek() != ")" and parser.tokens[parser.i + 2] in ("Env", "soroban_sdk"):
        env = parser.take()
        parser.expect(":")
        if parser.accept("soroban_sdk"):
            parser.expect("::")
        parser.expect("Env")
        binders["env"] = "soroban_sdk.env.Env"
        if abi["inputs"]:
            parser.expect(",")
    for i, item in enumerate(abi["inputs"]):
        if i:
            parser.expect(",")
        arg, typ = item["name"], item["type"]
        _check(arg == parser.name() and arg not in variables and arg != env and typ in _TYPES)
        parser.expect(":", typ)
        name = f"arg{i}"
        variables[arg] = name, typ
        binders[name] = _TYPES[typ]
    parser.accept(",")
    parser.expect(")", "->", kind, "{")
    explicit = parser.accept("return")
    term, bounds, witness = _body(parser, variables, kind)
    if explicit:
        parser.expect(";")
    parser.expect("}")
    domain = " ∧ ".join(bounds)
    names = " ".join(binders)
    typed = " ".join(f"({n} : {t})" for n, t in binders.items())
    result = "result" if kind == "bool" else "result.val"
    quantifier = f"∀ {typed},\n    " if typed else ""
    claim = quantifier + "".join(b + " →\n    " for b in bounds)
    claim += f"{root} {names} ⦃ result => {result} = {term} ⦄"
    theorem = "ScalarRule.exact"
    common = dict(id="exact-" + ep, kind="rule", endpoints=[ep],
                  statement=f"{ep} succeeds and returns {term} on {domain or 'all inputs'}.")
    values = [str(witness if typ == kind else 0) if typ != "bool" else "false"
              for _, typ in variables.values()]
    goal = dict(**common, source="Inferred from the Rust method body.", requires=["extracted_source"],
                inputs="ABI order, counting from arg0. " + (typed or "No arguments."),
                assumptions=["The method uses no host effects."] + (["Env is modeled by Unit."] if env else []),
                observations=["returned " + kind], failure="No failure in the stated domain.",
                witness=f"Inputs in ABI order ({', '.join(values)}) satisfy the domain.")
    sig = _HEADER
    if env:
        sig += "example : soroban_sdk.env.Env = Unit := rfl\n"
    if bounds:
        args = [n for n, t in binders.items() if t == _TYPES[kind]]
        values = ", ".join([f"{witness}#{kind}"] * len(args))
        sig += f"example : ∃ {' '.join(args)} : {_TYPES[kind]}, {domain} := by\n"
        sig += f"  refine ⟨{values}, ?_⟩\n  scalar_tac\n"
    sig += f"def {theorem} : Prop :=\n  {claim}\n"
    proof = _HEADER + f"theorem {theorem} : {claim} := by\n"
    if names:
        proof += f"  intro {names}\n"
    if bounds:
        proof += "  intros\n"
    proof += f"  unfold {root}\n"
    if bounds:
        proof += "  step <;> scalar_tac\n"
    else:
        split = "repeat' split\n  all_goals " if term.startswith("(if ") or "&&" in term or "||" in term else ""
        proof += f"  {split}simp only [WP.spec_ok] <;> scalar_tac\n"
    return dict(**common, theorem=theorem), goal, sig, proof


def simple_rule(source: str, abi: dict, root: str) -> tuple | None:
    try:
        return _generate(source, abi, root)
    except (_Unsupported, KeyError, TypeError, ValueError, IndexError):
        return None
