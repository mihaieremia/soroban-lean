"""Recognize complete quantified arithmetic rules against the scanned ABI."""
import re

from .execution import require


def quantified_rule(text, abi):
    if not abi:
        return None
    args = abi["inputs"]
    names = [arg["name"] for arg in args]
    types = [arg["type"] for arg in args]
    if not names or len(set(names)) != len(names) or not all(
            re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name) for name in names):
        return None
    ty = types[0]
    if ty not in ("u32", "u64", "u128", "i64", "i128") or abi["outputs"] != [ty] or types != [ty] * len(args):
        return None
    claim = text.removesuffix(".")
    # Use fixed binder names, never splice document text or ABI names into Lean.
    if len(args) == 1 and ty.startswith("i"):
        for comparator, op in (("larger", "max"), ("smaller", "min")):
            for suffix in ("", " amount"):
                subject = names[0] + suffix
                if claim == (f"For every signed {ty} {subject}, succeed and return the {comparator} "
                             f"of zero and the {subject}"):
                    return dict(proposition=f"∀ (env : soroban_sdk.env.Env) (x : Std.{ty.upper()}), "
                                f"{{root}} env x ⦃ r => r.val = {op} 0 x.val ⦄")
    if len(args) != 2:
        return None
    a, b = names
    for quantifier in ("any", "every", "all"):
        for pair in (f"{a} and {b}", f"{a} amount and {b}", f"{a} and {b} amount"):
            for domain in (pair, f"{ty} {pair}", f"{ty} {pair} values"):
                prefix = f"For {quantifier} {domain}, succeed and return "
                if not claim.startswith(prefix):
                    continue
                body = claim[len(prefix):]
                for comparator, op, noun in (("larger", "max", "maximum"), ("smaller", "min", "minimum")):
                    if body in (f"their {noun}", f"the {comparator} input"):
                        if ty == "u32":
                            return dict(operation=op)
                        return dict(proposition=f"∀ (env : soroban_sdk.env.Env) (x y : Std.{ty.upper()}), "
                                    f"{{root}} env x y ⦃ r => r.val = {op} x.val y.val ⦄")
                if ty == "u32":
                    if body == "their absolute difference":
                        return dict(operation="expr", formula="iflt(x,y,sub(y,x),sub(x,y))")
                    if body == f"zero if {a} is less than {b}, otherwise return {a} minus {b}":
                        return dict(operation="expr", formula="iflt(x,y,0,sub(x,y))")
                return None
    if ty != "u32":
        return None
    if claim == f"Whenever {b} is at most {a}, succeed and return {a} minus {b}":
        return dict(operation="sub")
    guard, sep, body = claim.partition(" fits in u32, succeed and return ")
    if not sep or not guard.startswith("Whenever "):
        return None
    expr = guard.removeprefix("Whenever ")
    for symbol, op, noun in (("+", "add", "sum"), ("plus", "add", "sum"),
                             ("*", "mul", "product"), ("times", "mul", "product")):
        base = f"{a} {symbol} {b}"
        if expr == base and body in (expr, f"this {noun}"):
            return dict(operation=op)
        if body == expr and expr.startswith(base + " plus "):
            constant = expr[len(base + " plus "):]
            require(re.fullmatch(r"0|[1-9][0-9]{0,9}", constant) and int(constant) < 2**32,
                    "expected a u32 offset")
            return dict(operation="expr", formula=f"add({op}(x,y),{constant})")
    return None
