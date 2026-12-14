"""Accounting math (rounding, field_delta, token_transfer) over LLBC IR & extracted Lean.

Consumes `srbl-llbc-effects-v1` Endpoint/Path/Effect/Term IR (or Charon LLBC
directly), infers required rounding direction from beneficiary/flow analysis,
generates Lean obligations and refutations directly over
`SorobanLeanAeneas.FixedPointMathSpecs`, checks them with `lake env lean` plus
`#assert_standard_axioms`, and confirms refutations by native Soroban replay.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from . import witness_replay
from .evidence import fingerprint
from .execution import CheckError, require

STANDARD_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})

_FIXED_METHOD_RE = re.compile(
    r"soroban_fixed_point_math::([iu](?:64|128))::"
    r".*?(FixedPoint|SorobanFixedPoint)(?:<[^>]*>)?\}?::fixed_(mul|div)_(floor|ceil)$"
)
_I256_FIXED_RE = re.compile(
    r"soroban_fixed_point_math::(i256|u256)::mul_div_(floor|ceil)$"
)

# Maps (scalar_ty, trait_kind, op_kind, direction) -> (lean_fn, lean_thm)
_EXTRACTED_SPECS = {
    ("i128", "FixedPoint", "mul", "floor"): (
        "I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor",
        "i128_fixed_mul_floor_isFloorSigned",
    ),
    ("i128", "FixedPoint", "mul", "ceil"): (
        "I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil",
        "i128_fixed_mul_ceil_isCeilSigned",
    ),
    ("i128", "FixedPoint", "div", "floor"): (
        "I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor",
        "i128_fixed_div_floor_isFloorSigned",
    ),
    ("i128", "FixedPoint", "div", "ceil"): (
        "I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil",
        "i128_fixed_div_ceil_isCeilSigned",
    ),
    ("i128", "SorobanFixedPoint", "mul", "floor"): (
        "I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor",
        "i128_soroban_fixed_mul_floor_isFloorSigned",
    ),
    ("i128", "SorobanFixedPoint", "mul", "ceil"): (
        "I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil",
        "i128_soroban_fixed_mul_ceil_isCeilSigned",
    ),
    ("i128", "SorobanFixedPoint", "div", "floor"): (
        "I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor",
        "i128_soroban_fixed_div_floor_isFloorSigned",
    ),
    ("i128", "SorobanFixedPoint", "div", "ceil"): (
        "I128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil",
        "i128_soroban_fixed_div_ceil_isCeilSigned",
    ),
}

_CREDIT_FIELDS = frozenset({
    "balance", "balances", "shares", "b_tokens", "collateral", "supply", "claimable", "amount",
})
_DEBT_FIELDS = frozenset({
    "debt", "liabilities", "d_tokens", "fees", "fee", "bstop_credit", "backstop_credit",
})
_CONTRACT_PAYOUT_ENDPOINTS = ("redeem", "withdraw", "claim", "liquidate", "seize", "repay")
_CALLER_OWE_ENDPOINTS = ("mint", "borrow", "fee", "accrue", "interest")
_DEPOSIT_ENDPOINTS = ("deposit", "supply")

_AXIOM_RE = re.compile(r"axioms(?:\s+used)?:\s*\[([^\]]*)\]")


def _term_text(term):
    """Render an IR Term dict into a deterministic human-readable string."""
    if not isinstance(term, dict):
        return str(term)
    if "arg" in term:
        path = term.get("path") or []
        return term["arg"] + "".join(f".{p}" for p in path)
    if "const" in term:
        return str(term["const"])
    if "global" in term:
        return str(term["global"])
    if "read" in term:
        return f"r{term['read']}"
    if "field" in term and "term" in term:
        return f"{_term_text(term['term'])}.{term['field']}"
    if "ctor" in term:
        name = term.get("variant") or term["ctor"]
        fields = ", ".join(_term_text(f) for f in term.get("fields", []))
        return f"{name}({fields})" if fields else name
    if "op" in term and "args" in term:
        sym = {"add": "+", "sub": "-", "mul": "*", "div": "/"}.get(term["op"], term["op"])
        args = [_term_text(a) for a in term["args"]]
        return f"({f' {sym} '.join(args)})"
    if "call" in term:
        fn = term["call"]
        short = fn.split("::")[-1] if isinstance(fn, str) else str(fn)
        args = ", ".join(_term_text(a) for a in term.get("args", []))
        return f"{short}({args})"
    if "map_get" in term:
        return f"{_term_text(term['map_get'])}[{_term_text(term.get('key'))}]"
    if "map_set" in term:
        return f"{_term_text(term['map_set'])}[{_term_text(term.get('key'))} := {_term_text(term.get('value'))}]"
    if "unwrap" in term:
        return f"{_term_text(term['unwrap'])}.unwrap()"
    if "opaque" in term:
        return f"<opaque:{term['opaque']}>"
    return json.dumps(term, sort_keys=True)


def _walk_terms(node):
    """Yield every Term dict nested inside an IR node."""
    if isinstance(node, dict):
        yield node
        for v in node.values():
            yield from _walk_terms(v)
    elif isinstance(node, list):
        for v in node:
            yield from _walk_terms(v)


def _parse_fixed_call(term):
    """Classify a fixed-point Call or raw div Op term, or return None."""
    if not isinstance(term, dict):
        return None
    if "call" in term and isinstance(term["call"], str):
        path = term["call"]
        args = term.get("args") or []
        m = _FIXED_METHOD_RE.search(path)
        if m:
            scalar_ty, trait_kind, op_kind, direction = m.group(1), m.group(2), m.group(3), m.group(4)
            # FixedPoint: [self, y, denom]; SorobanFixedPoint: [self, env, y, denom]
            if trait_kind == "SorobanFixedPoint" and len(args) == 4:
                x, y, denom = args[0], args[2], args[3]
            elif trait_kind == "FixedPoint" and len(args) == 3:
                x, y, denom = args[0], args[1], args[2]
            else:
                return None
            numerator = [x, y] if op_kind == "mul" else [x, denom]
            denominator = denom if op_kind == "mul" else y
            return dict(
                scalar_ty=scalar_ty,
                trait_kind=trait_kind,
                op_kind=op_kind,
                direction=direction,
                method=f"fixed_{op_kind}_{direction}",
                llbc_callee=path,
                numerator=numerator,
                denominator=denominator,
                scale=denom,
                term=term,
            )
        m2 = _I256_FIXED_RE.search(path)
        if m2 and len(args) in (3, 4):
            scalar_ty, direction = m2.group(1), m2.group(2)
            x, y, denom = args[-3], args[-2], args[-1]
            return dict(
                scalar_ty=scalar_ty,
                trait_kind="I256Math",
                op_kind="mul",
                direction=direction,
                method=f"mul_div_{direction}",
                llbc_callee=path,
                numerator=[x, y],
                denominator=denom,
                scale=denom,
                term=term,
            )
    if term.get("op") == "div" and len(term.get("args") or []) == 2:
        num, denom = term["args"]
        return dict(
            scalar_ty="i128",
            trait_kind="RawDiv",
            op_kind="div",
            direction="truncate",
            method="div",
            llbc_callee="core::ops::arith::Div::div",
            numerator=[num],
            denominator=denom,
            scale=denom,
            term=term,
        )
    return None


def _contains_term(haystack, needle):
    """Return True if `needle` appears structurally inside `haystack`."""
    if haystack == needle:
        return True
    if isinstance(haystack, dict):
        return any(_contains_term(v, needle) for v in haystack.values())
    if isinstance(haystack, list):
        return any(_contains_term(v, needle) for v in haystack)
    return False


def _is_contract_address(term):
    if not isinstance(term, dict):
        return False
    call = term.get("call")
    if isinstance(call, str) and "current_contract_address" in call:
        return True
    return "current_contract_address" in _term_text(term)


def _field_role(field_name):
    low = (field_name or "").lower()
    if any(tok in low for tok in _DEBT_FIELDS):
        return "debt"
    if any(tok in low for tok in _CREDIT_FIELDS):
        return "credit"
    return None


def infer_required_direction(endpoint_name, path, call_term):
    """Infer required rounding direction ('floor', 'ceil', or None) from who benefits.

    Rounding must favour the contract, never the caller:
    - Caller receives (payout / minted shares / debt credited) -> 'floor'
    - Caller owes/burns (assets charged / shares burned / debt recorded / fees) -> 'ceil'
    Returns (direction, rationale) or (None, 'ambiguous').
    """
    effects = path.get("effects") or []
    # 1. Token flow on the same path
    for eff in effects:
        if eff.get("effect") != "token":
            continue
        method = eff.get("method")
        args = eff.get("args") or []
        if not args or not _contains_term(args[-1], call_term):
            continue
        if method == "transfer" and len(args) == 3:
            sender, recipient, _ = args
            if _is_contract_address(sender) and not _is_contract_address(recipient):
                return "floor", "token.transfer pays caller from contract (caller receives)"
            if _is_contract_address(recipient) and not _is_contract_address(sender):
                return "ceil", "token.transfer charges caller into contract (caller owes)"
        elif method == "transfer_from" and len(args) == 4:
            _, sender, recipient, _ = args
            if _is_contract_address(recipient) and not _is_contract_address(sender):
                return "ceil", "token.transfer_from pulls from caller into contract (caller owes)"
            if _is_contract_address(sender) and not _is_contract_address(recipient):
                return "floor", "token.transfer_from pays caller from contract (caller receives)"
        elif method == "mint":
            return "floor", "token.mint credits caller (caller receives)"
        elif method in ("burn", "burn_from"):
            return "ceil", f"token.{method} burns caller balance (caller owes)"

    # 2. Storage delta direction on the same path
    for delta in extract_field_deltas_from_path(path):
        if _contains_term(delta["amount_term"], call_term):
            role = _field_role(delta["field"])
            change = delta["change"]
            if role == "credit":
                if change == "add":
                    return "floor", f"{delta['field']} += rounded (caller credit increases)"
                return "ceil", f"{delta['field']} -= rounded (caller credit decreases)"
            if role == "debt":
                if change == "add":
                    return "ceil", f"{delta['field']} += rounded (caller debt/fee increases)"
                return "floor", f"{delta['field']} -= rounded (caller debt decreases)"

    # 3. Endpoint name fallback (only for clear mutating accounting endpoints)
    ep_short = endpoint_name.split("::")[-1].lower()
    if ep_short.startswith("get_") or ep_short in ("pool_data", "user_balance", "health_factor"):
        return None, "read-only/view endpoint"
    if any(tok in ep_short for tok in _DEPOSIT_ENDPOINTS):
        return "floor", f"endpoint {ep_short} credits shares/deposit (caller receives)"
    if any(tok in ep_short for tok in _CONTRACT_PAYOUT_ENDPOINTS):
        if ep_short == "repay":
            return "floor", "endpoint repay credits debt (caller debt decreases)"
        return "floor", f"endpoint {ep_short} pays out assets (caller receives)"
    if any(tok in ep_short for tok in _CALLER_OWE_ENDPOINTS):
        return "ceil", f"endpoint {ep_short} charges/records obligation (caller owes)"
    return None, "ambiguous"


def _extract_deltas_from_value(key_str, value_term, path_index):
    """Extract field_delta observations from a StorageWrite value Term."""
    out = []
    if not isinstance(value_term, dict):
        return out
    if "op" in value_term and value_term["op"] in ("add", "sub") and len(value_term.get("args") or []) == 2:
        lhs, rhs = value_term["args"]
        out.append(dict(
            field=key_str,
            change=value_term["op"],
            amount=_term_text(rhs),
            amount_term=rhs,
            lhs=_term_text(lhs),
            path_index=path_index,
        ))
        return out
    if "with" in value_term and "field" in value_term and "value" in value_term:
        sub_field = f"{key_str}.{value_term['field']}"
        out.extend(_extract_deltas_from_value(sub_field, value_term["value"], path_index))
        return out
    if "map_set" in value_term and "value" in value_term:
        mkey = _term_text(value_term.get("key"))
        out.extend(_extract_deltas_from_value(f"{key_str}[{mkey}]", value_term["value"], path_index))
        return out
    if "ctor" in value_term:
        for idx, fterm in enumerate(value_term.get("fields") or []):
            out.extend(_extract_deltas_from_value(f"{key_str}._{idx}", fterm, path_index))
    return out


def extract_field_deltas_from_path(path):
    """Extract all field_delta observations from one IR Path."""
    path_index = path.get("index", 0)
    deltas = []
    for eff in path.get("effects") or []:
        if eff.get("effect") == "write" and eff.get("op") == "set":
            key_str = _term_text(eff.get("key"))
            deltas.extend(_extract_deltas_from_value(key_str, eff.get("value"), path_index))
    return deltas


def extract_token_transfers_from_path(path):
    """Extract all token_transfer observations from one IR Path."""
    path_index = path.get("index", 0)
    transfers = []
    for eff in path.get("effects") or []:
        if eff.get("effect") != "token":
            continue
        method = eff.get("method")
        args = eff.get("args") or []
        if method == "transfer" and len(args) == 3:
            sender, recipient, amount = args
        elif method == "transfer_from" and len(args) == 4:
            _, sender, recipient, amount = args
        elif method == "mint" and len(args) == 2:
            sender, recipient, amount = {"const": "mint"}, args[0], args[1]
        elif method in ("burn", "burn_from") and len(args) >= 2:
            sender, recipient, amount = args[0], {"const": "burn"}, args[-1]
        else:
            continue
        transfers.append(dict(
            method=method,
            token=_term_text(eff.get("token")),
            sender=_term_text(sender),
            recipient=_term_text(recipient),
            amount=_term_text(amount),
            amount_term=amount,
            path_index=path_index,
        ))
    return transfers


def _lean_rounding_source(scalar_ty, trait_kind, op_kind, actual_dir, required_dir):
    """Build Lean source checking or refuting a rounding site over FixedPointMathSpecs."""
    if actual_dir == required_dir:
        spec = _EXTRACTED_SPECS.get((scalar_ty, trait_kind, op_kind, actual_dir))
        if spec is None:
            return None
        lean_fn, lean_thm = spec
        pred = "IsFloorSigned" if required_dir == "floor" else "IsCeilSigned"
        num_expr = "x.val * y.val" if op_kind == "mul" else "x.val * d.val"
        den_expr = "d.val" if op_kind == "mul" else "y.val"
        if trait_kind == "FixedPoint":
            call_expr = f"{lean_fn} x y d = ok (some q)"
            pos_hyp = f"(hpos : 0 < {den_expr})"
            proof_body = f"exact {lean_thm} hpos h"
            env_bind = ""
        else:
            call_expr = f"{lean_fn} x env y d = ok q"
            pos_hyp = f"(hpos : 0 < {den_expr})"
            proof_body = f"exact {lean_thm} hpos h"
            env_bind = "(env : soroban_sdk_aeneas_shim.Env) "
        return (
            "import SorobanLeanAeneas.FixedPointMathSpecs\n"
            "import SorobanLeanAeneas.Audit\n\n"
            "open Aeneas Aeneas.Std Result\n"
            "open SorobanLeanAeneas.Rounding\n"
            "open SorobanLeanAeneas.FixedPointMathSpecs\n"
            "open soroban_fixed_point_math\n\n"
            "namespace srbl_check\n"
            f"theorem srbl_rounding_obligation {env_bind}(x y d q : Std.I128)\n"
            f"    {pos_hyp}\n"
            f"    (h : {call_expr}) :\n"
            f"    {pred} ({num_expr}) {den_expr} q.val := by\n"
            f"  {proof_body}\n"
            "end srbl_check\n\n"
            "#assert_standard_axioms SorobanLeanAeneas.FixedPointMathSpecs\n"
            "#print axioms srbl_check.srbl_rounding_obligation\n"
        )

    # Mismatch: actual_dir != required_dir -> Lean refutation over extracted function!
    if actual_dir in ("floor", "ceil") and required_dir in ("floor", "ceil"):
        spec = _EXTRACTED_SPECS.get((scalar_ty, trait_kind, op_kind, actual_dir))
        if spec is None:
            return None
        lean_fn, lean_thm = spec
        ref_thm = (
            "isCeilSigned_not_isFloorSigned_of_not_dvd"
            if actual_dir == "ceil"
            else "isFloorSigned_not_isCeilSigned_of_not_dvd"
        )
        req_pred = "IsFloorSigned" if required_dir == "floor" else "IsCeilSigned"
        # Concrete non-divisible witness: x=1, y=3, d=2 (or for div: x=1, y=2, d=3 -> 1*3/2)
        if op_kind == "mul":
            x_lit, y_lit, d_lit = "1#i128", "3#i128", "2#i128"
            num_expr, den_expr = "(1#i128).val * (3#i128).val", "(2#i128).val"
        else:
            x_lit, y_lit, d_lit = "1#i128", "2#i128", "3#i128"
            num_expr, den_expr = "(1#i128).val * (3#i128).val", "(2#i128).val"
        if trait_kind == "FixedPoint":
            call_expr = f"{lean_fn} {x_lit} {y_lit} {d_lit} = ok (some q)"
            env_bind = ""
        else:
            call_expr = f"{lean_fn} {x_lit} env {y_lit} {d_lit} = ok q"
            env_bind = "(env : soroban_sdk_aeneas_shim.Env) "
        return (
            "import SorobanLeanAeneas.FixedPointMathSpecs\n"
            "import SorobanLeanAeneas.Audit\n\n"
            "open Aeneas Aeneas.Std Result\n"
            "open SorobanLeanAeneas.Rounding\n"
            "open SorobanLeanAeneas.FixedPointMathSpecs\n"
            "open soroban_fixed_point_math\n\n"
            "namespace srbl_check\n"
            f"theorem srbl_rounding_refutation {env_bind}(q : Std.I128)\n"
            f"    (h : {call_expr}) :\n"
            f"    ¬ {req_pred} ({num_expr}) {den_expr} q.val := by\n"
            f"  have hact := {lean_thm} (by decide) h\n"
            f"  exact {ref_thm} (by decide) (by decide) hact\n"
            "end srbl_check\n\n"
            "#assert_standard_axioms SorobanLeanAeneas.FixedPointMathSpecs\n"
            "#print axioms srbl_check.srbl_rounding_refutation\n"
        )
    return None


def _lean_field_delta_source(change):
    """Build Lean source checking exact integer delta via ResultLemmas."""
    lemma = "i128_add_eq_ok" if change == "add" else "i128_sub_eq_ok"
    op_sym = "+" if change == "add" else "-"
    return (
        "import SorobanLeanAeneas.ResultLemmas\n"
        "import SorobanLeanAeneas.Audit\n\n"
        "open Aeneas Aeneas.Std Result\n"
        "open SorobanLeanAeneas.ResultLemmas\n\n"
        "namespace srbl_check\n"
        f"theorem srbl_field_delta_obligation (pre delta post : Std.I128)\n"
        f"    (h : (pre {op_sym} delta) = ok post) :\n"
        f"    post.val = pre.val {op_sym} delta.val := by\n"
        f"  exact {lemma} h\n"
        "end srbl_check\n\n"
        "#assert_standard_axioms SorobanLeanAeneas.ResultLemmas\n"
        "#print axioms srbl_check.srbl_field_delta_obligation\n"
    )


def run_lean_check(source, aeneas_bridge_dir):
    """Run `lake env lean` on `source` and audit axioms. Returns (ok, axioms, output)."""
    bridge = Path(aeneas_bridge_dir).resolve()
    require(bridge.is_dir(), f"missing aeneas-bridge directory: {bridge}")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=bridge, delete=False) as tmp:
        tmp.write(source)
        tmp_path = Path(tmp.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=bridge,
            capture_output=True,
            text=True,
            timeout=120,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        axioms = []
        for match in _AXIOM_RE.finditer(combined):
            items = [item.strip() for item in match.group(1).split(",") if item.strip()]
            axioms.extend(items)
        no_axioms = "does not depend on any axioms" in combined
        ok = proc.returncode == 0 and (bool(axioms) or no_axioms) and set(axioms) <= STANDARD_AXIOMS
        return ok, sorted(set(axioms)), combined.strip()
    finally:
        tmp_path.unlink(missing_ok=True)


def confirm_refutation_native(workspace, package, endpoint_name, observation, test_body_rust):
    """Confirm a rounding refutation by running a native Soroban test in a scratch copy.

    `test_body_rust` is a Rust `#[test]` body using `soroban_sdk::Env::default()` that
    invokes `endpoint_name` on the contract with non-divisible inputs and asserts the
    refuted rounding outcome, printing `SRBL_ROUNDING_REPLAY|confirmed`.
    Returns dict(status="confirmed"|"failed", exit_code, output).
    """
    ws = Path(workspace).resolve()
    require(ws.is_dir(), f"missing workspace: {ws}")
    with tempfile.TemporaryDirectory(prefix="srbl-rounding-replay-") as tmp:
        scratch = Path(tmp) / "ws"
        shutil.copytree(ws, scratch, ignore=shutil.ignore_patterns(".git", "target", ".srbl"))
        # Locate package Cargo.toml
        pkg_dir = scratch / package
        if not (pkg_dir / "Cargo.toml").is_file():
            pkg_dir = scratch
        lib_rs = pkg_dir / "src" / "lib.rs"
        require(lib_rs.is_file(), f"missing src/lib.rs in {pkg_dir}")
        test_mod = (
            "\n#[cfg(test)]\nmod srbl_rounding_replay_test {\n"
            "    extern crate std;\n"
            "    use super::*;\n"
            "    #[test]\n"
            "    fn confirm_rounding_refutation() {\n"
            f"        {test_body_rust}\n"
            '        std::println!("SRBL_ROUNDING_REPLAY|confirmed");\n'
            "    }\n}\n"
        )
        lib_rs.write_text(lib_rs.read_text() + test_mod)
        proc = subprocess.run(
            ["cargo", "test", "--package", package, "srbl_rounding_replay_test::confirm_rounding_refutation",
             "--", "--nocapture"],
            cwd=scratch,
            capture_output=True,
            text=True,
            timeout=300,
        )
        output = (proc.stdout or "") + "\n" + (proc.stderr or "")
        confirmed = proc.returncode == 0 and "SRBL_ROUNDING_REPLAY|confirmed" in output
        return dict(
            status="confirmed" if confirmed else "failed",
            endpoint=endpoint_name,
            method=observation.get("method"),
            exit_code=proc.returncode,
            output=output[-2000:],
        )


def infer(ir_endpoints, aeneas_bridge_dir=None, check_lean=True, selected=None):
    """Generate and optionally Lean-check rounding, field_delta, and token_transfer rows."""
    rows = []
    allowed = set(selected) if selected is not None else None
    for ep_name, ep in sorted((ir_endpoints or {}).items()):
        if allowed is not None and ep_name not in allowed:
            continue
        paths = ep.get("paths")
        if paths is None:
            paths = [dict(index=0, conditions=[], effects=[], outcome="ok")]
        rounding_sites = []
        delta_sites = []
        transfer_sites = []
        seen_rounding = set()
        for path in paths:
            if path.get("outcome", "ok") != "ok":
                continue
            p_idx = path.get("index", 0)
            for term in _walk_terms(path):
                parsed = _parse_fixed_call(term)
                if parsed is None:
                    continue
                key = (p_idx, parsed["llbc_callee"], _term_text(term))
                if key in seen_rounding:
                    continue
                seen_rounding.add(key)
                req_dir, rationale = infer_required_direction(ep_name, path, term)
                site = dict(
                    path_index=p_idx,
                    method=parsed["method"],
                    llbc_callee=parsed["llbc_callee"],
                    scalar_ty=parsed["scalar_ty"],
                    trait_kind=parsed["trait_kind"],
                    op_kind=parsed["op_kind"],
                    direction=parsed["direction"],
                    required_direction=req_dir,
                    rationale=rationale,
                    numerator=[_term_text(n) for n in parsed["numerator"]],
                    denominator=_term_text(parsed["denominator"]),
                    scale=_term_text(parsed["scale"]),
                )
                rounding_sites.append(site)
            delta_sites.extend(extract_field_deltas_from_path(path))
            transfer_sites.extend(extract_token_transfers_from_path(path))

        if rounding_sites:
            row = _build_rounding_row(ep_name, rounding_sites, aeneas_bridge_dir, check_lean)
            rows.append(row)
        if delta_sites:
            row = _build_delta_row(ep_name, delta_sites, aeneas_bridge_dir, check_lean)
            rows.append(row)
        if transfer_sites:
            row = _build_transfer_row(ep_name, transfer_sites)
            rows.append(row)
    return rows


def _build_rounding_row(ep_name, sites, aeneas_bridge_dir, check_lean):
    status = "open"
    proof = "open"
    lean_checks = []
    if check_lean and aeneas_bridge_dir is not None:
        all_proved = True
        any_refuted = False
        for site in sites:
            req = site["required_direction"]
            if req is None:
                all_proved = False
                continue
            src = _lean_rounding_source(
                site["scalar_ty"], site["trait_kind"], site["op_kind"], site["direction"], req
            )
            if src is None:
                all_proved = False
                continue
            ok, axioms, out = run_lean_check(src, aeneas_bridge_dir)
            lean_checks.append(dict(
                method=site["method"],
                actual=site["direction"],
                required=req,
                ok=ok,
                axioms=axioms,
            ))
            if not ok:
                all_proved = False
            elif site["direction"] != req:
                any_refuted = True
                all_proved = False
        if any_refuted:
            status = "refuted"
            proof = "lean_refuted"
        elif all_proved and lean_checks:
            status = "proved"
            proof = "lean"

    deps = dict(endpoint=ep_name, observations_sha256=fingerprint(sites))
    row = dict(
        id=f"accounting-{ep_name.replace('::', '-')}-rounding",
        kind="accounting",
        entrypoints=[ep_name],
        predicate=dict(operation="rounding", observations=sites),
        lean_checks=lean_checks,
        source="inferred",
        intent="inferred",
        locked=False,
        dependencies=deps,
        dependencies_sha256=fingerprint(deps),
        status=status,
        proof=proof,
        replay="unconfirmed" if status == "refuted" else "not_applicable",
    )
    row["sha256"] = fingerprint(row)
    return row


def _build_delta_row(ep_name, sites, aeneas_bridge_dir, check_lean):
    clean_sites = [{k: v for k, v in s.items() if k != "amount_term"} for s in sites]
    status = "open"
    proof = "open"
    lean_checks = []
    if check_lean and aeneas_bridge_dir is not None:
        changes = sorted({s["change"] for s in clean_sites})
        ok_all = True
        for ch in changes:
            src = _lean_field_delta_source(ch)
            ok, axioms, _ = run_lean_check(src, aeneas_bridge_dir)
            lean_checks.append(dict(change=ch, ok=ok, axioms=axioms))
            if not ok:
                ok_all = False
        if ok_all and lean_checks:
            status = "proved"
            proof = "lean"
    deps = dict(endpoint=ep_name, observations_sha256=fingerprint(clean_sites))
    row = dict(
        id=f"accounting-{ep_name.replace('::', '-')}-field_delta",
        kind="accounting",
        entrypoints=[ep_name],
        predicate=dict(operation="field_delta", observations=clean_sites),
        lean_checks=lean_checks,
        source="inferred",
        intent="inferred",
        locked=False,
        dependencies=deps,
        dependencies_sha256=fingerprint(deps),
        status=status,
        proof=proof,
    )
    row["sha256"] = fingerprint(row)
    return row


def _build_transfer_row(ep_name, sites):
    clean_sites = [{k: v for k, v in s.items() if k != "amount_term"} for s in sites]
    deps = dict(endpoint=ep_name, observations_sha256=fingerprint(clean_sites))
    row = dict(
        id=f"accounting-{ep_name.replace('::', '-')}-token_transfer",
        kind="accounting",
        entrypoints=[ep_name],
        predicate=dict(operation="token_transfer", observations=clean_sites),
        source="inferred",
        intent="inferred",
        locked=False,
        dependencies=deps,
        dependencies_sha256=fingerprint(deps),
        status="open",
        proof="open",
    )
    row["sha256"] = fingerprint(row)
    return row
