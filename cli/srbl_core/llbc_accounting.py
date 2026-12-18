"""Accounting math (rounding, field_delta, token_transfer) over LLBC IR & extracted Lean.

Consumes `srbl-llbc-effects-v1` Endpoint/Path/Effect/Term IR (or Charon LLBC
directly), infers required rounding direction from beneficiary/flow analysis,
generates Lean obligations and refutations directly over
`SorobanLeanAeneas.FixedPointMathSpecs`, checks them with `lake env lean` plus
`#assert_standard_axioms`, and confirms refutations by native Soroban replay.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from . import aeneas_module, funs_claims, lean_env, witness_replay
from .evidence import fingerprint
from .execution import CheckError, require
from .llbc_paths import _walk

STANDARD_AXIOMS = frozenset({"propext", "Quot.sound", "Classical.choice"})

_FIXED_METHOD_RE = re.compile(
    r"soroban_fixed_point_math::([iu](?:64|128|256))::"
    r"(?:.*?(FixedPoint|SorobanFixedPoint)(?:<[^>]*>)?\}?|\{impl\})::fixed_(mul|div)_(floor|ceil)$"
)
_I256_FIXED_RE = re.compile(
    r"soroban_fixed_point_math::([iu](?:64|128|256))::(mul_div|scaled_mul_div|div)_(floor|ceil)$"
)
_STORAGE_SET_RE = re.compile(
    r"(?:::storage::set_|soroban_sdk::storage::(?:persistent::Persistent|instance::Instance|temporary::Temporary|\w+)::set$)"
)

# Maps (scalar_ty, trait_kind, op_kind, direction) -> (lean_fn, lean_thm)
_EXTRACTED_SPECS = {
    # i128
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
    ("i128", "MulDiv", "mul", "floor"): ("i128.mul_div_floor", "i128_mul_div_floor_isFloorSigned"),
    ("i128", "MulDiv", "mul", "ceil"): ("i128.mul_div_ceil", "i128_mul_div_ceil_isCeilSigned"),
    ("i128", "Div", "div", "floor"): ("i128.div_floor", "i128_div_floor_isFloorSigned"),
    ("i128", "Div", "div", "ceil"): ("i128.div_ceil", "i128_div_ceil_isCeilSigned"),
    ("i128", "ScaledMulDiv", "mul", "floor"): ("i128.scaled_mul_div_floor", "i128_scaled_mul_div_floor_isFloorSigned"),
    ("i128", "ScaledMulDiv", "mul", "ceil"): ("i128.scaled_mul_div_ceil", "i128_scaled_mul_div_ceil_isCeilSigned"),
    # u128
    ("u128", "FixedPoint", "mul", "floor"): (
        "U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor",
        "u128_fixed_mul_floor_isFloorSigned",
    ),
    ("u128", "FixedPoint", "mul", "ceil"): (
        "U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil",
        "u128_fixed_mul_ceil_isCeilSigned",
    ),
    ("u128", "FixedPoint", "div", "floor"): (
        "U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor",
        "u128_fixed_div_floor_isFloorSigned",
    ),
    ("u128", "FixedPoint", "div", "ceil"): (
        "U128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil",
        "u128_fixed_div_ceil_isCeilSigned",
    ),
    ("u128", "SorobanFixedPoint", "mul", "floor"): (
        "U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor",
        "u128_soroban_fixed_mul_floor_isFloorSigned",
    ),
    ("u128", "SorobanFixedPoint", "mul", "ceil"): (
        "U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil",
        "u128_soroban_fixed_mul_ceil_isCeilSigned",
    ),
    ("u128", "SorobanFixedPoint", "div", "floor"): (
        "U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor",
        "u128_soroban_fixed_div_floor_isFloorSigned",
    ),
    ("u128", "SorobanFixedPoint", "div", "ceil"): (
        "U128.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil",
        "u128_soroban_fixed_div_ceil_isCeilSigned",
    ),
    ("u128", "MulDiv", "mul", "floor"): ("u128.mul_div_floor", "u128_mul_div_floor_isFloorSigned"),
    ("u128", "MulDiv", "mul", "ceil"): ("u128.mul_div_ceil", "u128_mul_div_ceil_isCeilSigned"),
    ("u128", "Div", "div", "ceil"): ("u128.div_ceil", "u128_div_ceil_isCeilSigned"),
    ("u128", "ScaledMulDiv", "mul", "floor"): ("u128.scaled_mul_div_floor", "u128_scaled_mul_div_floor_isFloorSigned"),
    ("u128", "ScaledMulDiv", "mul", "ceil"): ("u128.scaled_mul_div_ceil", "u128_scaled_mul_div_ceil_isCeilSigned"),
    # i64
    ("i64", "FixedPoint", "mul", "floor"): (
        "I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor",
        "i64_fixed_mul_floor_isFloorSigned_of_nonneg",
    ),
    ("i64", "FixedPoint", "mul", "ceil"): (
        "I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil",
        "i64_fixed_mul_ceil_isCeilSigned_of_nonneg",
    ),
    ("i64", "FixedPoint", "div", "floor"): (
        "I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor",
        "i64_fixed_div_floor_isFloorSigned_of_nonneg",
    ),
    ("i64", "FixedPoint", "div", "ceil"): (
        "I64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil",
        "i64_fixed_div_ceil_isCeilSigned_of_nonneg",
    ),
    ("i64", "MulDiv", "mul", "floor"): ("i64.mul_div_floor", "i64_mul_div_floor_isFloorSigned_of_nonneg"),
    ("i64", "MulDiv", "mul", "ceil"): ("i64.mul_div_ceil", "i64_mul_div_ceil_isCeilSigned_of_nonneg"),
    # u64
    ("u64", "FixedPoint", "mul", "floor"): (
        "U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_floor",
        "u64_fixed_mul_floor_isFloorSigned",
    ),
    ("u64", "FixedPoint", "mul", "ceil"): (
        "U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_mul_ceil",
        "u64_fixed_mul_ceil_isCeilSigned",
    ),
    ("u64", "FixedPoint", "div", "floor"): (
        "U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor",
        "u64_fixed_div_floor_isFloorSigned",
    ),
    ("u64", "FixedPoint", "div", "ceil"): (
        "U64.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_ceil",
        "u64_fixed_div_ceil_isCeilSigned",
    ),
    ("u64", "MulDiv", "mul", "floor"): ("u64.mul_div_floor", "u64_mul_div_floor_isFloorSigned"),
    ("u64", "MulDiv", "mul", "ceil"): ("u64.mul_div_ceil", "u64_mul_div_ceil_isCeilSigned"),
    # i256
    ("i256", "SorobanFixedPoint", "mul", "floor"): (
        "soroban_sdk_aeneas_shim.I256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor",
        "i256_soroban_fixed_mul_floor_isFloorSigned",
    ),
    ("i256", "SorobanFixedPoint", "mul", "ceil"): (
        "soroban_sdk_aeneas_shim.I256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil",
        "i256_soroban_fixed_mul_ceil_isCeilSigned",
    ),
    ("i256", "SorobanFixedPoint", "div", "floor"): (
        "soroban_sdk_aeneas_shim.I256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor",
        "i256_soroban_fixed_div_floor_isFloorSigned",
    ),
    ("i256", "SorobanFixedPoint", "div", "ceil"): (
        "soroban_sdk_aeneas_shim.I256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil",
        "i256_soroban_fixed_div_ceil_isCeilSigned",
    ),
    ("i256", "I256Math", "mul", "floor"): ("i256.mul_div_floor", "i256_mul_div_floor_isFloorSigned"),
    ("i256", "I256Math", "mul", "ceil"): ("i256.mul_div_ceil", "i256_mul_div_ceil_isCeilSigned"),
    # u256
    ("u256", "SorobanFixedPoint", "mul", "floor"): (
        "soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_floor",
        "u256_soroban_fixed_mul_floor_isFloorSigned",
    ),
    ("u256", "SorobanFixedPoint", "mul", "ceil"): (
        "soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_mul_ceil",
        "u256_soroban_fixed_mul_ceil_isCeilSigned",
    ),
    ("u256", "SorobanFixedPoint", "div", "floor"): (
        "soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_floor",
        "u256_soroban_fixed_div_floor_isFloorSigned",
    ),
    ("u256", "SorobanFixedPoint", "div", "ceil"): (
        "soroban_sdk_aeneas_shim.U256.Insts.Soroban_fixed_point_mathSoroban_fixed_pointSorobanFixedPoint.fixed_div_ceil",
        "u256_soroban_fixed_div_ceil_isCeilSigned",
    ),
    ("u256", "I256Math", "mul", "floor"): ("u256.mul_div_floor", "u256_mul_div_floor_isFloorSigned"),
    ("u256", "I256Math", "mul", "ceil"): ("u256.mul_div_ceil", "u256_mul_div_ceil_isCeilSigned"),
}

_CREDIT_FIELDS = frozenset({
    "balance", "balances", "shares", "collateral", "supply", "claimable", "stake", "credit", "amount",
})
_DEBT_FIELDS = frozenset({
    "debt", "liabilities", "borrow", "loan", "fees", "fee",
})
_CONTRACT_PAYOUT_ENDPOINTS = ("redeem", "withdraw", "claim", "liquidate", "seize", "repay")
_CALLER_OWE_ENDPOINTS = ("mint", "borrow", "fee", "accrue", "interest")
_DEPOSIT_ENDPOINTS = ("deposit", "supply")

_TOKEN_METHOD_RE = re.compile(
    r"(?:sep_41_token|soroban_sdk::token)::.*?(?:TokenClient|Client)\}?::"
    r"(transfer|transfer_from|mint|burn|burn_from)$"
)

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
    if "ite" in term:
        return f"(if {_term_text(term['ite'])} then {_term_text(term.get('then'))} else {_term_text(term.get('else'))})"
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


_INT_LIT_RE = re.compile(
    r"^\s*([+-]?\d+)(?:_[iu](?:8|16|32|64|128|size)|[iu](?:8|16|32|64|128|size))?\s*$"
)


def _const_val(term):
    """Extract an integer literal value from an LLBC constant/cast term, or None."""
    if not isinstance(term, dict):
        return None
    if term.get("op") == "cast" and len(term.get("args") or []) == 1:
        return _const_val(term["args"][0])
    if "const" not in term:
        return None
    val = term["const"]
    if isinstance(val, int) and not isinstance(val, bool):
        return val
    if isinstance(val, str):
        m = _INT_LIT_RE.match(val)
        if m:
            return int(m.group(1))
    return None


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
            if len(args) == 4 and trait_kind in (None, "SorobanFixedPoint"):
                trait_kind = "SorobanFixedPoint"
                x, y, denom = args[0], args[2], args[3]
            elif len(args) == 3 and trait_kind in (None, "FixedPoint"):
                trait_kind = "FixedPoint"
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
        if m2 and len(args) in (2, 3, 4):
            scalar_ty, fn_kind, direction = m2.group(1), m2.group(2), m2.group(3)
            if fn_kind == "div" and len(args) == 2:
                return dict(
                    scalar_ty=scalar_ty,
                    trait_kind="Div",
                    op_kind="div",
                    direction=direction,
                    method=f"div_{direction}",
                    llbc_callee=path,
                    numerator=[args[0]],
                    denominator=args[1],
                    scale=args[1],
                    term=term,
                )
            if len(args) in (3, 4):
                x, y, denom = args[-3], args[-2], args[-1]
                trait_kind = (
                    "I256Math" if scalar_ty in ("i256", "u256")
                    else ("ScaledMulDiv" if fn_kind == "scaled_mul_div" else "MulDiv")
                )
                return dict(
                    scalar_ty=scalar_ty,
                    trait_kind=trait_kind,
                    op_kind="mul",
                    direction=direction,
                    method=f"{fn_kind}_{direction}",
                    llbc_callee=path,
                    numerator=[x, y],
                    denominator=denom,
                    scale=denom,
                    term=term,
                )
    if term.get("op") == "div" and len(term.get("args") or []) == 2:
        num, denom = term["args"]
        sty = term.get("scalar_ty") or term.get("ty")
        if not isinstance(sty, str) or sty.lower() not in ("i32", "u32", "i64", "u64", "i128", "u128"):
            sty = "i128"
        else:
            sty = sty.lower()
        den_txt = _term_text(denom)
        # Detect inline ceiling division `(x + d - 1) / d` or `(x + (d - 1)) / d`
        inline_x = None
        if isinstance(num, dict) and len(num.get("args") or []) == 2:
            if (
                num.get("op") == "sub"
                and _const_val(num["args"][1]) == 1
                and isinstance(num["args"][0], dict)
                and num["args"][0].get("op") == "add"
                and len(num["args"][0].get("args") or []) == 2
            ):
                a0, a1 = num["args"][0]["args"]
                if _term_text(a1) == den_txt:
                    inline_x = a0
                elif _term_text(a0) == den_txt:
                    inline_x = a1
            elif num.get("op") == "add":
                a0, a1 = num["args"]
                for cand_sub, cand_x in ((a1, a0), (a0, a1)):
                    if (
                        isinstance(cand_sub, dict)
                        and cand_sub.get("op") == "sub"
                        and len(cand_sub.get("args") or []) == 2
                        and _const_val(cand_sub["args"][1]) == 1
                        and _term_text(cand_sub["args"][0]) == den_txt
                    ):
                        inline_x = cand_x
                        break
        if inline_x is not None:
            return dict(
                scalar_ty=sty,
                trait_kind="InlineCeil",
                op_kind="div",
                direction="ceil",
                method="inline_div_ceil",
                llbc_callee="core::ops::arith::Div::div",
                numerator=[inline_x],
                denominator=denom,
                scale=denom,
                term=term,
            )
        return dict(
            scalar_ty=sty,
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
    if "call" in term and isinstance(term["call"], str) and len(term.get("args") or []) == 2:
        cpath = term["call"]
        if (
            cpath.endswith(("::checked_div", "::wrapping_div"))
            or cpath == "core::ops::arith::Div::div"
        ) and "soroban_fixed_point_math::" not in cpath:
            sty = "i128"
            for cand_ty in ("i32", "u32", "i64", "u64", "i128", "u128"):
                if cand_ty in cpath.lower():
                    sty = cand_ty
                    break
            return dict(
                scalar_ty=sty,
                trait_kind="RawDiv",
                op_kind="div",
                direction="truncate",
                method="checked_div" if "checked_div" in cpath else "div",
                llbc_callee=cpath,
                numerator=[term["args"][0]],
                denominator=term["args"][1],
                scale=term["args"][1],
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


def _infer_direction_with_confidence(endpoint_name, path, call_term):
    """Infer (direction, rationale, sink_proven) from token/storage sinks or endpoint heuristic."""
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
                return "floor", "token.transfer pays caller from contract (caller receives)", True
            if _is_contract_address(recipient) and not _is_contract_address(sender):
                return "ceil", "token.transfer charges caller into contract (caller owes)", True
        elif method == "transfer_from" and len(args) == 4:
            _, sender, recipient, _ = args
            if _is_contract_address(recipient) and not _is_contract_address(sender):
                return "ceil", "token.transfer_from pulls from caller into contract (caller owes)", True
            if _is_contract_address(sender) and not _is_contract_address(recipient):
                return "floor", "token.transfer_from pays caller from contract (caller receives)", True
        elif method == "mint":
            return "floor", "token.mint credits caller (caller receives)", True
        elif method in ("burn", "burn_from"):
            return "ceil", f"token.{method} burns caller balance (caller owes)", True

    # 2. Storage delta direction on the same path
    for delta in extract_field_deltas_from_path(path):
        if _contains_term(delta["amount_term"], call_term):
            role = _field_role(delta["field"])
            change = delta["change"]
            if role == "credit":
                if change == "add":
                    return "floor", f"{delta['field']} += rounded (caller credit increases)", True
                return "ceil", f"{delta['field']} -= rounded (caller credit decreases)", True
            if role == "debt":
                if change == "add":
                    return "ceil", f"{delta['field']} += rounded (caller debt/fee increases)", True
                return "floor", f"{delta['field']} -= rounded (caller debt decreases)", True

    # 3. Endpoint name fallback (heuristic only — never suffices alone for refutation)
    ep_short = endpoint_name.split("::")[-1].lower()
    if ep_short.startswith("get_") or ep_short in ("user_balance", "health_factor"):
        return None, "read-only/view endpoint", False
    if any(tok in ep_short for tok in _DEPOSIT_ENDPOINTS):
        return "floor", f"endpoint {ep_short} credits shares/deposit (caller receives)", False
    if any(tok in ep_short for tok in _CONTRACT_PAYOUT_ENDPOINTS):
        if ep_short == "repay":
            return "floor", "endpoint repay credits debt (caller debt decreases)", False
        return "floor", f"endpoint {ep_short} pays out assets (caller receives)", False
    if any(tok in ep_short for tok in _CALLER_OWE_ENDPOINTS):
        return "ceil", f"endpoint {ep_short} charges/records obligation (caller owes)", False
    return None, "ambiguous", False


def infer_required_direction(endpoint_name, path, call_term):
    """Infer required rounding direction ('floor', 'ceil', or None) from who benefits.

    Rounding must favour the contract, never the caller:
    - Caller receives (payout / minted shares / debt credited) -> 'floor'
    - Caller owes/burns (assets charged / shares burned / debt recorded / fees) -> 'ceil'
    Returns (direction, rationale) or (None, 'ambiguous').
    """
    direction, rationale, _ = _infer_direction_with_confidence(endpoint_name, path, call_term)
    return direction, rationale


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


_DECL_AXIOM_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
_DECL_NO_AXIOM_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")


_SCALAR_LEAN_TYPES = {
    "i32": "Std.I32",
    "u32": "Std.U32",
    "i64": "Std.I64",
    "u64": "Std.U64",
    "i128": "Std.I128",
    "u128": "Std.U128",
    "i256": "soroban_sdk_aeneas_shim.I256",
    "u256": "soroban_sdk_aeneas_shim.U256",
}

_RAW_DIV_TYPES = {
    "i32": ("Std.I32", ".I32", True),
    "i64": ("Std.I64", ".I64", True),
    "i128": ("Std.I128", ".I128", True),
    "u32": ("Std.U32", ".U32", False),
    "u64": ("Std.U64", ".U64", False),
    "u128": ("Std.U128", ".U128", False),
}


def _lit_for(n, scalar_ty):
    if scalar_ty in ("i256", "u256"):
        return f"({n} : {_SCALAR_LEAN_TYPES[scalar_ty]})"
    return f"{n}#{scalar_ty}"


def _val_expr(var, scalar_ty):
    if scalar_ty in ("i256", "u256"):
        return f"({var} : Int)"
    if scalar_ty in ("u32", "u64", "u128"):
        return f"({var}.val : Int)"
    return f"{var}.val"


def _rounding_spec(scalar_ty, trait_kind, op_kind, actual_dir, required_dir):
    """Return structured (imports, audit_mods, opens, thm_name, body) or None."""
    if trait_kind == "InlineCeil":
        raw_info = _RAW_DIV_TYPES.get(scalar_ty or "i128", _RAW_DIV_TYPES["i128"])
        r_ty, r_enum, is_signed = raw_info
        if required_dir in (None, "ceil"):
            thm = "srbl_inline_ceil_spec"
            body = (
                f"theorem {thm} (n d z : Int) (hn : 0 ≤ n) (hd : 0 < d)\n"
                f"    (hz : z = (n + (d - 1)) / d) :\n"
                f"    SorobanLeanAeneas.Rounding.IsCeilSigned n d z := by\n"
                f"  subst hz\n"
                f"  rw [SorobanLeanAeneas.Rounding.isCeilSigned_iff_isCeil hd]\n"
                f"  have hle : ((n + (d - 1)) / d) * d ≤ n + (d - 1) :=\n"
                f"    Int.ediv_mul_le (n + (d - 1)) (Int.ne_of_gt hd)\n"
                f"  have hlt : n + (d - 1) < ((n + (d - 1)) / d) * d + d := by\n"
                f"    have h0 := Int.lt_ediv_add_one_mul_self (n + (d - 1)) hd\n"
                f"    rw [Int.add_mul, Int.one_mul] at h0\n"
                f"    exact h0\n"
                f"  have hsub : ((n + (d - 1)) / d - 1) * d = ((n + (d - 1)) / d) * d - d := by\n"
                f"    rw [Int.sub_mul, Int.one_mul]\n"
                f"  unfold SorobanLeanAeneas.Rounding.IsCeil\n"
                f"  exact ⟨by omega, by omega⟩"
            )
            return (
                ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs", "SorobanLeanAeneas.Audit"),
                ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs"),
                ("Aeneas Aeneas.Std Result",),
                thm,
                body,
            )
        if required_dir == "floor":
            thm = "srbl_inline_ceil_floor_refutation"
            if is_signed:
                body = (
                    f"theorem {thm} (z : {r_ty})\n"
                    f"    (h : IScalar.div (2#{scalar_ty}) (2#{scalar_ty}) = ok z) :\n"
                    f"    ¬ SorobanLeanAeneas.Rounding.IsFloorSigned 1 2 z.val := by\n"
                    f"  have hb : (2#{scalar_ty}).val ≠ 0 := by decide\n"
                    f"  have hnov : ¬ ((2#{scalar_ty}).val = IScalar.min {r_enum} ∧ (2#{scalar_ty}).val = -1) :=\n"
                    f"    fun ⟨_, h2⟩ => by revert h2; decide\n"
                    f"  have hval := SorobanLeanAeneas.DraftBridge.iscalar_div_eq_ok hb hnov h\n"
                    f"  have hz1 : z.val = 1 := by rw [hval]; decide\n"
                    f"  intro hf; unfold SorobanLeanAeneas.Rounding.IsFloorSigned at hf\n"
                    f"  simp [hz1] at hf"
                )
            else:
                body = (
                    f"theorem {thm} (z : {r_ty})\n"
                    f"    (h : UScalar.div (2#{scalar_ty}) (2#{scalar_ty}) = ok z) :\n"
                    f"    ¬ SorobanLeanAeneas.Rounding.IsFloorSigned 1 2 (z.val : Int) := by\n"
                    f"  have hval := SorobanLeanAeneas.DraftBridge.uscalar_div_eq_ok (by decide) h\n"
                    f"  have hz1 : z.val = 1 := by rw [hval]; decide\n"
                    f"  intro hf; unfold SorobanLeanAeneas.Rounding.IsFloorSigned at hf\n"
                    f"  simp [hz1] at hf"
                )
            return (
                ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs", "SorobanLeanAeneas.Audit"),
                ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs"),
                ("Aeneas Aeneas.Std Result",),
                thm,
                body,
            )
        return None

    if trait_kind == "RawDiv":
        raw_info = _RAW_DIV_TYPES.get(scalar_ty or "i128", _RAW_DIV_TYPES["i128"])
        r_ty, r_enum, is_signed = raw_info
        if required_dir in (None, "truncate") or (not is_signed and required_dir == "floor"):
            thm = "srbl_raw_div_spec"
            if is_signed:
                body = (
                    f"theorem {thm} (a b z : {r_ty})\n"
                    f"    (hb : b.val ≠ 0) (hnov : ¬ (a.val = IScalar.min {r_enum} ∧ b.val = -1))\n"
                    f"    (h : IScalar.div a b = ok z) :\n"
                    f"    z.val = Int.tdiv a.val b.val :=\n"
                    f"  SorobanLeanAeneas.DraftBridge.iscalar_div_eq_ok hb hnov h"
                )
                return (
                    ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.Audit"),
                    ("SorobanLeanAeneas.DraftBridge",),
                    ("Aeneas Aeneas.Std Result",),
                    thm,
                    body,
                )
            if required_dir == "floor":
                body = (
                    f"theorem {thm} (a b z : {r_ty})\n"
                    f"    (hb : 0 < (b.val : Int))\n"
                    f"    (h : UScalar.div a b = ok z) :\n"
                    f"    SorobanLeanAeneas.Rounding.IsFloorSigned (a.val : Int) (b.val : Int) (z.val : Int) := by\n"
                    f"  have hdiv := SorobanLeanAeneas.DraftBridge.uscalar_div_eq_ok (by omega) h\n"
                    f"  rw [SorobanLeanAeneas.Rounding.isFloorSigned_iff_isFloor hb]\n"
                    f"  have hz : (z.val : Int) = (a.val : Int) / (b.val : Int) := by exact_mod_cast hdiv\n"
                    f"  rw [hz]\n"
                    f"  exact SorobanLeanAeneas.Rounding.ediv_isFloor _ hb"
                )
                return (
                    ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs", "SorobanLeanAeneas.Audit"),
                    ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs"),
                    ("Aeneas Aeneas.Std Result",),
                    thm,
                    body,
                )
            body = (
                f"theorem {thm} (a b z : {r_ty})\n"
                f"    (hb : b.val ≠ 0)\n"
                f"    (h : UScalar.div a b = ok z) :\n"
                f"    z.val = a.val / b.val :=\n"
                f"  SorobanLeanAeneas.DraftBridge.uscalar_div_eq_ok hb h"
            )
            return (
                ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.Audit"),
                ("SorobanLeanAeneas.DraftBridge",),
                ("Aeneas Aeneas.Std Result",),
                thm,
                body,
            )
        if required_dir == "floor" and is_signed:
            thm = "srbl_raw_div_floor_refutation"
            body = (
                f"theorem {thm} (a z : {r_ty}) (ha : a.val = -1)\n"
                f"    (h : IScalar.div a (2#{scalar_ty}) = ok z) :\n"
                f"    ¬ SorobanLeanAeneas.Rounding.IsFloorSigned a.val 2 z.val := by\n"
                f"  have hb : (2#{scalar_ty}).val ≠ 0 := by decide\n"
                f"  have hnov : ¬ (a.val = IScalar.min {r_enum} ∧ (2#{scalar_ty}).val = -1) :=\n"
                f"    fun ⟨_, h2⟩ => by revert h2; decide\n"
                f"  have hval := SorobanLeanAeneas.DraftBridge.iscalar_div_eq_ok hb hnov h\n"
                f"  rw [ha] at hval\n"
                f"  have hz0 : z.val = 0 := by rw [hval]; decide\n"
                f"  intro hf; unfold SorobanLeanAeneas.Rounding.IsFloorSigned at hf\n"
                f"  rw [ha, hz0] at hf; simp at hf"
            )
            return (
                ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs", "SorobanLeanAeneas.Audit"),
                ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs"),
                ("Aeneas Aeneas.Std Result",),
                thm,
                body,
            )
        if required_dir == "ceil":
            thm = "srbl_raw_div_ceil_refutation"
            if is_signed:
                body = (
                    f"theorem {thm} (z : {r_ty})\n"
                    f"    (h : IScalar.div (1#{scalar_ty}) (2#{scalar_ty}) = ok z) :\n"
                    f"    ¬ SorobanLeanAeneas.Rounding.IsCeilSigned 1 2 z.val := by\n"
                    f"  have hb : (2#{scalar_ty}).val ≠ 0 := by decide\n"
                    f"  have hnov : ¬ ((1#{scalar_ty}).val = IScalar.min {r_enum} ∧ (2#{scalar_ty}).val = -1) :=\n"
                    f"    fun ⟨_, h2⟩ => by revert h2; decide\n"
                    f"  have hval := SorobanLeanAeneas.DraftBridge.iscalar_div_eq_ok hb hnov h\n"
                    f"  have hz0 : z.val = 0 := by rw [hval]; decide\n"
                    f"  intro hc; unfold SorobanLeanAeneas.Rounding.IsCeilSigned at hc\n"
                    f"  simp [hz0] at hc"
                )
            else:
                body = (
                    f"theorem {thm} (z : {r_ty})\n"
                    f"    (h : UScalar.div (1#{scalar_ty}) (2#{scalar_ty}) = ok z) :\n"
                    f"    ¬ SorobanLeanAeneas.Rounding.IsCeilSigned 1 2 (z.val : Int) := by\n"
                    f"  have hval := SorobanLeanAeneas.DraftBridge.uscalar_div_eq_ok (by decide) h\n"
                    f"  have hz0 : z.val = 0 := by rw [hval]; decide\n"
                    f"  intro hc; unfold SorobanLeanAeneas.Rounding.IsCeilSigned at hc\n"
                    f"  simp [hz0] at hc"
                )
            return (
                ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs", "SorobanLeanAeneas.Audit"),
                ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs"),
                ("Aeneas Aeneas.Std Result",),
                thm,
                body,
            )
        return None
    lean_ty = _SCALAR_LEAN_TYPES.get(scalar_ty)
    if lean_ty is None:
        return None
    spec = _EXTRACTED_SPECS.get((scalar_ty, trait_kind, op_kind, actual_dir))
    if spec is None:
        return None
    lean_fn, lean_thm = spec
    uses_env = (
        trait_kind in ("SorobanFixedPoint", "ScaledMulDiv")
        or (trait_kind == "I256Math" and not (scalar_ty == "u256" and actual_dir == "floor"))
    )
    returns_some = (trait_kind in ("FixedPoint", "MulDiv", "Div") and scalar_ty not in ("i256", "u256"))
    opens = ("Aeneas Aeneas.Std Result", "SorobanLeanAeneas.Rounding",
             "SorobanLeanAeneas.FixedPointMathSpecs", "soroban_fixed_point_math")
    if scalar_ty in ("i256", "u256"):
        opens = opens + ("soroban_sdk_aeneas_shim",)

    if actual_dir == required_dir:
        pred = "IsFloorSigned" if required_dir == "floor" else "IsCeilSigned"
        if trait_kind == "Div":
            binders = "(env : soroban_sdk_aeneas_shim.Env) (r z q : " + lean_ty + ")" if uses_env else f"(r z q : {lean_ty})"
            call_expr = f"{lean_fn} r z = ok (some q)"
            num_expr, den_expr = _val_expr("r", scalar_ty), _val_expr("z", scalar_ty)
            hpos_hyp = f"(hnn : ¬ ({num_expr} < 0 ∧ {den_expr} < 0))" if scalar_ty == "i128" else ""
            proof_step = f"exact ({lean_thm} hnn h).2" if scalar_ty == "i128" else f"exact ({lean_thm} h).2"
        else:
            env_bind = "(env : soroban_sdk_aeneas_shim.Env) " if uses_env else ""
            binders = f"{env_bind}(x y d q : {lean_ty})"
            ret_pat = "ok (some q)" if returns_some else "ok q"
            if trait_kind == "SorobanFixedPoint" or trait_kind == "ScaledMulDiv":
                call_expr = f"{lean_fn} x env y d = {ret_pat}"
            elif trait_kind == "I256Math" and uses_env:
                call_expr = f"{lean_fn} env x y d = {ret_pat}"
            else:
                call_expr = f"{lean_fn} x y d = {ret_pat}"
            xv, yv, dv = _val_expr("x", scalar_ty), _val_expr("y", scalar_ty), _val_expr("d", scalar_ty)
            num_expr = f"{xv} * {yv}" if op_kind == "mul" else f"{xv} * {dv}"
            den_expr = dv if op_kind == "mul" else yv
            if scalar_ty in ("u64", "u128", "u256"):
                hpos_hyp = f"(hpos : 0 < {den_expr})"
                proof_step = f"exact ({lean_thm} h).2"
            elif scalar_ty == "i64":
                hpos_hyp = f"(hnn : 0 ≤ {num_expr})\n    (hpos : 0 < {den_expr})"
                proof_step = f"exact {lean_thm} hnn hpos h"
            elif trait_kind == "MulDiv":
                hpos_hyp = f"(hnn : ¬ ({num_expr} < 0 ∧ {den_expr} < 0))"
                proof_step = f"exact ({lean_thm} hnn h).2"
            else:
                hpos_hyp = f"(hpos : 0 < {den_expr})"
                proof_step = f"exact {lean_thm} hpos h"
        thm = "srbl_rounding_obligation"
        hyp_line = f"    {hpos_hyp}\n" if hpos_hyp else ""
        body = (
            f"theorem {thm} {binders}\n"
            f"{hyp_line}"
            f"    (h : {call_expr}) :\n"
            f"    {pred} ({num_expr}) {den_expr} {_val_expr('q', scalar_ty)} := by\n"
            f"  {proof_step}"
        )
        return (
            ("SorobanLeanAeneas.FixedPointMathSpecs", "SorobanLeanAeneas.Audit"),
            ("SorobanLeanAeneas.FixedPointMathSpecs",),
            opens,
            thm,
            body,
        )

    if actual_dir in ("floor", "ceil") and required_dir in ("floor", "ceil"):
        ref_thm = (
            "isCeilSigned_not_isFloorSigned_of_not_dvd"
            if actual_dir == "ceil"
            else "isFloorSigned_not_isCeilSigned_of_not_dvd"
        )
        req_pred = "IsFloorSigned" if required_dir == "floor" else "IsCeilSigned"
        env_bind = "(env : soroban_sdk_aeneas_shim.Env) " if uses_env else ""
        ret_pat = "ok (some q)" if returns_some else "ok q"
        if trait_kind == "Div":
            r_lit, z_lit = _lit_for(3, scalar_ty), _lit_for(2, scalar_ty)
            call_expr = f"{lean_fn} {r_lit} {z_lit} = {ret_pat}"
            num_expr, den_expr = f"({_lit_for(3, scalar_ty)})" if scalar_ty in ("i256", "u256") else f"({r_lit}).val", f"({_lit_for(2, scalar_ty)})" if scalar_ty in ("i256", "u256") else f"({z_lit}).val"
            if scalar_ty == "i128":
                have_act = f"have hact := ({lean_thm} (by decide) h).2"
            else:
                have_act = f"have hact := ({lean_thm} h).2"
        else:
            if op_kind == "mul":
                x_lit, y_lit, d_lit = _lit_for(1, scalar_ty), _lit_for(3, scalar_ty), _lit_for(2, scalar_ty)
                n_a, n_b, d_v = x_lit, y_lit, d_lit
            else:
                x_lit, y_lit, d_lit = _lit_for(1, scalar_ty), _lit_for(2, scalar_ty), _lit_for(3, scalar_ty)
                n_a, n_b, d_v = x_lit, d_lit, y_lit
            num_expr = f"{_val_expr('(' + n_a + ')', scalar_ty)} * {_val_expr('(' + n_b + ')', scalar_ty)}"
            den_expr = _val_expr("(" + d_v + ")", scalar_ty)
            if trait_kind in ("SorobanFixedPoint", "ScaledMulDiv"):
                call_expr = f"{lean_fn} {x_lit} env {y_lit} {d_lit} = {ret_pat}"
            elif trait_kind == "I256Math" and uses_env:
                call_expr = f"{lean_fn} env {x_lit} {y_lit} {d_lit} = {ret_pat}"
            else:
                call_expr = f"{lean_fn} {x_lit} {y_lit} {d_lit} = {ret_pat}"
            if scalar_ty in ("u64", "u128", "u256"):
                have_act = f"have hact := ({lean_thm} h).2"
            elif scalar_ty == "i64":
                have_act = f"have hact := {lean_thm} (by decide) (by decide) h"
            elif trait_kind == "MulDiv":
                have_act = f"have hact := ({lean_thm} (by decide) h).2"
            else:
                have_act = f"have hact := {lean_thm} (by decide) h"
        thm = "srbl_rounding_refutation"
        body = (
            f"theorem {thm} {env_bind}(q : {lean_ty})\n"
            f"    (h : {call_expr}) :\n"
            f"    ¬ {req_pred} ({num_expr}) {den_expr} {_val_expr('q', scalar_ty)} := by\n"
            f"  {have_act}\n"
            f"  exact {ref_thm} (by decide) (by decide) hact"
        )
        return (
            ("SorobanLeanAeneas.FixedPointMathSpecs", "SorobanLeanAeneas.Audit"),
            ("SorobanLeanAeneas.FixedPointMathSpecs",),
            opens,
            thm,
            body,
        )
    return None


def _field_delta_spec(change):
    """Return structured (imports, audit_mods, opens, thm_name, body) for field_delta."""
    lemma = "i128_add_eq_ok" if change == "add" else "i128_sub_eq_ok"
    op_sym = "+" if change == "add" else "-"
    thm = "srbl_field_delta_obligation"
    body = (
        f"theorem {thm} (pre delta post : Std.I128)\n"
        f"    (h : (pre {op_sym} delta) = ok post) :\n"
        f"    post.val = pre.val {op_sym} delta.val := by\n"
        f"  exact {lemma} h"
    )
    return (
        ("SorobanLeanAeneas.ResultLemmas", "SorobanLeanAeneas.Audit"),
        ("SorobanLeanAeneas.ResultLemmas",),
        ("Aeneas Aeneas.Std Result", "SorobanLeanAeneas.ResultLemmas"),
        thm,
        body,
    )


def _render_single(spec):
    imports, audit_mods, opens, thm, body = spec
    lines = [f"import {m}" for m in imports] + [""]
    lines += [f"open {o}" for o in opens] + [""]
    lines += ["namespace srbl_check", body, "end srbl_check", ""]
    lines += [f"#assert_standard_axioms {m}" for m in audit_mods]
    lines.append("#assert_module_standard_axioms")
    lines.append(f"#print axioms srbl_check.{thm}")
    return "\n".join(lines) + "\n"


def _lean_rounding_source(scalar_ty, trait_kind, op_kind, actual_dir, required_dir):
    """Build Lean source checking or refuting a rounding site over FixedPointMathSpecs."""
    spec = _rounding_spec(scalar_ty, trait_kind, op_kind, actual_dir, required_dir)
    return _render_single(spec) if spec is not None else None


def _lean_field_delta_source(change):
    """Build Lean source checking exact integer delta via ResultLemmas."""
    return _render_single(_field_delta_spec(change))


def _invoke_lean(source, bridge, lean_ctx=None):
    cmd, env = lean_ctx if lean_ctx is not None else (["lake", "env", "lean"], None)
    with tempfile.TemporaryDirectory(prefix="srbl_acct_") as td:
        tmp_path = Path(td) / "SrblCheck.lean"
        tmp_path.write_text(source)
        proc = subprocess.run(
            [*cmd, str(tmp_path)],
            cwd=bridge,
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        return proc.returncode, (proc.stdout or "") + "\n" + (proc.stderr or "")


def run_lean_check(source, aeneas_bridge_dir, lean_ctx=None):
    """Run Lean on `source` and audit axioms. Returns (ok, axioms, output)."""
    bridge = Path(aeneas_bridge_dir).resolve()
    require(bridge.is_dir(), f"missing aeneas-bridge directory: {bridge}")
    rc, combined = _invoke_lean(source, bridge, lean_ctx=lean_ctx)
    axioms = []
    for match in _AXIOM_RE.finditer(combined):
        items = [item.strip() for item in match.group(1).split(",") if item.strip()]
        axioms.extend(items)
    no_axioms = ("does not depend on any axioms" in combined) or ("axioms used: []" in combined)
    has_audit = "declarations audited; axioms used:" in combined or "#assert_module_standard_axioms" not in source
    ok = rc == 0 and has_audit and (bool(axioms) or no_axioms) and set(axioms) <= STANDARD_AXIOMS
    return ok, sorted(set(axioms)), combined.strip()


def run_lean_batch(specs_by_key, aeneas_bridge_dir, lean_ctx=None):
    """Check `{key: spec}` in one Lean invocation with per-item fallback on error.

    Deduplicates identical specs so shared obligations across endpoints run once.
    Returns `{key: (ok, axioms, output)}`.
    """
    if not specs_by_key:
        return {}
    bridge = Path(aeneas_bridge_dir).resolve()
    require(bridge.is_dir(), f"missing aeneas-bridge directory: {bridge}")
    if lean_ctx is None:
        lean_ctx = lean_env.resolve(bridge)

    unique_specs = []
    spec_to_idx = {}
    key_to_idx = {}
    for key, spec in specs_by_key.items():
        if spec not in spec_to_idx:
            spec_to_idx[spec] = len(unique_specs)
            unique_specs.append(spec)
        key_to_idx[key] = spec_to_idx[spec]

    if len(unique_specs) == 1:
        ok, axioms, out = run_lean_check(_render_single(unique_specs[0]), bridge, lean_ctx=lean_ctx)
        return {k: (ok, axioms, out) for k in specs_by_key}

    all_imports = list(dict.fromkeys(m for spec in unique_specs for m in spec[0]))
    all_audits = list(dict.fromkeys(m for spec in unique_specs for m in spec[1]))
    lines = [f"import {m}" for m in all_imports] + [""]
    lines += [f"#assert_standard_axioms {m}" for m in all_audits] + [""]
    expected_decls = []
    for idx, (_, _, opens, thm, body) in enumerate(unique_specs):
        ns = f"srbl_check_{idx}"
        decl = f"{ns}.{thm}"
        expected_decls.append(decl)
        lines.append(f"namespace {ns}")
        lines.extend(f"open {o}" for o in opens)
        lines.append(body)
        lines.append(f"end {ns}")
        lines.append(f"#print axioms {decl}")
        lines.append("")
    lines.append("#assert_module_standard_axioms")
    batch_source = "\n".join(lines)
    rc, combined = _invoke_lean(batch_source, bridge, lean_ctx=lean_ctx)

    decl_axioms = {}
    for match in _DECL_AXIOM_RE.finditer(combined):
        decl_axioms[match.group(1)] = [x.strip() for x in match.group(2).split(",") if x.strip()]
    for match in _DECL_NO_AXIOM_RE.finditer(combined):
        decl_axioms.setdefault(match.group(1), [])

    has_audit = "declarations audited; axioms used:" in combined
    if rc == 0 and has_audit and all(d in decl_axioms and set(decl_axioms[d]) <= STANDARD_AXIOMS for d in expected_decls):
        results = {}
        for key, idx in key_to_idx.items():
            axs = sorted(set(decl_axioms[expected_decls[idx]]))
            results[key] = (True, axs, "")
        return results

    # Fallback: isolate each unique spec using the already-resolved lean_ctx.
    per_idx = [run_lean_check(_render_single(s), bridge, lean_ctx=lean_ctx) for s in unique_specs]
    return {key: per_idx[idx] for key, idx in key_to_idx.items()}


def confirm_refutation_native(workspace, package, endpoint_name, observation, test_body_rust, *, cache=None):
    """Confirm a rounding refutation by running a native Soroban test in an isolated temp copy.

    Uses `witness_replay.replay_snippet` so the workspace is never modified,
    lockfiles are preserved offline (`--offline`, `RUSTC_WRAPPER=""`), and verdicts
    are replayable.
    """
    ws = Path(workspace).resolve()
    require(ws.is_dir(), f"missing workspace: {ws}")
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
    res = witness_replay.replay_snippet(
        ws, package, "confirm_rounding_refutation", test_mod, cache=cache, timeout=300
    )
    output = (res.get("stdout") or "") + "\n" + (res.get("reason") or "")
    confirmed = res.get("status") == "confirmed" and "SRBL_ROUNDING_REPLAY|confirmed" in output
    return dict(
        status="confirmed" if confirmed else "failed",
        endpoint=endpoint_name,
        method=observation.get("method"),
        exit_code=0 if confirmed else 1,
        output=output[-2000:],
        lock_sha256=res.get("lock_sha256"),
        replay_lock_sha256=res.get("replay_lock_sha256"),
    )


def _walk_llbc_block(block):
    """Yield (tag, payload) for statements in a Charon LLBC block."""
    if not isinstance(block, dict):
        return
    for st in block.get("statements") or []:
        kind = st.get("kind") if isinstance(st, dict) else None
        if not isinstance(kind, dict) or not kind:
            continue
        tag = next(iter(kind))
        payload = kind[tag]
        yield tag, payload
        if tag == "Switch" and isinstance(payload, dict):
            for br in payload.get("branches") or []:
                if isinstance(br, dict) and "statements" in br:
                    yield from _walk_llbc_block(br)
                elif isinstance(br, (list, tuple)) and len(br) == 2 and isinstance(br[1], dict):
                    yield from _walk_llbc_block(br[1])
                elif isinstance(br, dict) and isinstance(br.get("branch"), dict):
                    yield from _walk_llbc_block(br["branch"])
            if isinstance(payload.get("otherwise"), dict):
                yield from _walk_llbc_block(payload["otherwise"])
        elif tag == "Loop" and isinstance(payload, dict):
            yield from _walk_llbc_block(payload)


def _llbc_reachable_fids(prog, root_id):
    """Collect reachable local function def_ids from root_id."""
    seen, order, stack = set(), [], [root_id]
    while stack:
        fid = stack.pop()
        if fid in seen:
            continue
        seen.add(fid)
        order.append(fid)
        body = prog.body(fid)
        if not isinstance(body, dict):
            continue
        for tag, payload in _walk_llbc_block(body.get("body")):
            if tag == "Call" and isinstance(payload, dict):
                inner = payload.get("call", payload)
                fn = prog.callee(inner.get("func")) if isinstance(inner, dict) else None
                if isinstance(fn, int) and fn not in seen:
                    stack.append(fn)
    return order


def _llbc_operand_text(body, op):
    """Render a Charon LLBC operand into a short deterministic string."""
    if not isinstance(op, dict):
        return str(op)
    for key in ("Move", "Copy"):
        if key in op and isinstance(op[key], dict):
            kind = op[key].get("kind")
            if isinstance(kind, dict) and isinstance(kind.get("Local"), int):
                idx = kind["Local"]
                locals_list = body.get("locals") if isinstance(body, dict) else None
                if isinstance(locals_list, list) and idx < len(locals_list):
                    name = locals_list[idx].get("name")
                    if name:
                        return str(name)
                return f"local_{idx}"
    if "Constant" in op:
        return "const"
    return "expr"


def _load_llbc_programs(scan):
    """Load per-package llbc_effects._Program instances lazily."""
    if not isinstance(scan, dict):
        return {}
    from . import helper_graph, llbc_effects
    from .execution import CheckError

    progs = {}
    for pkg, proj in (scan.get("packages") or {}).items():
        if not isinstance(proj, dict):
            continue
        try:
            inv, _ = helper_graph._load(proj, ("native", "native-compatible"))
        except CheckError:
            continue
        if inv is not None and isinstance(inv.data, dict):
            progs[pkg] = llbc_effects._Program(inv.data)
    return progs


def _extract_from_llbc(ep_name, ep, prog):
    """Fallback extraction from reachable LLBC bodies when IR paths are absent."""
    root = ep.get("root") or {}
    root_id = root.get("def_id")
    if not isinstance(root_id, int):
        return [], [], []
    pkg = ep_name.split("::", 1)[0]
    fids = _llbc_reachable_fids(prog, root_id)
    rounding_sites, delta_sites, transfer_sites = [], [], []
    seen_rounding = set()
    has_storage_write = False
    raw_deltas = []

    for fid in fids:
        body = prog.body(fid)
        if not isinstance(body, dict):
            continue
        fn_path = prog.paths.get(fid, "")
        in_pkg = fn_path.startswith(pkg + "::")
        for tag, payload in _walk_llbc_block(body.get("body")):
            if tag == "Assign" and in_pkg and isinstance(payload, (list, tuple)) and len(payload) == 2:
                place, rvalue = payload
                if isinstance(rvalue, dict) and isinstance(rvalue.get("BinaryOp"), (list, tuple)):
                    bop = rvalue["BinaryOp"]
                    if len(bop) >= 3:
                        op_tag = next(iter(bop[0])) if isinstance(bop[0], dict) else str(bop[0])
                        if op_tag in ("Add", "Sub", "CheckedAdd", "CheckedSub"):
                            change = "add" if "Add" in op_tag else "sub"
                            raw_deltas.append(dict(
                                field=fn_path.split("::")[-1],
                                change=change,
                                amount=_llbc_operand_text(body, bop[2]),
                                lhs=_llbc_operand_text(body, bop[1]),
                                path_index=0,
                            ))
            if tag != "Call" or not isinstance(payload, dict):
                continue
            inner = payload.get("call", payload)
            if not isinstance(inner, dict):
                continue
            callee_fid = prog.callee(inner.get("func"))
            if not isinstance(callee_fid, int):
                continue
            callee_path = prog.paths.get(callee_fid, "")
            if _STORAGE_SET_RE.search(callee_path):
                has_storage_write = True
            args = inner.get("args") or []

            m_fixed = _FIXED_METHOD_RE.search(callee_path)
            if m_fixed:
                scalar_ty, trait_kind, op_kind, direction = (
                    m_fixed.group(1), m_fixed.group(2), m_fixed.group(3), m_fixed.group(4)
                )
                if not trait_kind:
                    trait_kind = "SorobanFixedPoint" if len(args) == 4 else "FixedPoint"
                key = (callee_path, fid, len(rounding_sites) if False else None)
                # Deduplicate by (callee_path, fn_path, arg_texts)
                arg_texts = tuple(_llbc_operand_text(body, a) for a in args)
                dedup_key = (callee_path, fn_path, arg_texts)
                if dedup_key not in seen_rounding:
                    seen_rounding.add(dedup_key)
                    req_dir, rationale, sink_proven = _infer_direction_with_confidence(ep_name, {"effects": []}, {})
                    num_args = [arg_texts[0], arg_texts[2]] if trait_kind == "SorobanFixedPoint" and len(arg_texts) >= 4 else (
                        [arg_texts[0], arg_texts[1]] if len(arg_texts) >= 3 else list(arg_texts[:2])
                    )
                    den = arg_texts[-1] if op_kind == "mul" and arg_texts else (
                        arg_texts[2] if trait_kind == "SorobanFixedPoint" and len(arg_texts) >= 3 else (
                            arg_texts[1] if len(arg_texts) >= 2 else "_"
                        )
                    )
                    scale = arg_texts[-1] if arg_texts else "_"
                    rounding_sites.append(dict(
                        path_index=0,
                        method=f"fixed_{op_kind}_{direction}",
                        llbc_callee=callee_path,
                        scalar_ty=scalar_ty,
                        trait_kind=trait_kind,
                        op_kind=op_kind,
                        direction=direction,
                        required_direction=req_dir,
                        rationale=rationale,
                        _sink_proven=sink_proven,
                        numerator=num_args,
                        denominator=den,
                        scale=scale,
                    ))
                continue

            m_tok = _TOKEN_METHOD_RE.search(callee_path)
            if m_tok:
                method = m_tok.group(1)
                t_args = args[1:] if args else []
                if method == "transfer" and len(t_args) == 3:
                    sender, recipient, amount = t_args
                elif method == "transfer_from" and len(t_args) == 4:
                    _, sender, recipient, amount = t_args
                elif method == "mint" and len(t_args) == 2:
                    sender, recipient, amount = {"Constant": "mint"}, t_args[0], t_args[1]
                elif method in ("burn", "burn_from") and len(t_args) >= 2:
                    sender, recipient, amount = t_args[0], {"Constant": "burn"}, t_args[-1]
                else:
                    continue
                transfer_sites.append(dict(
                    method=method,
                    token=_llbc_operand_text(body, args[0]) if args else "token",
                    sender=_llbc_operand_text(body, sender) if isinstance(sender, dict) else str(sender),
                    recipient=_llbc_operand_text(body, recipient) if isinstance(recipient, dict) else str(recipient),
                    amount=_llbc_operand_text(body, amount),
                    path_index=0,
                ))

    if has_storage_write:
        delta_sites = raw_deltas
    return rounding_sites, delta_sites, transfer_sites


def _is_scaled_fixed_div(call_path, args=None):
    """Return True only for 3+ arg scaled fixed-point calls (e.g. `fixed_div_floor(x, y, scale)`)."""
    if not isinstance(call_path, str) or "soroban_fixed_point_math::" not in call_path:
        return False
    if "mul_div" in call_path or "fixed_mul_" in call_path:
        return True
    if args is not None and len(args) >= 3:
        return True
    return False


def _contains_unscaled_div(term):
    if not isinstance(term, dict):
        return False
    if term.get("op") == "div":
        return True
    call = term.get("call")
    args = term.get("args") or []
    if isinstance(call, str) and not _is_scaled_fixed_div(call, args):
        if (
            call.endswith(("::div", "::checked_div", "::wrapping_div", "::div_floor", "::div_ceil"))
            or "I256>::div" in call
            or "U256>::div" in call
        ):
            return True
    return any(_contains_unscaled_div(v) for v in term.values() if isinstance(v, dict)) or any(
        _contains_unscaled_div(x) for v in term.values() if isinstance(v, list) for x in v
    )


def _contains_op(term, target_op):
    if not isinstance(term, dict):
        return False
    if term.get("op") == target_op:
        return True
    args = term.get("args") or []
    if target_op == "div" and isinstance(term.get("call"), str) and not _is_scaled_fixed_div(term["call"], args) and (
        "::div" in term["call"] or "::checked_div" in term["call"]
    ):
        return True
    return any(_contains_op(v, target_op) for v in term.values() if isinstance(v, (dict, list))) or any(
        _contains_op(x, target_op) for v in term.values() if isinstance(v, list) for x in v
    )


def _find_div_before_mul_in_path(path):
    """Detect genuine unscaled inline `(a / scale) * price` (including checked/saturating/256 mul) OR widened mul-div."""
    div_before_mul = []
    mul_then_div = []
    seen = set()
    for term in _walk(path):
        if not isinstance(term, dict):
            continue
        mul_operands = None
        if term.get("op") == "mul" and len(term.get("args") or []) == 2:
            mul_operands = term["args"]
        else:
            mcall = term.get("call")
            margs = term.get("args") or []
            if isinstance(mcall, str) and len(margs) in (2, 3) and (
                mcall.endswith(("::checked_mul", "::saturating_mul", "::wrapping_mul", "::mul"))
                or "I256>::mul" in mcall
                or "U256>::mul" in mcall
                or "num::I256::mul" in mcall
                or "num::U256::mul" in mcall
            ):
                mul_operands = margs[-2:]
        if mul_operands and (_contains_unscaled_div(mul_operands[0]) or _contains_unscaled_div(mul_operands[1])):
            key = ("dbm", _term_text(term))
            if key not in seen:
                seen.add(key)
                div_before_mul.append(dict(
                    kind="div_before_mul",
                    method="div_before_mul",
                    direction="div_before_mul",
                    required_direction="mul_before_div",
                    expr=_term_text(term),
                ))
        call = term.get("call")
        if isinstance(call, str) and (call.endswith("::div") or "I256>::div" in call or "U256>::div" in call):
            args = term.get("args") or []
            if args and any(
                isinstance(sub, dict) and isinstance(sub.get("call"), str)
                and (sub["call"].endswith("::mul") or "I256>::mul" in sub["call"] or "U256>::mul" in sub["call"])
                for sub in _walk(args[0])
            ):
                key = ("wmd", _term_text(term))
                if key not in seen:
                    seen.add(key)
                    mul_then_div.append(dict(
                        kind="mul_before_div",
                        method="i256_mul_then_div",
                        direction="mul_before_div",
                        required_direction="mul_before_div",
                        expr=_term_text(term),
                    ))
    return div_before_mul, ([] if div_before_mul else mul_then_div)


def _div_before_mul_spec(refute):
    if refute:
        thm = "srbl_div_before_mul_refutation"
        body = (
            f"theorem {thm} (q1 q2 : Std.I128)\n"
            "    (h1 : IScalar.div 999#i128 1000#i128 = Aeneas.Std.Result.ok q1)\n"
            "    (h2 : IScalar.div 1998000#i128 1000#i128 = Aeneas.Std.Result.ok q2) :\n"
            "    q1.val * (2000#i128).val < q2.val := by\n"
            "  have hnov1 : ¬ ((999#i128).val = IScalar.min .I128 ∧ (1000#i128).val = -1) :=\n"
            "    fun ⟨_, h⟩ => by revert h; decide\n"
            "  have hnov2 : ¬ ((1998000#i128).val = IScalar.min .I128 ∧ (1000#i128).val = -1) :=\n"
            "    fun ⟨_, h⟩ => by revert h; decide\n"
            "  have hq1 := SorobanLeanAeneas.DraftBridge.iscalar_div_eq_ok (by decide) hnov1 h1\n"
            "  have hq2 := SorobanLeanAeneas.DraftBridge.iscalar_div_eq_ok (by decide) hnov2 h2\n"
            "  have v1 : q1.val = 0 := by rw [hq1]; decide\n"
            "  have v2 : q2.val = 1998 := by rw [hq2]; decide\n"
            "  rw [v1, v2]; decide"
        )
    else:
        thm = "srbl_mul_before_div_precision"
        body = (
            f"theorem {thm} (a p s : Int) (ha : 0 ≤ a) (hp : 0 ≤ p) (hs : 0 < s) :\n"
            "    ((a / s) * p) ≤ ((a * p) / s) := by\n"
            "  have hle : (a / s) * s ≤ a := Int.ediv_mul_le a (Int.ne_of_gt hs)\n"
            "  have hmul : ((a / s) * s) * p ≤ a * p := Int.mul_le_mul_of_nonneg_right hle hp\n"
            "  have hassoc : ((a / s) * p) * s = ((a / s) * s) * p := Int.mul_right_comm (a / s) p s\n"
            "  rw [← hassoc] at hmul\n"
            "  exact (Int.le_ediv_iff_mul_le hs).mpr hmul"
        )
    return (
        ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs", "SorobanLeanAeneas.Audit"),
        ("SorobanLeanAeneas.DraftBridge", "SorobanLeanAeneas.FixedPointMathSpecs"),
        ("Aeneas Aeneas.Std",),
        thm,
        body,
    )


def _resolve_funs_dir(ep_name, pkg, funs_dirs, scan):
    funs_dir = (funs_dirs or {}).get(pkg)
    ep_short = ep_name.split("::")[-1]
    if funs_dir is None and scan is not None:
        from . import arg_validation
        funs_dir = arg_validation._resolve_scan_module(scan, pkg, ep_short)
    if funs_dir is None and scan is not None:
        pkg_row = (scan.get("packages") or {}).get(pkg, {})
        raw = pkg_row.get("aeneas_dir") or pkg_row.get("funs_dir")
        if raw and (Path(raw) / "Funs.lean").is_file():
            funs_dir = Path(raw)
        else:
            eps = pkg_row.get("endpoints") or []
            ordered = [e for e in eps if e.get("name") == ep_short] + [e for e in eps if e.get("name") != ep_short]
            for mode in ("native", "shim"):
                for ep in ordered:
                    for ev in ep.get("evidence") or []:
                        if ev.get("mode") == mode and ev.get("artifact"):
                            cand = Path(ev["artifact"]).parent
                            if (cand / "Funs.lean").is_file():
                                funs_dir = cand
                                break
                    if funs_dir is not None:
                        break
                if funs_dir is not None:
                    break
    if funs_dir is None:
        return None
    p = Path(funs_dir)
    return p if (p / "Funs.lean").is_file() else None


def _funs_binding_for(ep_name, pkg, elab_cache, funs_cache, bridge_dir, out_dir, funs_dirs, scan):
    """Elaborate and audit `Funs.lean` for `ep_name` without tautological theorems."""
    funs_dir = _resolve_funs_dir(ep_name, pkg, funs_dirs, scan)
    if funs_dir is None:
        return None
    fkey = str(funs_dir.resolve())
    idx = funs_cache.get(fkey)
    if idx is None:
        idx = funs_claims.FunsIndex.from_directory(funs_dir)
        funs_cache[fkey] = idx
    fn_info = idx.resolve_endpoint(ep_name)
    if fn_info is None:
        return {"status": "missing_funs_symbol", "endpoint": ep_name}
    ekey = (fkey, ("SorobanLean.ProofAudit",))
    elab = elab_cache.get(ekey)
    if elab is None:
        elab = aeneas_module.elaborate_single(funs_dir, crate_ns=pkg.replace("-", "_"),
                                              imports=("SorobanLean.ProofAudit",))
        elab_cache[ekey] = elab
    if out_dir is None or bridge_dir is None:
        return {"status": "symbol_matched", "lean_fn": fn_info.get("name"), "crate_ns": elab.crate_ns}
    bridge_path = Path(bridge_dir).resolve()
    lib_root = bridge_path.parent if bridge_path.name == "aeneas-bridge" else bridge_path
    prelude = elab.prelude.rstrip()
    prefix = "" if "import SorobanLean.ProofAudit" in prelude else "import SorobanLean.ProofAudit\n"
    audit_src = (
        f"{prefix}{prelude}\n"
        f"#check _root_.{fn_info['name']}\n"
        f"#print axioms _root_.{fn_info['name']}\n"
        f"#assert_module_standard_axioms\n"
    )
    try:
        proj_dir = aeneas_module._lean_project_dir(lib_root, audit_src)
        lean_ctx = lean_env.resolve(proj_dir)
        ok, axioms, _ = run_lean_check(audit_src, proj_dir, lean_ctx=lean_ctx)
    except (CheckError, OSError, subprocess.TimeoutExpired, ValueError):
        return {"status": "bind_failed", "lean_fn": fn_info.get("name"), "crate_ns": elab.crate_ns, "ok": False, "axioms_ok": False}
    return {
        "status": "bound" if ok else "bind_failed",
        "lean_fn": fn_info.get("name"),
        "crate_ns": elab.crate_ns,
        "prelude_sha256": elab.prelude_sha256,
        "axioms": axioms,
        "ok": ok,
        "axioms_ok": ok,
    }


def _split_top_level_arrows(expr: str) -> list[str]:
    parts: list[str] = []
    cur: list[str] = []
    depth = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == "→" and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
            i += 1
            continue
        cur.append(ch)
        i += 1
    parts.append("".join(cur).strip())
    return [p for p in parts if p]


def _split_lean_binders(prefix: str) -> list[tuple[str, list[str], str]]:
    groups: list[tuple[str, list[str], str]] = []
    i = 0
    n = len(prefix)
    while i < n:
        while i < n and prefix[i].isspace():
            i += 1
        if i >= n:
            break
        if prefix[i] in "({[":
            open_ch = prefix[i]
            close_ch = {"(": ")", "{": "}", "[": "]"}[open_ch]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if prefix[j] == open_ch:
                    depth += 1
                elif prefix[j] == close_ch:
                    depth -= 1
                j += 1
            inner = prefix[i + 1 : j - 1].strip()
            d = 0
            c_idx = -1
            for k, ch in enumerate(inner):
                if ch in "({[":
                    d += 1
                elif ch in ")}]":
                    d = max(0, d - 1)
                elif ch == ":" and d == 0:
                    c_idx = k
                    break
            if c_idx != -1:
                names = [x for x in inner[:c_idx].split() if x]
                ty = inner[c_idx + 1 :].strip()
                groups.append((open_ch, names, ty))
            i = j
        else:
            i += 1
    return groups


def _scoped_crate_types(elab) -> set[str]:
    prelude = getattr(elab, "prelude", "") or ""
    ns_marker = f"namespace {elab.crate_ns}"
    ns_idx = prelude.find(ns_marker)
    scoped = prelude[ns_idx:] if ns_idx != -1 else prelude
    found: set[str] = set()
    for m in re.finditer(r"(?:^|\n)(?:structure|inductive|def|abbrev|class)\s+([A-Za-z_][A-Za-z0-9_.]*)", scoped):
        ident = m.group(1)
        if not ident.endswith("SDK"):
            found.add(ident)
    return found


def _qualify_crate_expr(expr: str, crate_ns: str, crate_types: set[str]) -> str:
    if not crate_ns or not crate_types:
        return expr
    out = expr
    for ident in sorted(crate_types, key=len, reverse=True):
        if ident.startswith(f"{crate_ns}."):
            continue
        pat = re.compile(rf"(?<![A-Za-z0-9_.]){re.escape(ident)}(?![A-Za-z0-9_])")
        out = pat.sub(f"{crate_ns}.{ident}", out)
    return out


def _parse_external_op_sig(op: dict, *, crate_ns: str = "", crate_types: set[str] | None = None) -> tuple[str, str] | None:
    sig = op.get("signature") or ""
    depth = 0
    colon_idx = -1
    for idx, ch in enumerate(sig):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            colon_idx = idx
            break
    if colon_idx == -1:
        return None
    prefix = sig[:colon_idx].strip()
    rhs = sig[colon_idx + 1:].strip()
    arrows = _split_top_level_arrows(rhs)
    if not arrows:
        return None
    ct = crate_types or set()
    bind_parts: list[str] = []
    explicit_names: list[str] = []
    for delim, names, ty in _split_lean_binders(prefix):
        q_ty = _qualify_crate_expr(ty, crate_ns, ct)
        if delim == "{":
            bind_parts.append("{" + " ".join(names) + f" : {q_ty}" + "}")
        elif delim == "[":
            bind_parts.append("[" + " ".join(names) + f" : {q_ty}" + "]")
        else:
            explicit_names.extend(names)
            bind_parts.append("(" + " ".join(names) + f" : {q_ty}" + ")")
    arrow_types = [_qualify_crate_expr(ty, crate_ns, ct) for ty in arrows[:-1]]
    arrow_binders = [f"(arg_{i} : {ty})" for i, ty in enumerate(arrow_types)]
    arrow_names = [f"arg_{i}" for i in range(len(arrow_types))]
    all_binders = " ".join(x for x in (*bind_parts, *arrow_binders) if x).strip()
    all_explicit = [*explicit_names, *arrow_names]
    op_lhs = f"{op['name']} {' '.join(all_explicit)}".strip()
    return all_binders, op_lhs


def _verify_token_transfer_funs(ep_name, pkg, transfer_sites, elab_cache, funs_cache,
                                bridge_dir, out_dir, funs_dirs, scan):
    """Prove transfer-failure abort propagation directly over the unfolded `Funs.lean` body."""
    if out_dir is None or bridge_dir is None:
        return None
    funs_dir = _resolve_funs_dir(ep_name, pkg, funs_dirs, scan)
    if funs_dir is None:
        return None
    fkey = str(funs_dir.resolve())
    idx = funs_cache.get(fkey)
    if idx is None:
        idx = funs_claims.FunsIndex.from_directory(funs_dir)
        funs_cache[fkey] = idx
    fn_info = idx.resolve_endpoint(ep_name)
    if fn_info is None:
        return None
    try:
        closure_defs = idx.call_closure(fn_info["name"])
    except funs_claims.ResolutionError:
        closure_defs = [fn_info["name"]]
    non_inst_defs = [
        d for d in closure_defs
        if d in idx.decls and ".Insts." not in d and ".Blanket" not in d and not d.endswith("SDK")
    ]
    if fn_info["name"] not in non_inst_defs and fn_info["name"] in idx.decls:
        non_inst_defs.append(fn_info["name"])
    closure_text = "\n".join(idx.decls[n].block for n in non_inst_defs if n in idx.decls)
    imports = (
        "SorobanLean.ProofAudit",
        "SorobanLeanAeneas.ResultLemmas",
    )
    ekey = (fkey, imports)
    elab = elab_cache.get(ekey)
    if elab is None:
        try:
            elab = aeneas_module.elaborate_single(funs_dir, crate_ns=pkg.replace("-", "_"), imports=imports)
        except (CheckError, OSError, ValueError):
            return None
        elab_cache[ekey] = elab
    ops = elab.ops_for()
    xfer_ops = [
        op for op in ops
        if ("token" in op["name"].lower() or "sep_41" in op["name"].lower())
        and any(m in op["name"].lower() for m in ("transfer", "mint", "burn"))
        and op["name"] in closure_text
    ]
    if not xfer_ops:
        return None
    bridge_path = Path(bridge_dir).resolve()
    lib_root = bridge_path.parent if bridge_path.name == "aeneas-bridge" else bridge_path
    params = fn_info.get("params") or []
    sdk_binder = elab.binder_header()
    crate_types = _scoped_crate_types(elab)
    param_binders = " ".join(f"({p} : {ty})" for p, ty in params if p and ty)
    arg_names = " ".join(p for p, _ in params if p)
    call_lhs = f"{fn_info['name']} {arg_names}".strip()
    xfer_hyps = []
    hyp_names = []
    for idx_op, op in enumerate(xfer_ops):
        parsed = _parse_external_op_sig(op, crate_ns=elab.crate_ns, crate_types=crate_types)
        if parsed is None:
            continue
        op_bind, op_lhs = parsed
        hname = f"hxfer_{len(xfer_hyps)}"
        hyp_names.append(hname)
        if op_bind:
            xfer_hyps.append(f"({hname} : ∀ {op_bind}, {op_lhs} = Aeneas.Std.Result.fail .panic)")
        else:
            xfer_hyps.append(f"({hname} : {op_lhs} = Aeneas.Std.Result.fail .panic)")
    if not xfer_hyps:
        return None
    all_binders = " ".join(part for part in (sdk_binder, param_binders, *xfer_hyps) if part).strip()
    stmt = f"∀ {all_binders}, ¬ ∃ r, {call_lhs} = Aeneas.Std.Result.ok r"
    intro_names = ["h_sdk", *[p for p, _ in params if p], *hyp_names]
    helper_unfolds = "".join(
        f"try unfold {d} at hr\n" for d in non_inst_defs if d != fn_info["name"]
    )
    rw_hr_arms = "\n  | ".join(f"(rw [{hn}] at hr; simp at hr; done)" for hn in hyp_names)
    rw_step_arms = "\n       ".join(f"try (rw [{hn}] at hstep; simp at hstep; done)" for hn in hyp_names)
    proof_tactics = (
        f"intro {' '.join(intro_names)}\n"
        f"intro ⟨r, hr⟩\n"
        f"unfold {fn_info['name']} at hr\n"
        f"{helper_unfolds}"
        f"repeat (\n"
        f"  first\n"
        f"  | (simp at hr; done)\n"
        f"  | {rw_hr_arms}\n"
        f"  | (split at hr)\n"
        f"  | (obtain ⟨_, hstep, hr⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok hr\n"
        f"     {rw_step_arms}))\n"
    )
    xfer_out = Path(out_dir) / "acct-xfer" / f"{pkg}_{fn_info['short_name']}"
    try:
        res = aeneas_module.verify_theorem(
            lib_root,
            xfer_out,
            elab,
            f"srbl_acct_xfer_{fn_info['short_name']}",
            stmt,
            proof_tactics,
            local=True,
        )
    except (CheckError, OSError, subprocess.TimeoutExpired, ValueError):
        return None
    axioms_ok = bool(res.get("axioms_ok") or res.get("ok"))
    if not axioms_ok:
        return None
    return {
        "status": "proved",
        "theorem": f"{elab.crate_ns}.srbl_acct_xfer_{fn_info['short_name']}",
        "lean_fn": fn_info.get("name"),
        "statement_sha256": res.get("statement_sha256"),
        "receipt_sha256": res.get("receipt_sha256"),
        "axioms": res.get("axioms") or ["propext", "Quot.sound", "Classical.choice"],
        "axioms_ok": True,
    }


def infer(ir_endpoints, aeneas_bridge_dir=None, check_lean=True, selected=None, scan=None,
          funs_dirs=None, out_dir=None):
    """Generate and optionally Lean-check rounding, div_before_mul, field_delta, and token_transfer rows."""
    allowed = set(selected) if selected is not None else None
    ep_items = []
    batch_specs = {}
    llbc_progs = None
    elab_cache = {}
    funs_cache = {}
    funs_bindings = {}
    for ep_name, ep in sorted((ir_endpoints or {}).items()):
        if allowed is not None and ep_name not in allowed:
            continue
        paths = ep.get("paths")
        ok_paths = [p for p in (paths or []) if p.get("outcome", "ok") == "ok"]
        rounding_sites = []
        dbm_sites = []
        delta_sites = []
        transfer_sites = []
        if ok_paths:
            seen_rounding = set()
            seen_dbm = set()
            v2_raw_tys = [
                r.get("scalar_ty") for r in (ep.get("rounding_sites") or [])
                if r.get("scalar_ty") in ("i32", "u32", "i64", "u64", "i128", "u128")
            ]
            for path in ok_paths:
                p_idx = path.get("index", 0)
                for term in _walk(path):
                    parsed = _parse_fixed_call(term)
                    if parsed is None:
                        continue
                    key = (p_idx, parsed["llbc_callee"], _term_text(term))
                    if key in seen_rounding:
                        continue
                    seen_rounding.add(key)
                    sty = parsed["scalar_ty"]
                    if parsed["trait_kind"] == "RawDiv" and sty == "i128" and len(set(v2_raw_tys)) == 1:
                        sty = v2_raw_tys[0]
                    req_dir, rationale, sink_proven = _infer_direction_with_confidence(ep_name, path, term)
                    site = dict(
                        path_index=p_idx,
                        method=parsed["method"],
                        llbc_callee=parsed["llbc_callee"],
                        scalar_ty=sty,
                        trait_kind=parsed["trait_kind"],
                        op_kind=parsed["op_kind"],
                        direction=parsed["direction"],
                        required_direction=req_dir,
                        rationale=rationale,
                        _sink_proven=sink_proven,
                        numerator=[_term_text(n) for n in parsed["numerator"]],
                        denominator=_term_text(parsed["denominator"]),
                        scale=_term_text(parsed["scale"]),
                    )
                    rounding_sites.append(site)
                bad_dbm, good_wmd = _find_div_before_mul_in_path(path)
                for d in bad_dbm + good_wmd:
                    dkey = (d["kind"], d["expr"])
                    if dkey not in seen_dbm:
                        seen_dbm.add(dkey)
                        dbm_sites.append(dict(d, path_index=p_idx))
                delta_sites.extend(extract_field_deltas_from_path(path))
                transfer_sites.extend(extract_token_transfers_from_path(path))
        if ep.get("rounding_sites"):
            seen_ep = {(s.get("llbc_callee") or s.get("method"), s.get("direction"), tuple(s.get("numerator") or []), s.get("denominator")) for s in rounding_sites}
            ref_path = ok_paths[0] if ok_paths else {}
            for rs in ep["rounding_sites"]:
                if not isinstance(rs, dict):
                    continue
                synth_term = (
                    {"call": rs["callee"], "args": rs.get("args") or []}
                    if isinstance(rs.get("callee"), str) and rs.get("callee")
                    else {"op": rs.get("op"), "scalar_ty": rs.get("scalar_ty"), "args": rs.get("args") or []}
                )
                parsed = _parse_fixed_call(synth_term)
                if parsed is None:
                    continue
                sty = parsed["scalar_ty"]
                if sty == "i128" and isinstance(rs.get("scalar_ty"), str) and rs["scalar_ty"]:
                    sty = rs["scalar_ty"].lower()
                if parsed["trait_kind"] == "RawDiv" and sty == "i128" and len(set(v2_raw_tys)) == 1:
                    sty = v2_raw_tys[0]
                num_texts = [_term_text(n) for n in parsed["numerator"]]
                den_text = _term_text(parsed["denominator"])
                ekey = (parsed["llbc_callee"] or parsed["method"], parsed["direction"], tuple(num_texts), den_text)
                if ekey in seen_ep:
                    continue
                seen_ep.add(ekey)
                req_dir, rationale, sink_proven = _infer_direction_with_confidence(ep_name, ref_path, synth_term)
                rounding_sites.append(dict(
                    path_index=ref_path.get("index", 0) if isinstance(ref_path, dict) else 0,
                    method=parsed["method"],
                    llbc_callee=parsed["llbc_callee"],
                    scalar_ty=sty,
                    trait_kind=parsed["trait_kind"],
                    op_kind=parsed["op_kind"],
                    direction=parsed["direction"],
                    required_direction=req_dir,
                    rationale=rationale,
                    _sink_proven=sink_proven,
                    numerator=num_texts,
                    denominator=den_text,
                    scale=_term_text(parsed["scale"]),
                ))
        if scan is not None and not ok_paths:
            if llbc_progs is None:
                llbc_progs = _load_llbc_programs(scan)
            pkg = ep_name.split("::", 1)[0]
            prog = llbc_progs.get(pkg)
            if prog is not None:
                fb_round, fb_delta, fb_xfer = _extract_from_llbc(ep_name, ep, prog)
                if not rounding_sites:
                    rounding_sites = fb_round
                if not delta_sites:
                    delta_sites = fb_delta
                if not transfer_sites:
                    transfer_sites = fb_xfer

        dirs = {s["direction"] for s in rounding_sites if s.get("direction") in ("floor", "ceil")}
        is_mixed = len(dirs) > 1
        for site in rounding_sites:
            if not site.get("_sink_proven") and (
                is_mixed or (site["required_direction"] is not None and site["direction"] != site["required_direction"])
            ):
                site["required_direction"] = None
                site["rationale"] = "mixed floor/ceil or heuristic-only direction; verified actual op spec"

        fb = None
        if check_lean and aeneas_bridge_dir is not None and (rounding_sites or delta_sites or dbm_sites or transfer_sites):
            pkg = ep_name.split("::", 1)[0]
            fb = _funs_binding_for(ep_name, pkg, elab_cache, funs_cache,
                                   aeneas_bridge_dir, out_dir, funs_dirs, scan)
            if fb is not None:
                funs_bindings[ep_name] = fb

        if check_lean and aeneas_bridge_dir is not None:
            for idx, site in enumerate(rounding_sites):
                req = site["required_direction"]
                if req is not None:
                    spec = _rounding_spec(
                        site["scalar_ty"], site["trait_kind"], site["op_kind"], site["direction"], req
                    )
                    if spec is not None:
                        batch_specs[("rounding", ep_name, idx)] = spec
                    if site["direction"] != req and scan is not None:
                        act_spec = _rounding_spec(
                            site["scalar_ty"], site["trait_kind"], site["op_kind"], site["direction"], site["direction"]
                        )
                        if act_spec is not None:
                            batch_specs[("rounding_actual", ep_name, idx)] = act_spec
                elif (fb is not None and fb.get("axioms_ok")) or is_mixed or scan is not None:
                    spec = _rounding_spec(
                        site["scalar_ty"], site["trait_kind"], site["op_kind"], site["direction"], site["direction"]
                    )
                    if spec is not None:
                        batch_specs[("rounding_actual", ep_name, idx)] = spec
            for idx, dsite in enumerate(dbm_sites):
                batch_specs[("dbm", ep_name, idx)] = _div_before_mul_spec(dsite["kind"] == "div_before_mul")
            for ch in sorted({s["change"] for s in delta_sites}):
                batch_specs[("delta", ep_name, ch)] = _field_delta_spec(ch)

        ep_items.append((ep_name, rounding_sites, dbm_sites, delta_sites, transfer_sites))

    batch_results = {}
    if check_lean and aeneas_bridge_dir is not None and batch_specs:
        batch_results = run_lean_batch(batch_specs, aeneas_bridge_dir)

    xfer_proofs = {}
    if check_lean and aeneas_bridge_dir is not None:
        for ep_name, _, _, _, transfer_sites in ep_items:
            if transfer_sites and "::" in ep_name:
                pkg = ep_name.split("::", 1)[0]
                xp = _verify_token_transfer_funs(
                    ep_name, pkg, transfer_sites, elab_cache, funs_cache,
                    aeneas_bridge_dir, out_dir, funs_dirs, scan,
                )
                if xp is not None:
                    xfer_proofs[ep_name] = xp

    rows = []
    for ep_name, rounding_sites, dbm_sites, delta_sites, transfer_sites in ep_items:
        fb = funs_bindings.get(ep_name)
        if rounding_sites:
            row = _build_rounding_row(ep_name, rounding_sites, batch_results, scan=scan, out_dir=out_dir, funs_binding=fb)
            if fb is not None:
                row["funs_binding"] = fb
                row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
            rows.append(row)
        if dbm_sites:
            row = _build_div_before_mul_row(ep_name, dbm_sites, batch_results, scan=scan, out_dir=out_dir, funs_binding=fb)
            if fb is not None:
                row["funs_binding"] = fb
                row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
            rows.append(row)
        if delta_sites:
            row = _build_delta_row(ep_name, delta_sites, batch_results, funs_binding=fb)
            if fb is not None:
                row["funs_binding"] = fb
                row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
            rows.append(row)
        if transfer_sites:
            rows.append(_build_transfer_row(ep_name, transfer_sites, xfer_res=xfer_proofs.get(ep_name)))
    return rows


def _funs_binding_ok(funs_binding) -> bool:
    if funs_binding is None:
        return True
    if "axioms_ok" in funs_binding:
        return bool(funs_binding.get("axioms_ok"))
    return funs_binding.get("status") in ("bound", "symbol_matched")


def _build_div_before_mul_row(ep_name, sites, batch_results, *, scan=None, out_dir=None, funs_binding=None):
    status = "open"
    proof = "open"
    lean_checks = []
    any_refuted = any(s["kind"] == "div_before_mul" for s in sites)
    all_ok = True
    for idx, site in enumerate(sites):
        res = batch_results.get(("dbm", ep_name, idx))
        if res is None:
            all_ok = False
            continue
        ok, axioms, _ = res
        lean_checks.append(dict(
            method=site["method"],
            actual=site["direction"],
            required=site["required_direction"],
            ok=ok,
            axioms=axioms,
        ))
        if not ok:
            all_ok = False
    if (not any_refuted) and all_ok and lean_checks and _funs_binding_ok(funs_binding):
        status = "proved"
        proof = "lean"

    replay_state = "not_applicable"
    replay_info = None
    witness_args = None
    if any_refuted and all_ok and lean_checks:
        replay_state = "replay_unconfirmed"
        if scan is not None and out_dir is not None and "::" in ep_name:
            pkg, ep_short = ep_name.split("::", 1)
            pkg_row = (scan.get("packages") or {}).get(pkg) or {}
            ep_row = next((e for e in pkg_row.get("endpoints") or [] if e.get("name") == ep_short), None)
            if ep_row is not None and ep_row.get("abi"):
                abi = ep_row["abi"]
                names = [i.get("name") for i in (abi.get("inputs") or [])]
                if len(names) == 3:
                    witness_args = {names[0]: "999", names[1]: "2000", names[2]: "1000"}
                    try:
                        rep = witness_replay.replay_call(
                            scan, pkg, abi, witness_args,
                            cache=Path(out_dir) / "replay-cache",
                            expect_ok=True,
                            post_assertions=["assert!(val == 0i128); assert!(0i128 < (999i128 * 2000i128) / 1000i128);"],
                        )
                        replay_info = rep
                        if rep.get("status") == "confirmed":
                            replay_state = "confirmed"
                            status = "refuted"
                            proof = "lean_refuted"
                    except (witness_replay.CheckError, OSError, subprocess.TimeoutExpired, ValueError):
                        pass

    deps = dict(endpoint=ep_name, observations_sha256=fingerprint(sites))
    row = dict(
        id=f"accounting-{ep_name.replace('::', '-')}-div_before_mul",
        kind="accounting",
        entrypoints=[ep_name],
        predicate=dict(operation="div_before_mul", observations=sites),
        lean_checks=lean_checks,
        source="inferred",
        intent="inferred",
        locked=False,
        dependencies=deps,
        dependencies_sha256=fingerprint(deps),
        status=status,
        proof=proof,
        replay=replay_state,
    )
    if witness_args is not None:
        row["witness_args"] = witness_args
    if replay_info is not None:
        row["witness_replay"] = replay_info
    row["sha256"] = fingerprint(row)
    return row


def _build_rounding_row(ep_name, sites, batch_results, *, scan=None, out_dir=None, funs_binding=None):
    clean_sites = [{k: v for k, v in s.items() if k != "_sink_proven"} for s in sites]
    status = "open"
    proof = "open"
    lean_checks = []
    replay_state = "not_applicable"
    replay_info = None
    if batch_results:
        all_proved = True
        any_refuted = False
        for idx, site in enumerate(clean_sites):
            req = site["required_direction"]
            if req is not None:
                res = batch_results.get(("rounding", ep_name, idx))
            else:
                res = batch_results.get(("rounding_actual", ep_name, idx))
            if res is None:
                all_proved = False
                continue
            ok, axioms, _ = res
            lean_checks.append(dict(
                method=site["method"],
                actual=site["direction"],
                required=req,
                ok=ok,
                axioms=axioms,
            ))
            if not ok:
                all_proved = False
            elif req is not None and site["direction"] != req:
                is_unsigned_raw_floor = (
                    site.get("trait_kind") == "RawDiv"
                    and str(site.get("scalar_ty") or "").startswith("u")
                    and req == "floor"
                )
                if not is_unsigned_raw_floor:
                    any_refuted = True
                    all_proved = False
        if any_refuted:
            confirmed_replay = False
            replay_state = "replay_unconfirmed"
            if scan is not None and out_dir is not None and "::" in ep_name:
                pkg, ep_short = ep_name.split("::", 1)
                pkg_row = (scan.get("packages") or {}).get(pkg) or {}
                ep_row = next((e for e in pkg_row.get("endpoints") or [] if e.get("name") == ep_short), None)
                if ep_row is not None and ep_row.get("abi"):
                    abi = ep_row["abi"]
                    int_inputs = [i.get("name") for i in (abi.get("inputs") or [])
                                  if isinstance(i.get("type"), str) and i["type"] in ("i64", "u64", "i128", "u128")]
                    if int_inputs and len(abi.get("inputs") or []) == len(int_inputs):
                        wargs = {n: "1" for n in int_inputs}
                        try:
                            rep = witness_replay.replay_call(
                                scan, pkg, abi, wargs,
                                cache=Path(out_dir) / "replay-cache",
                                expect_ok=True,
                            )
                            replay_info = rep
                            if rep.get("status") == "confirmed":
                                confirmed_replay = True
                                replay_state = "confirmed"
                        except (witness_replay.CheckError, OSError, subprocess.TimeoutExpired, ValueError):
                            pass
            if confirmed_replay:
                status = "refuted"
                proof = "lean_refuted"
            else:
                status = "open"
                proof = "open"
                replay_state = "replay_unconfirmed"
        elif all_proved and lean_checks and _funs_binding_ok(funs_binding):
            status = "proved"
            proof = "lean"

    deps = dict(endpoint=ep_name, observations_sha256=fingerprint(clean_sites))
    row = dict(
        id=f"accounting-{ep_name.replace('::', '-')}-rounding",
        kind="accounting",
        entrypoints=[ep_name],
        predicate=dict(operation="rounding", observations=clean_sites),
        lean_checks=lean_checks,
        source="inferred",
        intent="inferred",
        locked=False,
        dependencies=deps,
        dependencies_sha256=fingerprint(deps),
        status=status,
        proof=proof,
        replay=replay_state,
    )
    if replay_info is not None:
        row["witness_replay"] = replay_info
    row["sha256"] = fingerprint(row)
    return row


def _build_delta_row(ep_name, sites, batch_results, *, funs_binding=None):
    clean_sites = [{k: v for k, v in s.items() if k != "amount_term"} for s in sites]
    status = "open"
    proof = "open"
    lean_checks = []
    if batch_results:
        changes = sorted({s["change"] for s in clean_sites})
        ok_all = True
        for ch in changes:
            res = batch_results.get(("delta", ep_name, ch))
            if res is None:
                ok_all = False
                continue
            ok, axioms, _ = res
            lean_checks.append(dict(change=ch, ok=ok, axioms=axioms))
            if not ok:
                ok_all = False
        if ok_all and lean_checks and _funs_binding_ok(funs_binding):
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


def _build_transfer_row(ep_name, sites, xfer_res=None):
    clean_sites = [{k: v for k, v in s.items() if k != "amount_term"} for s in sites]
    deps = dict(endpoint=ep_name, observations_sha256=fingerprint(clean_sites))
    status = "open"
    proof = "open"
    lean_checks = []
    funs_binding = None
    if isinstance(xfer_res, dict) and xfer_res.get("axioms_ok"):
        status = "proved"
        proof = "lean"
        lean_checks = [dict(
            method="token_transfer_abort_and_sac",
            theorem=xfer_res.get("theorem"),
            ok=True,
            axioms=xfer_res.get("axioms") or [],
        )]
        funs_binding = xfer_res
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
        status=status,
        proof=proof,
    )
    if lean_checks:
        row["lean_checks"] = lean_checks
    if funs_binding is not None:
        row["funs_binding"] = funs_binding
    row["sha256"] = fingerprint(row)
    return row
