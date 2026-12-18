"""Uniform entrypoint argument validation and authorization-order pass.

Consumes `srbl-llbc-effects-v2` endpoint records (and legacy `v1` records),
audits every ABI parameter before `first_effect_pc` (pre-auth vs post-auth
pre-effect vs post-effect late vs missing), verifies execution-order Lean
theorems directly over `Funs.lean` via `aeneas_module.py`, and confirms
refutations natively via `witness_replay.py` without modifying any workspace
files.
"""
from __future__ import annotations

from pathlib import Path
import re
import subprocess

from . import aeneas_module, funs_claims, witness_replay
from .evidence import fingerprint
from .execution import CheckError, require

FORMAT = "srbl-arg-validation-v1"
DRAFT_BRIDGE_OLEAN = Path(".lake/build/lib/lean/SorobanLeanAeneas/DraftBridge.olean")

_SIGNED_TYPES = frozenset({"i32", "i64", "i128", "i256"})
_UNSIGNED_TYPES = frozenset({"u32", "u64", "u128", "u256"})
_INT_TYPES = _SIGNED_TYPES | _UNSIGNED_TYPES

_DIVISOR_HINTS = ("denom", "divisor", "scale", "precision")
_BPS_HINTS = ("bps", "fee", "slippage", "ratio", "pct", "percent", "cap", "limit", "max_")
_AMOUNT_HINTS = ("amount", "amt", "qty", "quantity", "delta", "deposit", "withdraw", "borrow", "repay", "Collateral", "liquidity", "value", "shares", "assets")

_POSITIVE_BOUND_OPS = frozenset({"gt", "ge", "lt", "le", "ne", "eq"})


def _abi_type_str(abi_type):
    if isinstance(abi_type, str):
        return abi_type
    if isinstance(abi_type, dict) and len(abi_type) == 1:
        k, v = next(iter(abi_type.items()))
        if k == "vec":
            return f"Vec<{_abi_type_str((v or {}).get('element_type', 'unknown'))}>"
        if k == "option":
            return f"Option<{_abi_type_str((v or {}).get('value_type', 'unknown'))}>"
        if k == "map":
            return f"Map<{_abi_type_str((v or {}).get('key_type', 'k'))},{_abi_type_str((v or {}).get('value_type', 'v'))}>"
        if k == "bytes_n":
            return f"BytesN<{(v or {}).get('n', 32)}>"
        if k == "udt":
            return str((v or {}).get("name", "udt"))
        if k == "tuple":
            sub = ",".join(_abi_type_str(t) for t in (v or {}).get("value_types", []))
            return f"({sub})"
    return "unknown"


def _norm_base_type(abi_type):
    if isinstance(abi_type, str):
        low = abi_type.strip().lower()
        if low in _INT_TYPES or low in ("address", "bool", "symbol", "string", "bytes", "void"):
            return low
        return low
    if isinstance(abi_type, dict) and abi_type:
        return next(iter(abi_type))
    return "unknown"


def _term_uses_param(term, param):
    """AST traversal matching only `term.get('arg') == param` (never dict keys)."""
    if not param:
        return False
    if isinstance(term, dict):
        if term.get("arg") == param:
            return True
        return any(_term_uses_param(v, param) for v in term.values())
    if isinstance(term, (list, tuple)):
        return any(_term_uses_param(v, param) for v in term)
    return False


def _term_uses_self(term):
    if isinstance(term, dict):
        if term.get("current_contract") is True:
            return True
        return any(_term_uses_self(v) for v in term.values())
    if isinstance(term, (list, tuple)):
        return any(_term_uses_self(v) for v in term)
    return False


def _cond_mentions(cond, param):
    if not isinstance(cond, dict):
        return False
    return _term_uses_param(cond, param)


def _param_flow_entry(param, ep_rec):
    pf_root = ep_rec.get("param_flow") or {}
    if isinstance(pf_root.get("params"), dict) and param in pf_root["params"]:
        return pf_root["params"][param] or {}
    if isinstance(pf_root.get(param), dict):
        return pf_root[param]
    return {}


def _is_const_term(term):
    if isinstance(term, dict) and "const" in term:
        return isinstance(term["const"], int)
    return False


def _const_val(term):
    if isinstance(term, dict) and "const" in term and isinstance(term["const"], int):
        return term["const"]
    return None


def _term_mentions_arg(term, param):
    return _term_uses_param(term, param)


def _classify_cond_semantics(cond, param):
    """Classify comparator semantics in an IR condition for `param`.

    Returns list of `(kind, peer_or_none, bound_info_or_none)`.
    """
    if not isinstance(cond, dict):
        return []
    inner = cond.get("term", cond)
    if not isinstance(inner, dict):
        return []
    # Check inverted branch conditions: `equals: 0` or `equals: False` flips op
    negated = cond.get("equals") in (0, False)
    inv_map = {"gt": "le", "ge": "lt", "lt": "ge", "le": "gt", "eq": "ne", "ne": "eq"}
    op = inner.get("op")
    args = inner.get("args") or []
    # Check `call` comparisons like `PartialEq::ne(&a, &b)` / `PartialEq::eq(&a, &b)`
    call_name = inner.get("call")
    call_args = inner.get("args") or []
    if isinstance(call_name, str) and len(call_args) == 2 and (call_name.endswith("::ne") or call_name.endswith("::eq")):
        is_ne = call_name.endswith("::ne")
        if negated:
            is_ne = not is_ne
        a0, a1 = call_args[0], call_args[1]
        a0_arg = a0.get("arg") if isinstance(a0, dict) else None
        a1_arg = a1.get("arg") if isinstance(a1, dict) else None
        if is_ne and a0_arg and a1_arg and a0_arg != a1_arg:
            if a0_arg == param:
                return [("alias_neq", a1_arg, None)]
            if a1_arg == param:
                return [("alias_neq", a0_arg, None)]
        if is_ne and (a0_arg == param or a1_arg == param):
            return [("nonzero", None, None)]
    if isinstance(call_name, str) and "try_into" in call_name and _term_uses_param(call_args, param):
        return [("try_into", None, None)]
    if op in inv_map and len(args) == 2:
        if negated:
            op = inv_map[op]
        lhs, rhs = args[0], args[1]
        lhs_is_p = isinstance(lhs, dict) and lhs.get("arg") == param
        rhs_is_p = isinstance(rhs, dict) and rhs.get("arg") == param
        out = []
        if lhs_is_p and isinstance(rhs, dict) and "arg" in rhs and rhs["arg"] != param:
            if op == "ne":
                out.append(("alias_neq", rhs["arg"], None))
        elif rhs_is_p and isinstance(lhs, dict) and "arg" in lhs and lhs["arg"] != param:
            if op == "ne":
                out.append(("alias_neq", lhs["arg"], None))
        if lhs_is_p and _is_const_term(rhs):
            c = _const_val(rhs)
            if op == "gt" and c is not None and c >= 0:
                out.append(("gt_zero", None, None))
                out.append(("nonzero", None, None))
            elif op == "ge" and c is not None and c >= 0:
                out.append(("gt_zero" if c > 0 else "ge_zero", None, None))
                if c > 0:
                    out.append(("nonzero", None, None))
            elif op in ("lt", "le"):
                out.append(("upper_bound", None, c))
            elif op == "ne" and c == 0:
                out.append(("nonzero", None, None))
        elif rhs_is_p and _is_const_term(lhs):
            c = _const_val(lhs)
            if op == "lt" and c is not None and c >= 0:
                out.append(("gt_zero", None, None))
                out.append(("nonzero", None, None))
            elif op == "le" and c is not None and c >= 0:
                out.append(("gt_zero" if c > 0 else "ge_zero", None, None))
                if c > 0:
                    out.append(("nonzero", None, None))
            elif op in ("gt", "ge"):
                out.append(("upper_bound", None, c))
            elif op == "ne" and c == 0:
                out.append(("nonzero", None, None))
        if not out and (_term_mentions_arg(lhs, param) or _term_mentions_arg(rhs, param)):
            # Non-constant relational check such as `held >= amount` is not a sign/upper-constant bound
            out.append(("rel_guard", None, None))
        return out
    return []


def _extract_checks_for_param(param, ep_rec):
    checks = []
    pf = _param_flow_entry(param, ep_rec)
    for ch in pf.get("checks") or []:
        checks.append(dict(kind=ch.get("kind", "guard"), pc=ch.get("pc"), source=ch.get("source", "llbc")))
    for g in pf.get("guards") or []:
        cond = g.get("condition") or {}
        pc = g.get("pc")
        sem = _classify_cond_semantics(cond, param)
        for kind, peer, bconst in sem:
            entry = dict(kind=kind, pc=pc, source="llbc_guard")
            if peer is not None:
                entry["peer"] = peer
            if bconst is not None:
                entry["bound_const"] = bconst
            checks.append(entry)
    for ap in ep_rec.get("asserts_panics") or []:
        ap_kind = ap.get("kind", "assert")
        if ap_kind == "checked_op":
            # Arithmetic overflow checks (e.g. `x + 1`) are NOT argument validation guards.
            continue
        cond_ir = ap.get("condition_ir")
        if isinstance(cond_ir, dict):
            for kind, peer, bconst in _classify_cond_semantics(cond_ir, param):
                entry = dict(kind=kind, pc=ap.get("pc"), source="asserts_panics")
                if peer is not None:
                    entry["peer"] = peer
                if bconst is not None:
                    entry["bound_const"] = bconst
                checks.append(entry)
    for path in ep_rec.get("paths") or []:
        if path.get("outcome", "ok") != "ok":
            continue
        for c in path.get("conditions") or []:
            if _cond_mentions(c, param):
                sem = _classify_cond_semantics(c, param)
                for kind, peer, bconst in sem:
                    entry = dict(kind=kind, pc=c.get("pc") if isinstance(c, dict) else None, source="path_condition")
                    if peer is not None:
                        entry["peer"] = peer
                    if bconst is not None:
                        entry["bound_const"] = bconst
                    checks.append(entry)
    # Drop pc=None duplicates (from path_condition) when a check with an integer PC already exists
    pc_keys = {(c.get("kind"), c.get("peer")) for c in checks if isinstance(c.get("pc"), int)}
    dedup = []
    seen = set()
    for c in checks:
        kp = (c.get("kind"), c.get("peer"))
        if c.get("pc") is None and kp in pc_keys:
            continue
        key = (c.get("kind"), c.get("pc"), c.get("peer"))
        if key not in seen:
            seen.add(key)
            dedup.append(c)
    dedup.sort(key=lambda c: (10**9 if c.get("pc") is None else int(c["pc"]), c["kind"]))
    return dedup


def _extract_uses_for_param(param, ep_rec):
    uses = []
    pf = _param_flow_entry(param, ep_rec)
    for u in pf.get("uses") or []:
        uses.append(dict(kind=u.get("kind", "use"), pc=u.get("pc"), detail=u.get("detail", ""), dst_ty=u.get("dst_ty")))
    for c in pf.get("casts") or []:
        uses.append(dict(kind="cast", pc=c.get("pc"), detail=str(c.get("dst_ty") or ""), dst_ty=c.get("dst_ty")))
    for d in pf.get("div_uses") or []:
        uses.append(dict(kind="div", pc=d.get("pc"), detail=str(d.get("op") or "div")))
    for x in pf.get("external_targets") or []:
        uses.append(dict(kind="external_call", pc=x.get("pc"), detail=str(x.get("function") or "")))
    for st in ep_rec.get("storages") or []:
        if _term_uses_param(st.get("key_expr"), param) or _term_uses_param(st.get("key"), param) or _term_uses_param(st.get("value"), param):
            uses.append(dict(kind=f"storage_{st.get('op') or st.get('access') or 'use'}", pc=st.get("pc"), detail=str(st.get("key") or st.get("key_expr") or "")))
    for xc in ep_rec.get("external_calls") or []:
        if _term_uses_param(xc.get("contract"), param) or _term_uses_param(xc.get("args"), param):
            uses.append(dict(kind="external_call", pc=xc.get("pc"), detail=str(xc.get("callee") or xc.get("function") or "")))
    for mo in ep_rec.get("math_ops") or []:
        mo_op = mo.get("op")
        if mo_op == "cast" and _term_uses_param(mo.get("args"), param):
            uses.append(dict(
                kind="cast",
                pc=mo.get("pc"),
                detail=str(mo_op),
                dst_ty=mo.get("scalar_ty"),
            ))
        elif mo_op in ("div", "rem"):
            m_args = mo.get("args") or []
            if len(m_args) >= 2 and _term_uses_param(m_args[-1], param):
                uses.append(dict(kind="div", pc=mo.get("pc"), detail=str(mo_op)))
            elif _term_uses_param(mo.get("args"), param):
                uses.append(dict(kind="math", pc=mo.get("pc"), detail=str(mo_op)))
        elif _term_uses_param(mo.get("args"), param):
            uses.append(dict(kind=mo.get("kind", "math"), pc=mo.get("pc"), detail=str(mo_op or "")))
    for rs in ep_rec.get("rounding_sites") or []:
        den_term = rs.get("denominator") if isinstance(rs.get("denominator"), dict) else (rs.get("args")[-1] if rs.get("args") else None)
        if _term_uses_param(den_term, param):
            uses.append(dict(kind="rounding", pc=rs.get("pc"), detail=str(rs.get("method", ""))))
    return uses


def _first_effect_pc(ep_rec):
    pf_pc = (ep_rec.get("param_flow") or {}).get("first_effect_pc")
    if isinstance(pf_pc, int):
        return pf_pc
    pcs = []
    for st in ep_rec.get("storages") or []:
        if (st.get("op") in ("set", "remove", "write") or st.get("access") in ("write", "remove")) and isinstance(st.get("pc"), int):
            pcs.append(st["pc"])
    for xc in ep_rec.get("external_calls") or []:
        if isinstance(xc.get("pc"), int):
            pcs.append(xc["pc"])
    for path in ep_rec.get("paths") or []:
        for eff in path.get("effects") or []:
            if eff.get("effect") in ("write", "token", "external") and isinstance(eff.get("pc"), int):
                pcs.append(eff["pc"])
    if pcs:
        return min(pcs)
    # Structural order fallback when IR lacks numeric PCs
    for path in ep_rec.get("paths") or []:
        for idx, eff in enumerate(path.get("effects") or []):
            if eff.get("effect") in ("write", "token", "external"):
                return idx + 1
    return None


def _first_auth_pc(ep_rec):
    pf_pc = (ep_rec.get("param_flow") or {}).get("first_auth_pc")
    if isinstance(pf_pc, int):
        return pf_pc
    pcs = [a["pc"] for a in (ep_rec.get("authorizations") or []) if isinstance(a.get("pc"), int)]
    return min(pcs) if pcs else None


def _classify_param(param, abi_type, ep_rec, checks, uses, first_eff_pc, first_auth_pc,
                    other_addresses=(), checked_peers=None):
    """Determine (finding_class, guard_order, missing_checks, witness_args)."""
    base = _norm_base_type(abi_type)
    low_name = param.lower()
    use_kinds = {u["kind"] for u in uses}
    has_math = any(k in use_kinds for k in ("div", "checked_div", "cast", "rounding", "math", "binary_op"))
    has_effect_use = any(k.startswith("storage_") or k in ("external_call", "token", "transfer") for k in use_kinds)
    if not has_effect_use and _param_flow_entry(param, ep_rec).get("writes"):
        has_effect_use = True
    pre_checks = [
        c for c in checks
        if first_eff_pc is None or (isinstance(c.get("pc"), int) and c["pc"] < first_eff_pc)
    ]
    late_checks = [
        c for c in checks
        if first_eff_pc is not None and isinstance(c.get("pc"), int) and c["pc"] >= first_eff_pc
    ]
    pre_check_kinds = {c["kind"] for c in pre_checks}
    check_pcs = [c["pc"] for c in checks if isinstance(c.get("pc"), int)]
    earliest_check_pc = min(check_pcs) if check_pcs else None

    auths = ep_rec.get("authorizations") or []
    authed_param = any(
        param in (a.get("args") or []) or param == a.get("target") or _term_uses_param(a.get("target_expr"), param)
        for a in auths
    )

    if late_checks:
        guard_order = "post_effect_late"
    elif pre_checks:
        if first_auth_pc is not None and earliest_check_pc is not None and earliest_check_pc < first_auth_pc:
            guard_order = "pre_auth"
        else:
            guard_order = "post_auth_pre_effect"
    else:
        guard_order = "missing"

    findings = []

    def _default_witness():
        if base in _SIGNED_TYPES:
            return {param: "-50"}
        if base in _UNSIGNED_TYPES:
            return {param: "0"}
        if base == "address":
            if other_addresses:
                w = {param: {"alias": "shared"}}
                for peer in other_addresses:
                    w[peer] = {"alias": "shared"}
                return w
            return {param: {"contract": True}}
        if base == "vec":
            return {param: []}
        if base == "map":
            return {param: []}
        if base == "bytes":
            return {param: []}
        if base == "bytes_n":
            n = (abi_type.get("bytes_n") or {}).get("n", 32) if isinstance(abi_type, dict) else 32
            return {param: [0] * n}
        if base == "bool":
            return {param: False}
        if base == "option":
            return {param: None}
        return {param: 0}

    # Check if late validation occurred on ANY parameter check
    if guard_order == "post_effect_late":
        findings.append((
            "late_validation_after_effect",
            guard_order,
            [f"validate_{param}_before_first_effect"],
            _default_witness(),
        ))
        return findings

    is_amount_like = any(h in low_name for h in _AMOUNT_HINTS)
    is_bps_like = any(h in low_name for h in _BPS_HINTS)
    if base in _SIGNED_TYPES and (has_effect_use or has_math or is_amount_like):
        # `rel_guard` (e.g. `held >= amount`) does NOT prove `amount > 0` or `amount >= 0`!
        has_lower = bool(pre_check_kinds & {"gt_zero", "ge_zero", "positive", "guard", "oz_guard"})
        if not has_lower:
            findings.append((
                "unvalidated_negative_or_zero_signed_amount",
                "missing",
                [f"{param}_gt_or_ge_zero"],
                {param: "-50"},
            ))
    elif base in _UNSIGNED_TYPES and (is_amount_like or (has_effect_use and not is_bps_like and "index" not in low_name and "id" not in low_name)):
        has_pos = bool(pre_check_kinds & {"gt_zero", "nonzero", "positive", "guard", "oz_guard"})
        if not has_pos:
            findings.append((
                "unvalidated_nonpositive_amount",
                "missing",
                [f"{param}_gt_zero"],
                {param: "0"},
            ))

    if base in _INT_TYPES and (any(k in use_kinds for k in ("div", "checked_div", "rounding"))
                               or any(h in low_name for h in _DIVISOR_HINTS)):
        has_nonzero = bool(pre_check_kinds & {"nonzero", "gt_zero", "guard"})
        if not has_nonzero:
            findings.append((
                "zero_divisor_or_denominator",
                "missing",
                [f"{param}_nonzero"],
                {param: "0"},
            ))

    if base in _INT_TYPES and is_bps_like:
        has_upper = bool(pre_check_kinds & {"upper_bound", "le_max", "lt_max", "guard"})
        if not has_upper:
            findings.append((
                "unbounded_bps_fee_slippage_window",
                "missing",
                [f"{param}_within_bps_or_window_bound"],
                {param: "100000"},
            ))

    if base in _INT_TYPES and any(k == "cast" for k in use_kinds):
        has_cast_bound = bool(pre_check_kinds & {"upper_bound", "le_max", "lt_max", "try_into", "guard"})
        if not has_cast_bound:
            cast_uses = [u for u in uses if u.get("kind") == "cast" and u.get("dst_ty")]
            if cast_uses:
                dst = str(cast_uses[0]["dst_ty"]).lower()
                witness_val = {
                    "u32": str(2**32 + 1),
                    "i32": str(2**31 + 1),
                    "u64": str(2**64 + 1),
                    "i64": str(2**63 + 1),
                }.get(dst, str(2**32 + 1))
                findings.append((
                    "lossy_narrowing_cast",
                    "missing",
                    [f"{param}_within_{dst}_range"],
                    {param: witness_val},
                ))
            else:
                findings.append((
                    "unchecked_lossy_cast_or_overflow",
                    "missing",
                    [f"{param}_within_target_cast_range"],
                    {param: "-1" if base in _SIGNED_TYPES else str(2**64 - 1)},
                ))

    ep_short_hint = str((ep_rec.get("root") or {}).get("llbc_path") or ep_rec.get("endpoint") or "").split("::")[-1]
    pre_checked_peers = {c["peer"] for c in pre_checks if c.get("kind") == "alias_neq" and c.get("peer")}
    if base == "address" and other_addresses and not authed_param and ep_short_hint != "__constructor":
        for peer in other_addresses:
            if peer not in pre_checked_peers and param < peer:
                findings.append((
                    "aliased_address_pair",
                    "missing",
                    [f"{param}_ne_{peer}"],
                    {param: {"alias": "shared"}, peer: {"alias": "shared"}},
                ))

    has_self_use = any(
        _term_uses_self(st.get("key_expr") or st.get("key") or st.get("value"))
        for st in (ep_rec.get("storages") or [])
    )
    if base == "address" and (has_effect_use or has_self_use or "admin" in low_name or "user" in low_name):
        if not authed_param and not pre_check_kinds and not any(fc == "aliased_address_pair" for fc, _, _, _ in findings):
            findings.append((
                "self_or_zero_or_unauthed_address",
                "missing",
                [f"{param}_auth_or_alias_check"],
                {param: {"contract": True}},
            ))

    if base in ("vec", "map", "bytes", "string") and not pre_check_kinds:
        findings.append((
            "empty_or_unbounded_collection",
            "missing",
            [f"{param}_nonempty_and_bounded"],
            {param: [] if base in ("vec", "map", "bytes") else ""},
        ))

    if base in ("udt", "option") and not pre_check_kinds and has_effect_use:
        findings.append((
            "invalid_enum_or_struct_invariant",
            "missing",
            [f"{param}_variant_and_field_checks"],
            _default_witness(),
        ))

    if not findings and (pre_checks or authed_param or not (has_effect_use or has_math)):
        eff_order = guard_order if pre_checks else ("post_auth_pre_effect" if authed_param else "pre_effect_no_sink")
        findings.append((
            "guarded_pre_effect",
            eff_order,
            [],
            None,
        ))
    elif not findings and not pre_checks:
        findings.append((
            "unvalidated_input_before_effect",
            "missing",
            [f"{param}_validation"],
            _default_witness(),
        ))

    return findings


def _has_extraction_blocker(ep_rec):
    st = ep_rec.get("status")
    if st is not None and st != "extracted":
        return True
    blocker_tokens = (
        "missing function body", "too many paths", "deadline exceeded",
        "unsupported", "loop_outer_jump", "loop_writes_storage", "loop_unsummarizable",
    )
    for iss in ep_rec.get("issues") or []:
        low = str(iss).lower()
        if any(tok in low for tok in blocker_tokens):
            return True
    return False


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


def _split_binders(prefix: str) -> list[tuple[str, list[str], str]]:
    """Parse Lean binder groups `(a b : T)` / `{a : T}` / `[a : T]` into `(delim, names, ty)`."""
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
            close_ch = { "(": ")", "{": "}", "[": "]" }[open_ch]
            depth = 1
            j = i + 1
            while j < n and depth > 0:
                if prefix[j] == open_ch:
                    depth += 1
                elif prefix[j] == close_ch:
                    depth -= 1
                j += 1
            inner = prefix[i + 1 : j - 1].strip()
            # Split `names : ty` at top-level `:`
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


def _qualify_crate_ns(expr: str, crate_ns: str, crate_types: set[str]) -> str:
    if not crate_ns or not crate_types:
        return expr
    # Replace longest identifiers first so `soroban_sdk.env.IntoVal` matches before shorter prefixes
    out = expr
    for ident in sorted(crate_types, key=len, reverse=True):
        if ident.startswith(f"{crate_ns}."):
            continue
        pat = re.compile(rf"(?<![A-Za-z0-9_.]){re.escape(ident)}(?![A-Za-z0-9_])")
        out = pat.sub(f"{crate_ns}.{ident}", out)
    return out


def _crate_defined_types(elab) -> set[str]:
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


def _parse_op_sig(op: dict, *, crate_ns: str = "", crate_types: set[str] | None = None) -> dict | None:
    """Parse an `elab.ops_for()` entry returning `Result ret_t`."""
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
    ret_expr = arrows[-1].strip()
    m_ret = re.match(r"^(?:Aeneas\.Std\.)?Result\s+(.+)$", ret_expr)
    if not m_ret:
        return None
    ret_t = m_ret.group(1).strip()
    if ret_t.startswith("(") and ret_t.endswith(")"):
        d = 0
        bal = True
        for i, ch in enumerate(ret_t):
            if ch == "(":
                d += 1
            elif ch == ")":
                d -= 1
                if d == 0 and i < len(ret_t) - 1:
                    bal = False
                    break
        if bal and d == 0:
            ret_t = ret_t[1:-1].strip()
    ct = crate_types or set()
    groups = _split_binders(prefix)
    implicit_type_vars: list[str] = []
    bind_parts: list[str] = []
    explicit_arg_names: list[str] = []
    for delim, names, ty in groups:
        q_ty = _qualify_crate_ns(ty, crate_ns, ct)
        if delim == "{":
            for nm in names:
                if ty == "Type" or ty.startswith("Type "):
                    implicit_type_vars.append(nm)
            bind_parts.append("{" + " ".join(names) + f" : {q_ty}" + "}")
        elif delim == "[":
            bind_parts.append("[" + " ".join(names) + f" : {q_ty}" + "]")
        else:
            explicit_arg_names.extend(names)
            bind_parts.append("(" + " ".join(names) + f" : {q_ty}" + ")")
    arrow_types = [_qualify_crate_ns(ty, crate_ns, ct) for ty in arrows[:-1]]
    arrow_binders = [f"(arg_{i} : {ty})" for i, ty in enumerate(arrow_types)]
    arrow_names = [f"arg_{i}" for i in range(len(arrow_types))]
    all_binders = " ".join(x for x in (*bind_parts, *arrow_binders) if x).strip()
    all_explicit = [*explicit_arg_names, *arrow_names]
    op_lhs = f"{op['name']} {' '.join(all_explicit)}".strip()
    q_ret = _qualify_crate_ns(ret_t, crate_ns, ct)
    return {
        "bind_parts": bind_parts,
        "arrow_binders": arrow_binders,
        "arrow_types": arrow_types,
        "arrow_names": arrow_names,
        "explicit_names": all_explicit,
        "implicit_type_vars": implicit_type_vars,
        "all_binders": all_binders,
        "op_lhs": op_lhs,
        "ret_t": q_ret,
    }


def _global_simp_consts(funs_index, elab) -> list[str]:
    consts: list[str] = []
    txt = getattr(elab, "prelude", "") or ""
    if not txt:
        funs_path = getattr(funs_index, "funs_path", None)
        if funs_path and Path(funs_path).is_file():
            txt = Path(funs_path).read_text(encoding="utf-8", errors="replace")
    if txt:
        for m in re.finditer(r"@\[global_simps[^\]]*\]\s+def\s+([A-Za-z_][A-Za-z0-9_.]*)\s*:", txt):
            name = m.group(1)
            fq = f"{elab.crate_ns}.{name}" if not name.startswith(f"{elab.crate_ns}.") else name
            if fq not in consts:
                consts.append(fq)
    return consts


def _build_guard_rejection_spec(param, checks, authed_param, fn_info, funs_index, elab):
    """Build `(stmt, tactic)` proving invalid/violating `param` is rejected by `Funs.lean`, or None."""
    lean_fn = fn_info["name"]
    params = fn_info.get("params") or []
    try:
        closure_defs = funs_index.call_closure(lean_fn)
    except funs_claims.ResolutionError:
        closure_defs = [lean_fn]
    closure_text = "\n".join(funs_index.decls[n].block for n in closure_defs if n in funs_index.decls)
    extra_consts = _global_simp_consts(funs_index, elab)
    helper_unfolds = "".join(
        f"try unfold {d} at hr\n"
        for d in [*closure_defs, *extra_consts]
        if d != lean_fn and ".Insts." not in d and ".Blanket" not in d
    )
    unfold_block = f"unfold {lean_fn} at hr\n{helper_unfolds}"
    sdk_binder = elab.binder_header()
    crate_types = _crate_defined_types(elab)

    p_entry = next(((p, ty) for p, ty in params if p == param), None)
    if p_entry is None:
        return None
    _, pty = p_entry
    other_binders = " ".join(f"({p} : {ty})" for p, ty in params if p and ty and p != param)

    massert_bind = (
        "have bind_eq : ∀ {α β : Type} {m : Aeneas.Std.Result α} {k : α → Aeneas.Std.Result β} {y : β}, "
        "(do let x ← m; k x) = Aeneas.Std.Result.ok y → ∃ x, m = Aeneas.Std.Result.ok x ∧ k x = Aeneas.Std.Result.ok y := "
        "fun {α β m} => by cases m <;> simp_all\n"
        "have massert_eq : ∀ {P : Prop} [Decidable P], Aeneas.Std.massert P = Aeneas.Std.Result.ok () → P := "
        "fun {P _} hm => by by_contra hnp; simp [Aeneas.Std.massert, hnp] at hm\n"
    )
    cmp_lemmas = (
        "have u_le : ∀ {ty} {x y : Aeneas.Std.UScalar ty}, x ≤ y → x.val ≤ y.val := fun h => h\n"
        "have u_lt : ∀ {ty} {x y : Aeneas.Std.UScalar ty}, x < y → x.val < y.val := fun h => h\n"
        "have i_le : ∀ {ty} {x y : Aeneas.Std.IScalar ty}, x ≤ y → x.val ≤ y.val := fun h => h\n"
        "have i_lt : ∀ {ty} {x y : Aeneas.Std.IScalar ty}, x < y → x.val < y.val := fun h => h\n"
        "have u_not_le : ∀ {ty} {x y : Aeneas.Std.UScalar ty}, ¬ (x ≤ y) → y.val < x.val := Nat.lt_of_not_le\n"
        "have u_not_lt : ∀ {ty} {x y : Aeneas.Std.UScalar ty}, ¬ (x < y) → y.val ≤ x.val := Nat.le_of_not_lt\n"
        "have i_not_le : ∀ {ty} {x y : Aeneas.Std.IScalar ty}, ¬ (x ≤ y) → y.val < x.val := fun {_ x y} h => by have h' : ¬ (x.val ≤ y.val) := h; omega\n"
        "have i_not_lt : ∀ {ty} {x y : Aeneas.Std.IScalar ty}, ¬ (x < y) → y.val ≤ x.val := fun {_ x y} h => by have h' : ¬ (x.val < y.val) := h; omega\n"
    )
    sfx = pty.split(".")[-1].lower() if "." in pty else "u128"
    if sfx not in ("u32", "i32", "u64", "i64", "u128", "i128", "usize", "isize"):
        sfx = "u128"

    check_map = {c.get("kind"): c for c in checks}
    call_lhs = f"{lean_fn} {' '.join(p for p, _ in params if p)}".strip()

    if "gt_zero" in check_map or "ge_zero" in check_map or "nonzero" in check_map or "upper_bound" in check_map:
        lit_decls = [f"have _hc0 : (0#{sfx}).val = 0 := by decide", f"have _hc1 : (1#{sfx}).val = 1 := by decide"]
        if "upper_bound" in check_map:
            bound = check_map["upper_bound"].get("bound_const")
            c_val = bound if isinstance(bound, int) else 1000
            viol_binder = f"({param} : {pty}) (hviol : {c_val} < ({param}.val : Int))"
            lit_decls.extend([
                f"have _hcb : ({c_val}#{sfx}).val = {c_val} := by decide",
                f"have _hcb1 : ({c_val + 1}#{sfx}).val = {c_val + 1} := by decide",
            ])
        elif "gt_zero" in check_map:
            viol_binder = f"({param} : {pty}) (hviol : ({param}.val : Int) ≤ 0)"
        elif "ge_zero" in check_map:
            viol_binder = f"({param} : {pty}) (hviol : ({param}.val : Int) < 0)"
        else:
            viol_binder = f"({param} : {pty}) (hviol : ({param}.val : Int) = 0)"
        lit_block = "\n".join(lit_decls) + "\n"
        hc_names = "_hc0, _hc1" + (", _hcb, _hcb1" if "upper_bound" in check_map else "")
        discharge_hm = (
            "(first | replace hm := u_le hm | replace hm := u_lt hm | replace hm := i_le hm | replace hm := i_lt hm "
            "| replace hm := u_not_le hm | replace hm := u_not_lt hm | replace hm := i_not_le hm | replace hm := i_not_lt hm | skip); "
            f"try simp only [{hc_names}] at hm; "
            "omega"
        )
        massert_loop = (
            massert_bind
            + cmp_lemmas
            + lit_block
            + unfold_block
            + "repeat (\n"
            + "  first\n"
            + f"  | (split at hr <;> (first | simp at hr | (rename_i hm; {discharge_hm})))\n"
            + f"  | (have hm := massert_eq hr; {discharge_hm})\n"
            + "  | (obtain ⟨_, hstep, hr⟩ := bind_eq hr;\n"
            + f"     try (have hm := massert_eq hstep; {discharge_hm})))\n"
        )
        all_binders = " ".join(x for x in (sdk_binder, other_binders, viol_binder) if x)
        stmt = f"∀ {all_binders}, ¬ ∃ r, {call_lhs} = Aeneas.Std.Result.ok r"
        tactic = f"intros\nintro ⟨r, hr⟩\n{massert_loop}"
        return stmt, tactic

    if "alias_neq" in check_map:
        peer = check_map["alias_neq"].get("peer")
        ne_ops = [
            op for op in elab.ops_for()
            if (op["name"].endswith(".ne") or op["name"].endswith(".eq")) and op["name"] in closure_text
        ]
        if peer and ne_ops and any(p == peer for p, _ in params):
            ne_ops.sort(key=lambda o: (0 if o["name"].endswith(".ne") else 1))
            op = ne_ops[0]
            parsed = _parse_op_sig(op, crate_ns=elab.crate_ns, crate_types=crate_types)
            if parsed is not None:
                is_eq = op["name"].endswith(".eq")
                arrows = parsed["arrow_types"]
                if len(arrows) >= 2:
                    val_ty = arrows[-1]
                    extra_arrow_b = [f"(arg_{i} : {ty})" for i, ty in enumerate(arrows[:-2])]
                    extra_arrow_n = [f"arg_{i}" for i in range(len(arrows) - 2)]
                    # Extract explicit non-arrow args if any
                    non_arrow_explicit = [n for n in parsed["explicit_names"] if not n.startswith("arg_")]
                    all_b = " ".join(x for x in (*parsed["bind_parts"], *extra_arrow_b, f"(x_eq : {val_ty})") if x)
                    refl_lhs = f"{op['name']} {' '.join([*non_arrow_explicit, *extra_arrow_n, 'x_eq', 'x_eq'])}".strip()
                    rhs_res = "Aeneas.Std.Result.ok true" if is_eq else "Aeneas.Std.Result.ok false"
                    hyp = f"(hrefl : ∀ {all_b}, {refl_lhs} = {rhs_res})" if all_b else f"(hrefl : {refl_lhs} = {rhs_res})"
                else:
                    rhs_res = "Aeneas.Std.Result.ok true" if is_eq else "Aeneas.Std.Result.ok false"
                    hyp = f"(hrefl : ∀ {parsed['all_binders']}, {parsed['op_lhs']} = {rhs_res})" if parsed["all_binders"] else f"(hrefl : {parsed['op_lhs']} = {rhs_res})"
                binders_no_peer = " ".join(f"({p} : {ty})" for p, ty in params if p and ty and p != peer)
                args_aliased = " ".join((param if p == peer else p) for p, _ in params if p)
                aliased_lhs = f"{lean_fn} {args_aliased}".strip()
                all_binders = " ".join(x for x in (sdk_binder, binders_no_peer, hyp) if x)
                stmt = f"∀ {all_binders}, ¬ ∃ r, {aliased_lhs} = Aeneas.Std.Result.ok r"
                inst_unfold = f"{elab.crate_ns}.soroban_sdk.address.Address.Insts.CoreCmpPartialEqAddress"
                tactic = (
                    "intros\nrename_i h_refl\nintro ⟨r, hr⟩\n"
                    + massert_bind
                    + unfold_block
                    + f"try simp only [core.cmp.PartialEq.ne.trait_default, {inst_unfold}] at hr\n"
                    + f"try (try unfold core.cmp.PartialEq.ne.default at hr; rw [h_refl] at hr; simp at hr)\n"
                    + "repeat (\n"
                    + "  first\n"
                    + "  | (simp at hr; done)\n"
                    + "  | (have hm := massert_eq hr; simp at hm; done)\n"
                    + "  | (obtain ⟨b, hstep, hr⟩ := bind_eq hr;\n"
                    + "     try (try unfold core.cmp.PartialEq.ne.default at hstep; rw [h_refl] at hstep; simp at hstep; first | contradiction | (subst hstep; first | (have hm := massert_eq hr; simp at hm; done) | (obtain ⟨_, hm, _⟩ := bind_eq hr; have hc := massert_eq hm; simp at hc; done)); done)))\n"
                    + "try (have hm := massert_eq hr; simp at hm; done)"
                )
                return stmt, tactic

    if authed_param:
        auth_ops = [op for op in elab.ops_for() if "require_auth" in op["name"] and op["name"] in closure_text]
        if auth_ops:
            auth_ops.sort(key=lambda o: (0 if "Address.require_auth" in o["name"] else 1))
            op = auth_ops[0]
            parsed = _parse_op_sig(op, crate_ns=elab.crate_ns, crate_types=crate_types)
            if parsed is not None:
                op_bind = parsed["all_binders"]
                op_lhs = parsed["op_lhs"]
                hyp = f"(hauth_fail : ∀ {op_bind}, {op_lhs} = Aeneas.Std.Result.fail .panic)" if op_bind else f"(hauth_fail : {op_lhs} = Aeneas.Std.Result.fail .panic)"
                all_binders = " ".join(x for x in (sdk_binder, other_binders, f"({param} : {pty})", hyp) if x)
                stmt = f"∀ {all_binders}, ¬ ∃ r, {call_lhs} = Aeneas.Std.Result.ok r"
                tactic = (
                    "intros\nrename_i h_auth\nintro ⟨r, hr⟩\n"
                    + massert_bind
                    + unfold_block
                    + "repeat (\n"
                    + "  first\n"
                    + "  | (rw [h_auth] at hr; simp at hr)\n"
                    + "  | (obtain ⟨_, hstep, hr⟩ := bind_eq hr;\n"
                    + "     try (rw [h_auth] at hstep; simp at hstep)))\n"
                    + "try (rw [h_auth] at hr; simp at hr)"
                )
                return stmt, tactic

    return None


def _lean_scalar_lit(raw_val: str, pty: str) -> str:
    sfx = pty.split(".")[-1].lower()
    if str(raw_val).startswith("-"):
        return f"(Aeneas.Std.IScalar.ofIntCore ({raw_val}) (by decide) : {pty})"
    return f"({raw_val}#{sfx})"


def _subst_type_var(expr: str, var: str, concrete: str) -> str:
    rep = f"({concrete})" if (" " in concrete and not (concrete.startswith("(") and concrete.endswith(")"))) else concrete
    return re.sub(rf"(?<![A-Za-z0-9_.]){re.escape(var)}(?![A-Za-z0-9_])", rep, expr)


def _build_refutation_reachability_spec(param, ep_rec, fn_info, funs_index, elab, witness_args):
    """Build `(stmt, tactic)` proving `witness_args` reaches past early guards in `Funs.lean`."""
    lean_fn = fn_info["name"]
    params = fn_info.get("params") or []
    try:
        closure_defs = funs_index.call_closure(lean_fn)
    except funs_claims.ResolutionError:
        closure_defs = [lean_fn]
    sdk_binder = elab.binder_header()
    crate_types = _crate_defined_types(elab)

    p_entry = next(((p, ty) for p, ty in params if p == param), None)
    if p_entry is None:
        return None
    _, pty = p_entry
    is_alias_case = isinstance(witness_args, dict) and isinstance(witness_args.get(param), dict) and "alias" in witness_args[param]
    scalar_types = {
        "Std.I128", "Std.U128", "Std.I64", "Std.U64", "Std.U32", "Std.I32",
        "Aeneas.Std.I128", "Aeneas.Std.U128", "Aeneas.Std.I64", "Aeneas.Std.U64",
        "Aeneas.Std.U32", "Aeneas.Std.I32",
    }
    if not (is_alias_case or pty in scalar_types):
        return None

    # Substitute concrete scalar witness literals directly into `arg_str` for clean scalar reduction
    alias_peers = [k for k, v in (witness_args or {}).items() if k != param and isinstance(v, dict) and "alias" in v] if is_alias_case else []
    if is_alias_case and not alias_peers:
        return None

    concrete_args: dict[str, str] = {}
    if not is_alias_case:
        raw_w = str((witness_args or {}).get(param, "0"))
        concrete_args[param] = _lean_scalar_lit(raw_w, pty)
    for k, ty in params:
        if k != param and isinstance(witness_args, dict) and k in witness_args and not isinstance(witness_args[k], dict) and ty in scalar_types:
            concrete_args[k] = _lean_scalar_lit(str(witness_args[k]), ty)

    kept_binders: list[tuple[str, str]] = []
    call_arg_exprs: list[str] = []
    for p, ty in params:
        if not p:
            continue
        if p in alias_peers:
            call_arg_exprs.append(param)
        elif p in concrete_args:
            call_arg_exprs.append(concrete_args[p])
        else:
            kept_binders.append((p, ty))
            call_arg_exprs.append(p)

    other_binders = " ".join(f"({p} : {ty})" for p, ty in kept_binders)
    arg_str = " ".join(call_arg_exprs)

    non_inst_defs = [
        d for d in closure_defs
        if d in funs_index.decls and ".Insts." not in d and ".Blanket" not in d and not d.endswith("SDK")
    ]
    if not non_inst_defs and lean_fn in funs_index.decls:
        non_inst_defs = [lean_fn]
    ops = elab.ops_for()
    closure_text = "\n".join(funs_index.decls[n].block for n in non_inst_defs if n in funs_index.decls)

    # Detect concrete value types needed for polymorphic storage/map getters
    needed_v_types: list[tuple[str, str, str | None]] = []
    if "Std.U32" in closure_text or "U32.Insts." in closure_text:
        needed_v_types.append(("u32", "Std.U32", "(0#u32)"))
    if "Std.U64" in closure_text or "U64.Insts." in closure_text:
        needed_v_types.append(("u64", "Std.U64", "(0#u64)"))
    if "Std.I64" in closure_text or "I64.Insts." in closure_text:
        needed_v_types.append(("i64", "Std.I64", "(0#i64)"))
    if "Std.U128" in closure_text or "U128.Insts." in closure_text:
        needed_v_types.append(("u128", "Std.U128", "(1000#u128)"))
    if "Std.I128" in closure_text or "I128.Insts." in closure_text:
        needed_v_types.append(("i128", "Std.I128", "(1000#i128)"))
    if "soroban_sdk.address.Address" in closure_text:
        needed_v_types.append(("addr", "soroban_sdk.address.Address", None))
    if "soroban_sdk.map.Map" in closure_text:
        needed_v_types.append(("map_addr_i128", "soroban_sdk.map.Map soroban_sdk.address.Address Std.I128", None))
    if not needed_v_types:
        needed_v_types.append(("addr", "soroban_sdk.address.Address", None))

    ok_hyps: list[str] = []
    extra_witnesses: list[str] = []
    witness_names: list[str] = []
    hyp_names: list[str] = []

    for idx_op, op in enumerate(ops):
        if op["name"] not in closure_text:
            continue
        parsed = _parse_op_sig(op, crate_ns=elab.crate_ns, crate_types=crate_types)
        if parsed is None:
            continue
        ret_t = parsed["ret_t"]
        implicits = parsed["implicit_type_vars"]
        # Map.set returns its Map argument directly (no fresh witness needed)
        if op["name"].endswith(".set") and ret_t.startswith("soroban_sdk.map.Map ") and parsed["arrow_names"]:
            val_rhs = parsed["arrow_names"][0]
            hyp_name = f"hok_{idx_op}"
            ok_hyps.append(f"({hyp_name} : ∀ {parsed['all_binders']}, {parsed['op_lhs']} = Aeneas.Std.Result.ok {val_rhs})")
            hyp_names.append(hyp_name)
            continue
        if ret_t == "Unit":
            val_rhs = "()"
        elif ret_t in ("Bool", "_root_.Bool"):
            val_rhs = "false"
        elif ret_t in scalar_types:
            val_rhs = f"(1000#{ret_t.split('.')[-1].lower()})"
        elif ret_t.startswith("Option "):
            inner_opt = ret_t[len("Option "):].strip()
            if inner_opt in scalar_types:
                val_rhs = f"(some (1000#{inner_opt.split('.')[-1].lower()}))"
            elif inner_opt in implicits:
                # Specialize polymorphic Option getter per concrete value type in `closure_text`
                for tag, v_ty, v_lit in needed_v_types:
                    spec_binders = [
                        _subst_type_var(bp, inner_opt, v_ty)
                        for bp in parsed["bind_parts"]
                        if not bp.startswith("{" + inner_opt + " ") and f"{{{inner_opt} :" not in bp
                    ]
                    spec_arrows = [_subst_type_var(ab, inner_opt, v_ty) for ab in parsed["arrow_binders"]]
                    all_b = " ".join(x for x in (*spec_binders, *spec_arrows) if x).strip()
                    if v_lit is not None:
                        rhs = f"(some {v_lit})"
                    else:
                        wn = f"w_op_{idx_op}_{tag}"
                        extra_witnesses.append(f"({wn} : {v_ty})")
                        witness_names.append(wn)
                        rhs = f"(some {wn})"
                    hn = f"hok_{idx_op}_{tag}"
                    ok_hyps.append(f"({hn} : ∀ {all_b}, {parsed['op_lhs']} = Aeneas.Std.Result.ok {rhs})")
                    hyp_names.append(hn)
                continue
            elif inner_opt and not any(tv == inner_opt or re.search(rf"\b{re.escape(inner_opt)}\b", x) for tv in implicits for x in [inner_opt]):
                wn = f"w_op_{idx_op}"
                extra_witnesses.append(f"({wn} : {inner_opt})")
                witness_names.append(wn)
                val_rhs = f"(some {wn})"
            else:
                continue
        elif ret_t.startswith("core.result.Result "):
            rest = ret_t[len("core.result.Result "):].strip()
            ok_ty = rest.split()[0] if rest else ""
            if ok_ty and ok_ty not in implicits and "(" not in ok_ty:
                wn = f"w_op_{idx_op}"
                extra_witnesses.append(f"({wn} : {ok_ty})")
                witness_names.append(wn)
                val_rhs = f"(core.result.Result.ok {wn})"
            elif not any(re.search(rf"\b{re.escape(tv)}\b", ret_t) for tv in implicits):
                wn = f"w_op_{idx_op}"
                extra_witnesses.append(f"({wn} : {ret_t})")
                witness_names.append(wn)
                val_rhs = wn
            else:
                continue
        elif ret_t and not any(re.search(rf"\b{re.escape(tv)}\b", ret_t) for tv in implicits):
            wn = f"w_op_{idx_op}"
            extra_witnesses.append(f"({wn} : {ret_t})")
            witness_names.append(wn)
            val_rhs = wn
        else:
            continue

        hyp_name = f"hok_{idx_op}"
        if parsed["all_binders"]:
            ok_hyps.append(f"({hyp_name} : ∀ {parsed['all_binders']}, {parsed['op_lhs']} = Aeneas.Std.Result.ok {val_rhs})")
        else:
            ok_hyps.append(f"({hyp_name} : {parsed['op_lhs']} = Aeneas.Std.Result.ok {val_rhs})")
        hyp_names.append(hyp_name)

    all_binders = " ".join(x for x in (sdk_binder, other_binders, *extra_witnesses, *ok_hyps) if x)
    call_lhs = f"{lean_fn} {arg_str}".strip()
    stmt = f"∀ {all_binders}, ∃ r, {call_lhs} = Aeneas.Std.Result.ok r"

    intro_names = ["h_sdk", *[p for p, _ in kept_binders], *witness_names, *hyp_names]
    extra_consts = _global_simp_consts(funs_index, elab)
    simp_list = ", ".join(["Aeneas.Std.lift", "bind_ok", *non_inst_defs, *extra_consts, *hyp_names,
                           "core.option.Option.unwrap", "core.option.Option.unwrap_or"])

    # Collect scalar literals in body + witness args for `omega`/`scalar_tac`
    lits: list[tuple[str, str]] = []
    seen_lits: set[tuple[str, str]] = set()
    for src in (closure_text, arg_str):
        for m in re.finditer(r"\b(\d+)#(i32|u32|i64|u64|i128|u128)\b", src):
            pair = (m.group(1), m.group(2))
            if pair not in seen_lits and len(lits) < 12:
                seen_lits.add(pair)
                lits.append(pair)
    lit_decls = "".join(f"have _lit_{i} : ({v}#{t}).val = {v} := by decide\n" for i, (v, t) in enumerate(lits))
    lit_names = [f"_lit_{i}" for i in range(len(lits))]
    simp_lits = (", " + ", ".join(lit_names)) if lit_names else ""

    step_lemmas = (
        "have bind_ok : ∀ {α β : Type} (x : α) (k : α → Aeneas.Std.Result β), "
        "(do let y ← Aeneas.Std.Result.ok x; k y) = k x := fun x k => Aeneas.Std.bind_tc_ok x k\n"
        "have spec_ok : ∀ {α : Type} {m : Aeneas.Std.Result α} {P : α → Prop}, "
        "(Aeneas.Std.WP.spec m P) → ∃ x, m = Aeneas.Std.Result.ok x ∧ P x := fun {α m} => by cases m <;> simp_all\n"
        "have hcast_u2i : (Aeneas.Std.UScalar.hcast .I128 0#u32).val = 0 := by decide\n"
        "have mul_step : ∀ {β : Type} {ty : Aeneas.Std.IScalarTy} {x y : Aeneas.Std.IScalar ty} {k : Aeneas.Std.IScalar ty → Aeneas.Std.Result β}, "
        "Aeneas.Std.IScalar.min ty ≤ x.val * y.val → x.val * y.val ≤ Aeneas.Std.IScalar.max ty → "
        "(∀ z, z.val = x.val * y.val → ∃ r, k z = Aeneas.Std.Result.ok r) → ∃ r, (do let z ← x * y; k z) = Aeneas.Std.Result.ok r := by\n"
        "  intro β ty x y k hmin hmax hk\n"
        "  obtain ⟨z, hz, hzv⟩ := spec_ok (Aeneas.Std.IScalar.mul_spec hmin hmax)\n"
        "  obtain ⟨r, hr⟩ := hk z hzv; exact ⟨r, by rw [hz]; simp [hr]⟩\n"
        "have div_step : ∀ {β : Type} {ty : Aeneas.Std.IScalarTy} {x y : Aeneas.Std.IScalar ty} {k : Aeneas.Std.IScalar ty → Aeneas.Std.Result β}, "
        "y.val ≠ 0 → ¬(x.val = Aeneas.Std.IScalar.min ty ∧ y.val = -1) → "
        "(∀ z, z.val = x.val.tdiv y.val → ∃ r, k z = Aeneas.Std.Result.ok r) → ∃ r, (do let z ← x / y; k z) = Aeneas.Std.Result.ok r := by\n"
        "  intro β ty x y k hnz hov hk\n"
        "  obtain ⟨z, hz, hzv⟩ := Aeneas.Std.IScalar.div_spec hnz hov\n"
        "  obtain ⟨r, hr⟩ := hk z hzv; exact ⟨r, by rw [hz]; simp [hr]⟩\n"
        "have sub_step : ∀ {β : Type} {ty : Aeneas.Std.IScalarTy} {x y : Aeneas.Std.IScalar ty} {k : Aeneas.Std.IScalar ty → Aeneas.Std.Result β}, "
        "Aeneas.Std.IScalar.min ty ≤ x.val - y.val → x.val - y.val ≤ Aeneas.Std.IScalar.max ty → "
        "(∀ z, z.val = x.val - y.val → ∃ r, k z = Aeneas.Std.Result.ok r) → ∃ r, (do let z ← x - y; k z) = Aeneas.Std.Result.ok r := by\n"
        "  intro β ty x y k hmin hmax hk\n"
        "  obtain ⟨z, hz, hzv⟩ := spec_ok (Aeneas.Std.IScalar.sub_spec hmin hmax)\n"
        "  obtain ⟨r, hr⟩ := hk z hzv; exact ⟨r, by rw [hz]; simp [hr]⟩\n"
        "have add_step : ∀ {β : Type} {ty : Aeneas.Std.IScalarTy} {x y : Aeneas.Std.IScalar ty} {k : Aeneas.Std.IScalar ty → Aeneas.Std.Result β}, "
        "Aeneas.Std.IScalar.min ty ≤ x.val + y.val → x.val + y.val ≤ Aeneas.Std.IScalar.max ty → "
        "(∀ z, z.val = x.val + y.val → ∃ r, k z = Aeneas.Std.Result.ok r) → ∃ r, (do let z ← x + y; k z) = Aeneas.Std.Result.ok r := by\n"
        "  intro β ty x y k hmin hmax hk\n"
        "  obtain ⟨z, hz, hzv⟩ := spec_ok (Aeneas.Std.IScalar.add_spec hmin hmax)\n"
        "  obtain ⟨r, hr⟩ := hk z hzv; exact ⟨r, by rw [hz]; simp [hr]⟩\n"
    )
    clear_hyps = ("try clear " + " ".join([*witness_names, *hyp_names]) + "\n") if (witness_names or hyp_names) else ""
    tactic = (
        f"intro {' '.join(intro_names)}\n"
        + step_lemmas
        + lit_decls
        + f"try simp only [{simp_list}]\n"
        + "try simp [Aeneas.Std.massert]\n"
        + clear_hyps
        + "repeat (\n"
        + "  first\n"
        + "  | exact ⟨_, rfl⟩\n"
        + "  | (split_ifs <;> first | (exfalso; scalar_tac) | (simp only [bind_ok]; try rfl))\n"
        + "  | (apply mul_step; { scalar_tac }; { scalar_tac }; intro _ hz; try (simp only [hcast_u2i" + simp_lits + "] at hz; simp_all only [Int.tdiv]; norm_num at hz))\n"
        + "  | (apply div_step; { scalar_tac }; { scalar_tac }; intro _ hz; try (simp only [hcast_u2i" + simp_lits + "] at hz; simp_all only [Int.tdiv]; norm_num [Int.tdiv] at hz))\n"
        + "  | (apply sub_step; { scalar_tac }; { scalar_tac }; intro _ hz; try (simp only [hcast_u2i" + simp_lits + "] at hz; simp_all only [Int.tdiv]; norm_num at hz))\n"
        + "  | (apply add_step; { scalar_tac }; { scalar_tac }; intro _ hz; try (simp only [hcast_u2i" + simp_lits + "] at hz; simp_all only [Int.tdiv]; norm_num at hz)))\n"
        + "all_goals try exact ⟨_, rfl⟩"
    )
    return stmt, tactic


def _lean_verify_param(ep_name, param, finding_class, guard_order, missing_checks, witness_args,
                       funs_index, elab, library, out_dir, *, ep_rec=None, checks=(), authed_param=False):
    """Run genuine Lean guard/refutation verification over `Funs.lean` via `aeneas_module.verify_theorem`.

    Fails closed to `(unverified_dict, None)` whenever `ep_rec` is incomplete,
    `Funs.lean` / `DraftBridge.olean` is unavailable, or the guard/refutation
    theorem cannot be genuinely proved over `Funs.lean`.
    """
    short_ep = ep_name.split("::")[-1]
    safe_param = re.sub(r"\W", "_", param)
    safe_cls = re.sub(r"\W", "_", finding_class)
    thm_name = f"srbl_argval_{short_ep}_{safe_param}_{safe_cls}"
    empty_info = {"name": thm_name, "statement": "", "statement_sha256": None, "axioms_ok": False, "axioms": []}

    if ep_rec is not None and _has_extraction_blocker(ep_rec):
        return empty_info, None
    if funs_index is None or elab is None or library is None or out_dir is None:
        return empty_info, None
    bridge = Path(library) / "aeneas-bridge"
    if not bridge.is_dir() or not (bridge / DRAFT_BRIDGE_OLEAN).is_file():
        return empty_info, None

    fn_info = funs_index.resolve_endpoint(ep_name)
    if fn_info is None:
        return empty_info, None
    lean_fn = fn_info["name"]

    if not missing_checks and guard_order in ("pre_auth", "post_auth_pre_effect", "pre_effect_no_sink"):
        mode = "guarded"
        spec = _build_guard_rejection_spec(param, checks, authed_param, fn_info, funs_index, elab)
    else:
        mode = "refutable"
        spec = _build_refutation_reachability_spec(param, ep_rec, fn_info, funs_index, elab, witness_args)

    if spec is None:
        return empty_info, None
    stmt, tactic = spec

    try:
        res = aeneas_module.verify_theorem(
            Path(library), Path(out_dir), elab, thm_name, stmt, tactic, local=True
        )
    except (CheckError, OSError, subprocess.TimeoutExpired, ValueError):
        return empty_info, None

    axioms_ok = bool(res.get("axioms_ok") or res.get("ok"))
    info = {
        "name": f"{elab.crate_ns}.{thm_name}",
        "lean_fn": lean_fn,
        "statement": stmt,
        "statement_sha256": res.get("statement_sha256") or fingerprint(stmt),
        "axioms_ok": axioms_ok,
        "axioms": res.get("axioms", []),
    }
    if not axioms_ok:
        return info, None
    if mode == "guarded":
        return info, "proved_guarded"
    if mode == "refutable":
        return info, "refuted_lean_only"
    return info, None


def _resolve_scan_module(scan, pkg_name, ep_short=None):
    """Find `EndpointScan` directory containing `Funs.lean` from `scan` report."""
    if not isinstance(scan, dict):
        return None
    pkg_row = (scan.get("packages") or {}).get(pkg_name) or {}
    for key in ("aeneas_dir", "funs_dir"):
        raw = pkg_row.get(key)
        if raw and (Path(raw) / "Funs.lean").is_file():
            return Path(raw)
    eps = pkg_row.get("endpoints") or []
    ordered = [e for e in eps if e.get("name") == ep_short] if ep_short else eps
    for mode in ("native", "shim"):
        for ep in ordered:
            for ev in ep.get("evidence") or []:
                if ev.get("mode") == mode and ev.get("artifact"):
                    mod_dir = Path(ev["artifact"]).parent
                    if (mod_dir / "Funs.lean").is_file():
                        return mod_dir
    return None


def audit_endpoint(endpoint_record, funs_index=None, elab=None, *, scan=None, package=None,
                   library=None, out_dir=None, cache=None, sources=None, check_lean=True,
                   replay_refutations=False):
    """Audit all ABI parameters of a single endpoint and emit `srbl-arg-validation-v1` records."""
    require(isinstance(endpoint_record, dict), "audit_endpoint requires an endpoint IR dictionary")
    root = endpoint_record.get("root") or {}
    ep_full = endpoint_record.get("endpoint") or root.get("llbc_path") or "unknown::endpoint"
    if "::" in ep_full:
        pkg_name, ep_short = ep_full.split("::", 1)[0], ep_full.split("::")[-1]
    else:
        pkg_name, ep_short = (package or "unknown"), ep_full
    if package:
        pkg_name = package

    # Normalize library root (`soroban-lean/`) if caller passed `SorobanLean/` or None
    if library is not None:
        lib_p = Path(library).resolve()
        library = lib_p.parent if lib_p.name == "SorobanLean" else lib_p
    if out_dir is None and cache is not None:
        out_dir = Path(cache) / "lean-argval"

    # Auto-resolve `FunsIndex` + `ElaboratedModule` from scan when not explicitly supplied.
    if (funs_index is None or elab is None) and scan is not None:
        mod_dir = _resolve_scan_module(scan, pkg_name, ep_short)
        if mod_dir is not None:
            if funs_index is None:
                funs_index = funs_claims.FunsIndex.from_directory(mod_dir)
            if elab is None:
                elab = aeneas_module.elaborate_single(
                    mod_dir, crate_ns=pkg_name.replace("-", "_"), imports=("SorobanLean.ProofAudit",)
                )

    # Obtain parameter names & ABI types cleanly from endpoint_record or scan.
    abi = None
    if scan is not None:
        pkg_row = (scan.get("packages") or {}).get(pkg_name, {})
        for row in pkg_row.get("endpoints") or []:
            if row.get("name") == ep_short:
                abi = row.get("abi")
                break
    abi_inputs = list((abi or {}).get("inputs") or endpoint_record.get("abi_inputs") or [])
    if not abi_inputs:
        pf_params = (endpoint_record.get("param_flow") or {}).get("params") or {}
        for p in endpoint_record.get("params") or []:
            if p not in ("env", "e", "_env", "self"):
                abi_inputs.append({"name": p, "type": (pf_params.get(p) or {}).get("type") or "unknown"})

    first_eff_pc = _first_effect_pc(endpoint_record)
    first_auth_pc = _first_auth_pc(endpoint_record)

    all_addr_params = [
        inp.get("name") for inp in abi_inputs
        if inp.get("name") and _norm_base_type(inp.get("type", "unknown")) == "address"
    ]
    auths = endpoint_record.get("authorizations") or []

    def _is_authed(ap):
        return any(
            ap in (a.get("args") or []) or ap == a.get("target") or _term_uses_param(a.get("target_expr"), ap)
            for a in auths
        )

    unauthed_addrs = [ap for ap in all_addr_params if not _is_authed(ap)]
    ep_blocked = _has_extraction_blocker(endpoint_record)

    findings = []
    param_summaries = []
    diagnostics = []

    for inp in abi_inputs:
        pname = inp.get("name")
        if not pname or pname in ("env", "e", "_env", "self"):
            continue
        ptype = inp.get("type", "unknown")
        ptype_str = _abi_type_str(ptype)
        checks = _extract_checks_for_param(pname, endpoint_record)
        uses = _extract_uses_for_param(pname, endpoint_record)
        checked_peers = {c["peer"] for c in checks if c.get("kind") == "alias_neq" and c.get("peer")}
        other_addrs = [a for a in unauthed_addrs if a != pname] if _norm_base_type(ptype) == "address" else ()
        classified = _classify_param(
            pname, ptype, endpoint_record, checks, uses, first_eff_pc, first_auth_pc,
            other_addresses=other_addrs, checked_peers=checked_peers,
        )

        for finding_class, guard_order, missing_checks, witness_args in classified:
            if isinstance(witness_args, dict) and any(
                isinstance(v, dict) and "alias" in v for v in witness_args.values()
            ):
                for a_inp in abi_inputs:
                    aname = a_inp.get("name")
                    if (
                        aname
                        and aname not in witness_args
                        and _norm_base_type(a_inp.get("type", "unknown")) in _INT_TYPES
                        and any(h in aname.lower() for h in _AMOUNT_HINTS)
                    ):
                        witness_args[aname] = "100"

            lean_info = {
                "name": f"srbl_argval_{ep_short}_{pname}_{finding_class}",
                "statement": "",
                "statement_sha256": None,
                "axioms_ok": False,
                "axioms": [],
            }
            lean_hint = None
            if check_lean and not ep_blocked:
                ep_out_dir = (Path(out_dir) / f"{pkg_name}_{ep_short}_{pname}_{finding_class}") if out_dir else None
                lean_info, lean_hint = _lean_verify_param(
                    f"{pkg_name}::{ep_short}", pname, finding_class, guard_order,
                    missing_checks, witness_args, funs_index, elab, library, ep_out_dir,
                    ep_rec=endpoint_record, checks=checks, authed_param=_is_authed(pname),
                )

            replay_info = {"status": "skipped", "observed": {}}
            if (
                replay_refutations
                and lean_hint == "refuted_lean_only"
                and witness_args is not None
                and scan is not None
                and abi is not None
                and cache is not None
            ):
                try:
                    rep = witness_replay.replay_call(
                        scan, pkg_name, abi, witness_args, cache=Path(cache), expect_ok=True
                    )
                    st = rep.get("status", "unavailable")
                    if st == "confirmed":
                        replay_info = {
                            "status": "confirmed",
                            "reachability": "replayed",
                            "observed": rep.get("observed") or {},
                        }
                    elif st == "not_reached":
                        replay_info = {"status": "not_reached", "observed": {"reason": rep.get("reason", "")}}
                    else:
                        replay_info = {"status": "skipped", "observed": {"reason": rep.get("reason", "")}}
                except (CheckError, OSError, subprocess.TimeoutExpired, ValueError) as err:
                    replay_info = {"status": "skipped", "observed": {"reason": str(err)}}

            # Fail closed status resolution
            if ep_blocked:
                status = "open_unverified"
            elif lean_hint == "proved_guarded":
                status = "proved_guarded"
            elif lean_hint == "refuted_lean_only":
                status = "refuted_confirmed" if replay_info["status"] == "confirmed" else "refuted_lean_only"
            else:
                status = "open_unverified"

            row = {
                "format": FORMAT,
                "id": f"argval:{pkg_name}::{ep_short}::{pname}::{finding_class}",
                "group": "requirement",
                "kind": "argument_validation",
                "entrypoints": [f"{pkg_name}::{ep_short}"],
                "parameter": pname,
                "parameter_type": ptype_str,
                "finding_class": finding_class,
                "guard_order": guard_order,
                "checks_found": checks,
                "missing_checks": missing_checks,
                "first_effect_pc": first_eff_pc,
                "status": status,
                "proof": status,
                "lean_theorem": lean_info,
                "witness_args": witness_args,
                "witness_replay": replay_info,
            }
            if replay_info.get("reachability") == "replayed":
                row["reachability"] = "replayed"
            row["sha256"] = fingerprint(row)
            findings.append(row)
            param_summaries.append({
                "parameter": pname,
                "type": ptype_str,
                "finding_class": finding_class,
                "guard_order": guard_order,
                "status": status,
            })

    return {
        "format": FORMAT,
        "endpoint": f"{pkg_name}::{ep_short}",
        "first_effect_pc": first_eff_pc,
        "first_auth_pc": first_auth_pc,
        "authorizations": endpoint_record.get("authorizations") or [],
        "parameters": param_summaries,
        "findings": findings,
        "diagnostics": diagnostics,
    }


def audit_package(package_name, ir, funs_index=None, elab=None, *, scan=None, library=None,
                  out_dir=None, cache=None, sources=None, check_lean=True, replay_refutations=False):
    """Audit all endpoints of `package_name` (or all packages when None) in `ir`."""
    endpoints = ir.get("endpoints", ir) if isinstance(ir, dict) else {}
    require(isinstance(endpoints, dict), "audit_package requires an IR endpoints mapping")
    mod_cache = {}
    results = []
    for ep_name, ep_rec in sorted(endpoints.items()):
        if "::" in ep_name:
            pkg = ep_name.split("::", 1)[0]
            ep_short = ep_name.split("::")[-1]
        else:
            pkg = package_name or "unknown"
            ep_short = ep_name
        if package_name is not None and pkg != package_name:
            continue
        use_idx, use_elab = funs_index, elab
        if (use_idx is None or use_elab is None) and scan is not None:
            mod_dir = _resolve_scan_module(scan, pkg, ep_short)
            if mod_dir is not None:
                key = str(mod_dir.resolve())
                if key not in mod_cache:
                    cached_idx = use_idx or funs_claims.FunsIndex.from_directory(mod_dir)
                    cached_elab = use_elab or aeneas_module.elaborate_single(
                        mod_dir, crate_ns=pkg.replace("-", "_"), imports=("SorobanLean.ProofAudit",)
                    )
                    mod_cache[key] = (cached_idx, cached_elab)
                use_idx, use_elab = mod_cache[key]
        res = audit_endpoint(
            ep_rec,
            use_idx,
            use_elab,
            scan=scan,
            package=pkg,
            library=library,
            out_dir=out_dir,
            cache=cache,
            sources=sources,
            check_lean=check_lean,
            replay_refutations=replay_refutations,
        )
        results.extend(res["findings"])
    return results
