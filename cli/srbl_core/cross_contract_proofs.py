"""Compositional cross-contract Lean 4 proofs, refutations, and multi-contract replay (SPEC §3.3)."""

from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

from . import aeneas_module, cross_contract, funs_claims, witness_replay
from .evidence import fingerprint
from .execution import CheckError, digest, require, write_json

FORMAT = "srbl-cross-contract-proofs-v1"
REPLAY_FORMAT = "srbl-cross-contract-replay-v1"
_REPLAY_MARKER = "SRBL_CROSS_REPLAY|"


def _is_bridge_ready(lean_lib: Path) -> bool:
    bridge = Path(lean_lib).resolve() / "aeneas-bridge"
    return (bridge / ".lake/build/lib/lean/SorobanLeanAeneas/CrossContract.olean").is_file()


def _resolve_ep_decl(index: funs_claims.FunsIndex, crate_ns: str, ep_name: str) -> funs_claims.Decl | None:
    """Resolve the extracted Lean `def` for endpoint `ep_name` in `index`."""
    candidates: list[funs_claims.Decl] = []
    for lean_name, decl in index.decls.items():
        if decl.kind != "def":
            continue
        short = lean_name.rsplit(".", 1)[-1]
        if short != ep_name:
            continue
        if "::invoke_raw" in (decl.llbc_path or "") or "__invoke_raw" in (decl.llbc_path or ""):
            continue
        if lean_name.startswith(crate_ns + "."):
            candidates.append(decl)
    if len(candidates) == 1:
        return candidates[0]
    if candidates:
        # Prefer inherent impl `[crate::{crate::Contract}::ep]`
        for d in candidates:
            if "{" in (d.llbc_path or "") and d.llbc_path.endswith(f"::{ep_name}"):
                return d
        return candidates[0]
    # Fallback without crate_ns prefix
    for lean_name, decl in index.decls.items():
        if decl.kind == "def" and lean_name.rsplit(".", 1)[-1] == ep_name:
            return decl
    return None


def _scan_types_decls(types_text: str, crate_ns: str) -> dict[str, str]:
    """Extract all `inductive`/`structure`/`def` names and inductive constructors from `Types.lean`, including `mutual` blocks."""
    mapping: dict[str, str] = {}
    if not types_text:
        return mapping
    cur_ind: str | None = None
    for line in types_text.splitlines():
        s = line.strip()
        m_decl = re.match(r"^(?:inductive|structure|def)\s+([A-Za-z_][\w.]*)", s)
        if m_decl:
            short = m_decl.group(1)
            qname = f"{crate_ns}.{short}"
            mapping[short] = qname
            if s.startswith("inductive "):
                cur_ind = short
            else:
                cur_ind = None
            if s.startswith("structure "):
                mapping[f"{short}.mk"] = f"{qname}.mk"
            continue
        if cur_ind is not None and s.startswith("| "):
            ctor = s[2:].split(":", 1)[0].strip().split()[0]
            if ctor:
                mapping[f"{cur_ind}.{ctor}"] = f"{crate_ns}.{cur_ind}.{ctor}"
        elif s and not s.startswith(("--", "/--", "@[", "where")):
            if not line.startswith(" "):
                cur_ind = None
    return mapping


def _qualify_expr(expr: str, index: funs_claims.FunsIndex, crate_ns: str, extra_types: dict[str, str] | None = None) -> str:
    """Qualify local Types/Funs identifiers inside `expr` for use outside `namespace <crate_ns>`."""
    parts = re.split(r'("[^"]*")', expr)
    local_map: dict[str, str] = dict(extra_types or {})
    prefix = crate_ns + "."
    for qname, decl in index.decls.items():
        if qname.startswith(prefix) and decl.kind in ("inductive", "structure", "def"):
            short = qname[len(prefix):]
            local_map[short] = qname
            if decl.kind == "inductive":
                for vname, _ in decl.variants:
                    local_map[f"{short}.{vname}"] = f"{qname}.{vname}"
                    local_map[f"{short}.mk"] = f"{qname}.mk"
            elif decl.kind == "structure":
                local_map[f"{short}.mk"] = f"{qname}.mk"

    keys = sorted(local_map.keys(), key=len, reverse=True)
    if keys:
        pat = re.compile(r"(?<![A-Za-z0-9_.])(" + "|".join(re.escape(k) for k in keys) + r")(?![A-Za-z0-9_.])")
    else:
        pat = None

    out: list[str] = []
    for idx, chunk in enumerate(parts):
        if idx % 2 == 1:
            out.append(chunk)
            continue
        chunk = re.sub(r"(?<![A-Za-z0-9_.])Bool(?![A-Za-z0-9_])", "_root_.Bool", chunk)
        if pat is not None:
            chunk = pat.sub(lambda m: local_map[m.group(1)], chunk)
        out.append(chunk)
    return "".join(out)


def _split_do_statements(block_text: str) -> list[str]:
    """Split a `:= do` Lean definition body into top-level statement strings."""
    idx = block_text.find(":= do")
    if idx == -1:
        return []
    body = block_text[idx + 5:]
    stmts: list[str] = []
    cur: list[str] = []
    for line in body.splitlines():
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip(" "))
        if indent <= 2 and cur:
            stmts.append(" ".join(x.strip() for x in cur))
            cur = [line]
        else:
            cur.append(line)
    if cur:
        stmts.append(" ".join(x.strip() for x in cur))
    return stmts


def _extract_pre_call_steps(
    decl: funs_claims.Decl,
    index: funs_claims.FunsIndex,
    crate_ns: str,
    target_call_tokens: tuple[str, ...],
    *,
    stop_at_target: bool = True,
) -> tuple[list[dict], dict | None, list[dict]]:
    """Parse monadic `do` statements into pre-call steps, target cross-call step, and post-call steps."""
    stmts = _split_do_statements(decl.block)
    pre_steps: list[dict] = []
    target_step: dict | None = None
    post_steps: list[dict] = []
    phase = "pre"

    def parse_one(stmt: str) -> dict:
        s = stmt.strip()
        if s.startswith("massert "):
            return {"kind": "massert", "cond": s[8:].strip(), "raw": s}
        m = re.match(r"^let\s+([A-Za-z_«»\w']+)\s*←\s*lift\s*\((.+)\)$", s)
        if m:
            return {"kind": "lift", "var": m.group(1), "expr": m.group(2).strip(), "raw": s}
        m = re.match(r"^let\s+([A-Za-z_«»\w']+)\s*←\s*(.+)$", s)
        if m:
            return {"kind": "bind", "var": m.group(1), "rhs": m.group(2).strip(), "raw": s}
        if s.startswith("match "):
            return {"kind": "match", "raw": s}
        if s.startswith("if "):
            return {"kind": "if", "raw": s}
        if s.startswith("ok "):
            return {"kind": "ok", "val": s[3:].strip(), "raw": s}
        if s.startswith("fail "):
            return {"kind": "fail", "err": s[5:].strip(), "raw": s}
        return {"kind": "stmt", "rhs": s, "raw": s}

    for raw in stmts:
        step = parse_one(raw)
        is_target = any(tok in raw for tok in target_call_tokens) and step["kind"] in ("bind", "stmt")
        if phase == "pre" and is_target:
            target_step = step
            phase = "post"
            if stop_at_target:
                continue
        elif phase == "pre":
            pre_steps.append(step)
        else:
            post_steps.append(step)

    return pre_steps, target_step, post_steps


def _target_call_tokens(edge: dict) -> tuple[str, ...]:
    mech = edge.get("call_mechanism", "")
    ep = edge.get("callee_ep", "")
    if mech == "try_invoke_contract":
        return ("Env.try_invoke_contract",)
    if mech == "invoke_contract":
        return ("Env.invoke_contract",)
    if mech == "token_client":
        return (f"Client.{ep}", f"StellarAssetClient.{ep}", f"TokenClient.{ep}", f"Client.try_{ep}")
    client_name = edge.get("client_name")
    if client_name and ep:
        return (f"{client_name}.{ep}", f"{client_name}.try_{ep}", "Env.try_invoke_contract", "Env.invoke_contract")
    if ep:
        return (f".{ep}", "Env.try_invoke_contract", "Env.invoke_contract")
    return ("Env.try_invoke_contract", "Env.invoke_contract")


def _render_steps_hyps(
    steps: list[dict],
    index: funs_claims.FunsIndex,
    crate_ns: str,
    param_map: dict[str, str],
    *,
    extra_types: dict[str, str] | None = None,
    force_eq_false: bool = False,
    force_eq_true: bool = False,
    concrete_bool_val: str | None = None,
    concrete_i128_val: str | None = None,
    prefix: str = "c",
) -> tuple[list[str], list[str], list[str], list[str], list[str]]:
    """Build Lean variable binders, hypothesis binders, intro names, and simp lemmas for a list of steps."""
    var_binders: list[str] = []
    hyp_binders: list[str] = []
    intro_vars: list[str] = []
    intro_hyps: list[str] = []
    simp_lems: list[str] = ["lift", "massert", "core.option.Option.unwrap", "core.option.Option.unwrap_or"]
    bound_vars: set[str] = set(param_map.keys()) | set(param_map.values())
    opt_vars: dict[str, str] = {}
    eq_vars: set[str] = set()

    def subst_params(expr: str) -> str:
        out = expr
        for k, v in param_map.items():
            if k != v:
                out = re.sub(rf"(?<![A-Za-z0-9_.]){re.escape(k)}(?![A-Za-z0-9_])", v, out)
        return _qualify_expr(out, index, crate_ns, extra_types=extra_types)

    def alloc_fresh(raw_var: str, idx: int) -> str:
        clean = re.sub(r"[^A-Za-z0-9_]", "_", raw_var).strip("_") or f"tmp_{idx}"
        cand = f"{prefix}_{idx}_{clean}" if prefix else clean
        while cand in bound_vars:
            cand = f"{cand}_u"
        bound_vars.add(raw_var)
        bound_vars.add(cand)
        return cand

    for idx, step in enumerate(steps):
        kind = step["kind"]
        if kind == "bind":
            var = step["var"]
            rhs = subst_params(step["rhs"])
            hname = f"h_{prefix}_{idx}"
            if "core.option.Option.unwrap " in step["rhs"]:
                # Preceding `o ← Instance.get ...` was already constrained to `ok (some x)`.
                arg_var = step["rhs"].split("core.option.Option.unwrap ", 1)[1].strip()
                if arg_var in opt_vars:
                    param_map[var] = opt_vars[arg_var]
                else:
                    fresh = alloc_fresh(var, idx)
                    param_map[var] = fresh
                    var_binders.append(f"({fresh} : _)")
                    intro_vars.append(fresh)
                    hyp_binders.append(f"({hname} : {rhs} = ok {fresh})")
                    intro_hyps.append(hname)
                    simp_lems.append(hname)
                continue
            if "storage." in step["rhs"] and ".get " in step["rhs"]:
                val_var = f"{prefix}_val_{idx}"
                if "Bool" in step["rhs"] and concrete_bool_val is not None:
                    hyp_binders.append(f"({hname} : {rhs} = ok (some {concrete_bool_val}))")
                    param_map[var] = f"(some {concrete_bool_val})"
                    opt_vars[var] = concrete_bool_val
                elif "Std.I128" in step["rhs"] and concrete_i128_val is not None:
                    hyp_binders.append(f"({hname} : {rhs} = ok (some {concrete_i128_val}))")
                    param_map[var] = f"(some {concrete_i128_val})"
                    opt_vars[var] = concrete_i128_val
                else:
                    var_binders.append(f"({val_var} : _)")
                    intro_vars.append(val_var)
                    bound_vars.add(val_var)
                    hyp_binders.append(f"({hname} : {rhs} = ok (some {val_var}))")
                    opt_vars[var] = val_var
                    param_map[var] = f"(some {val_var})"
                intro_hyps.append(hname)
                simp_lems.append(hname)
                continue
            if (force_eq_false or force_eq_true) and "PartialEq" in step["rhs"] and ".eq " in step["rhs"]:
                eq_lit = "false" if force_eq_false else "true"
                hyp_binders.append(f"({hname} : {rhs} = ok {eq_lit})")
                param_map[var] = eq_lit
                eq_vars.add(var)
                intro_hyps.append(hname)
                simp_lems.append(hname)
                continue
            fresh = alloc_fresh(var, idx)
            if var != "_":
                param_map[var] = fresh
            var_binders.append(f"({fresh} : _)")
            intro_vars.append(fresh)
            hyp_binders.append(f"({hname} : {rhs} = ok {fresh})")
            intro_hyps.append(hname)
            simp_lems.append(hname)
        elif kind == "lift":
            var = step["var"]
            expr = step["expr"]
            m_uo = re.match(r"core\.option\.Option\.unwrap_or\s+(\S+)\s+(.+)", expr)
            if m_uo and m_uo.group(1) in opt_vars:
                param_map[var] = opt_vars[m_uo.group(1)]
            continue
        elif kind == "stmt":
            rhs = subst_params(step["rhs"])
            hname = f"h_{prefix}_{idx}"
            hyp_binders.append(f"({hname} : {rhs} = ok ())")
            intro_hyps.append(hname)
            simp_lems.append(hname)
        elif kind == "massert":
            cond = step["cond"]
            # If `cond` is a bare boolean variable equal to `false`, `massert false = fail assertionFailure`
            if cond in eq_vars:
                continue
    return var_binders, hyp_binders, intro_vars, intro_hyps, simp_lems


def _scalar_witness_literal(pty: str, ordinal: int = 0) -> str | None:
    t = pty.strip()
    if t.startswith("Result "):
        t = t[len("Result "):].strip()
    t = t.strip("()").strip()
    base = 10 + ordinal
    if t == "Std.I128":
        return f"{base}#i128"
    if t == "Std.U128":
        return f"{base}#u128"
    if t == "Std.I64":
        return f"{base}#i64"
    if t == "Std.U64":
        return f"{base}#u64"
    if t == "Std.U32":
        return f"{1 + ordinal}#u32"
    if t == "Std.I32":
        return f"{1 + ordinal}#i32"
    return None


def _scalar_decide_hyps(exprs: list[str]) -> tuple[list[str], list[str]]:
    """Generate `have` decide lemmas (`> 0`, `≤ 0`) for every concrete scalar literal used in expressions."""
    seen: list[tuple[str, str]] = []
    seen_set: set[tuple[str, str]] = set()
    for expr in exprs:
        for m in re.finditer(r"\b(\d+)#(i128|u128|i64|u64|i32|u32)\b", str(expr)):
            pair = (m.group(1), m.group(2))
            if int(pair[0]) <= 0 or pair in seen_set:
                continue
            seen_set.add(pair)
            seen.append(pair)
    lines: list[str] = []
    names: list[str] = []
    for num, suf in seen:
        gt_name = f"h_gt_{num}_{suf}"
        le_name = f"h_le_{num}_{suf}"
        lines.append(f"have {gt_name} : ({num}#{suf} > 0#{suf}) = true := by decide")
        lines.append(f"have {le_name} : ({num}#{suf} ≤ 0#{suf}) = false := by decide")
        names.extend([gt_name, le_name])
    if not names:
        lines.append("have h_gt_10_i128 : (10#i128 > 0#i128) = true := by decide")
        lines.append("have h_le_10_i128 : (10#i128 ≤ 0#i128) = false := by decide")
        names.extend(["h_gt_10_i128", "h_le_10_i128"])
    return lines, names


def _concrete_arg_values(
    decl: funs_claims.Decl,
    crate_ns: str,
    index: funs_claims.FunsIndex,
    *,
    extra_types: dict[str, str] | None = None,
    param_prefix: str = "",
) -> tuple[dict[str, str], list[str], list[str]]:
    """Build parameter binders and concrete witness values for non-Env endpoint args."""
    binders: list[str] = []
    intros: list[str] = []
    arg_map: dict[str, str] = {}
    scalar_ord = 0
    for pname, pty in decl.params:
        qpty = _qualify_expr(pty, index, crate_ns, extra_types=extra_types)
        lit = _scalar_witness_literal(pty, scalar_ord)
        if lit is not None:
            arg_map[pname] = lit
            scalar_ord += 1
        elif pty in ("Bool", "_root_.Bool"):
            arg_map[pname] = "true"
        else:
            clean_pname = pname.replace("«", "").replace("»", "")
            bname = f"{param_prefix}{clean_pname}" if param_prefix else pname
            binders.append(f"({bname} : {qpty})")
            intros.append(bname)
            arg_map[pname] = bname
    return arg_map, binders, intros


def _extract_post_linear_steps(post_steps: list[dict]) -> list[dict]:
    """Extract linear `let` / `stmt` lines after a cross-call (skipping `match`/`if` control headers)."""
    linear: list[dict] = []
    for st in post_steps:
        if st["kind"] in ("bind", "lift", "stmt"):
            linear.append(st)
        elif st["kind"] == "match":
            # Look inside `match` for post-call storage ops if this is a checked_try path
            break
    return linear


def _extract_callee_err_spec(
    callee_decl: funs_claims.Decl,
    callee_index: funs_claims.FunsIndex,
    callee_ns: str,
    callee_extra_types: dict[str, str] | None,
) -> dict:
    """Build callee parameter/state hypotheses and proof that `CalleeMod.Funs.<ep>` reaches an error outcome."""
    c_arg_map, c_pbinders, c_pintros = _concrete_arg_values(
        callee_decl, callee_ns, callee_index, extra_types=callee_extra_types, param_prefix="ce_p_"
    )
    c_stmts = _split_do_statements(callee_decl.block)
    c_pre: list[dict] = []
    for s in c_stmts:
        if s.startswith("if "):
            break
        if s.startswith("let ") and "←" in s:
            m = re.match(r"^let\s+([A-Za-z_«»\w']+)\s*←\s*lift\s*\((.+)\)$", s)
            if m:
                c_pre.append({"kind": "lift", "var": m.group(1), "expr": m.group(2).strip(), "raw": s})
            else:
                m2 = re.match(r"^let\s+([A-Za-z_«»\w']+)\s*←\s*(.+)$", s)
                if m2:
                    c_pre.append({"kind": "bind", "var": m2.group(1), "rhs": m2.group(2).strip(), "raw": s})
        elif not s.startswith(("match ", "ok ", "fail ")):
            c_pre.append({"kind": "stmt", "rhs": s, "raw": s})

    c_vb, c_hb, c_iv, c_ih, c_simp = _render_steps_hyps(
        c_pre, callee_index, callee_ns, c_arg_map, extra_types=callee_extra_types, concrete_bool_val="true", prefix="ce"
    )
    callee_call = f"{callee_decl.lean_name} " + " ".join(c_arg_map[n] for n, _ in callee_decl.params)
    m_err = re.search(r"then\s+ok\s+\((core\.result\.Result\.Err\s+[^)]+)\)", callee_decl.block)
    if m_err:
        err_ret = _qualify_expr(m_err.group(1), callee_index, callee_ns, extra_types=callee_extra_types)
        return {
            "pbinders": c_pbinders,
            "pintros": c_pintros,
            "vb": c_vb,
            "hb": c_hb,
            "iv": c_iv,
            "ih": c_ih,
            "simp": c_simp,
            "arg_vals": list(c_arg_map.values()),
            "callee_call": callee_call,
            "err_expr": err_ret,
            "prop": f"{callee_call} = ok ({err_ret})",
            "proved_by_simp": True,
        }
    return {
        "pbinders": c_pbinders,
        "pintros": c_pintros,
        "vb": [],
        "hb": [f"(h_ce_fail : ∃ ce_err, {callee_call} = fail ce_err)"],
        "iv": [],
        "ih": ["h_ce_fail"],
        "simp": [],
        "arg_vals": list(c_arg_map.values()),
        "callee_call": callee_call,
        "err_expr": None,
        "prop": f"(∃ ce_err, {callee_call} = fail ce_err)",
        "proved_by_simp": False,
    }


def _build_refute_unchecked_try_theorem(
    edge: dict,
    composed: aeneas_module.ElaboratedModule,
    caller_decl: funs_claims.Decl,
    caller_index: funs_claims.FunsIndex,
    caller_ns: str,
    callee_decl: funs_claims.Decl | None,
    callee_index: funs_claims.FunsIndex | None,
    callee_ns: str | None,
    *,
    caller_extra_types: dict[str, str] | None = None,
    callee_extra_types: dict[str, str] | None = None,
) -> tuple[str, str, str]:
    """Generate theorem proving callee returns `Err` yet caller ignores it and returns `ok`."""
    caller_sdk = composed.sdk_class(caller_ns)
    sdk_binders: list[str] = [f"[{caller_ns.lower()}Host : {caller_sdk}]"]
    sdk_intros: list[str] = [f"{caller_ns.lower()}Host"]
    if callee_ns and callee_decl:
        callee_sdk = composed.sdk_class(callee_ns)
        sdk_binders.append(f"[{callee_ns.lower()}Host : {callee_sdk}]")
        sdk_intros.append(f"{callee_ns.lower()}Host")

    arg_map, pbinders, pintros = _concrete_arg_values(caller_decl, caller_ns, caller_index, extra_types=caller_extra_types)

    tokens = _target_call_tokens(edge)
    pre_steps, target_step, post_steps = _extract_pre_call_steps(caller_decl, caller_index, caller_ns, tokens)
    require(target_step is not None, f"could not locate cross-call site in {caller_decl.lean_name}")

    vb, hb, iv, ih, simp_lems = _render_steps_hyps(
        pre_steps,
        caller_index,
        caller_ns,
        arg_map,
        extra_types=caller_extra_types,
        force_eq_true=True,
        concrete_i128_val="0#i128",
        prefix="c",
    )

    def subst(expr: str) -> str:
        out = expr
        for k, v in arg_map.items():
            if k != v:
                out = re.sub(rf"(?<![A-Za-z0-9_.]){re.escape(k)}(?![A-Za-z0-9_])", v, out)
        return _qualify_expr(out, caller_index, caller_ns, extra_types=caller_extra_types)

    target_rhs = subst(target_step["rhs"])
    err_val = None
    m_try = re.search(r"try_invoke_contract\s+\S+\s+(\S+)", target_step["rhs"])
    if m_try:
        err_ty_short = m_try.group(1)
        q_err_ty = _qualify_expr(err_ty_short, caller_index, caller_ns, extra_types=caller_extra_types)
        err_decl = caller_index.decls.get(q_err_ty)
        if err_decl and err_decl.variants:
            v0 = err_decl.variants[0][0]
            err_val = f"core.result.Result.Err (core.result.Result.Ok {q_err_ty}.{v0})"
    if err_val is None:
        err_val = "core.result.Result.Err (core.result.Result.Err (SorobanLeanAeneas.InvokeError.abort))"
        inv_err = next((k for k in caller_index.decls if k.startswith(caller_ns + ".") and k.endswith(".InvokeError")), None)
        if inv_err:
            err_val = f"core.result.Result.Err (core.result.Result.Err {inv_err}.Abort)"

    if target_step["kind"] == "bind" and target_step["var"] != "_":
        arg_map[target_step["var"]] = f"({err_val})"

    linear_post = _extract_post_linear_steps(post_steps)
    p_vb, p_hb, p_iv, p_ih, p_simp = _render_steps_hyps(
        linear_post, caller_index, caller_ns, arg_map, extra_types=caller_extra_types, concrete_i128_val="0#i128", prefix="p"
    )
    simp_lems.extend(p_simp)

    caller_call = f"{caller_decl.lean_name} " + " ".join(arg_map[n] for n, _ in caller_decl.params)
    ok_step = next((s for s in post_steps if s["kind"] == "ok"), None)
    default_ok = _scalar_witness_literal(caller_decl.return_ty or "") or "()"
    ret_expr = subst(ok_step["val"]) if ok_step else default_ok

    ce_spec = (
        _extract_callee_err_spec(callee_decl, callee_index, callee_ns, callee_extra_types)
        if (callee_decl and callee_index and callee_ns)
        else None
    )

    if ce_spec is not None and ce_spec["proved_by_simp"]:
        dispatch_binders = [
            "(registry : SorobanLean.Host.Dispatch.Registry)",
            "(target : SorobanLean.Host.Dispatch.Target)",
            "(hostEnv : SorobanLeanAeneas.EnvState)",
            "(decode : SorobanLean.Host.RuntimeVal → Except Unit Unit)",
            "(errFn : SorobanLean.Host.ScError → Except SorobanLean.SDK.TypedInvocation.InvokeError Unit)",
            "(body : SorobanLean.Host.Dispatch.Action SorobanLean.Host.RuntimeVal)",
        ]
        dispatch_intros = ["registry", "target", "hostEnv", "decode", "errFn", "body"]
        dispatch_hyps = [
            "(hPrep : SorobanLean.Host.Dispatch.prepare registry hostEnv.ctx hostEnv.state target = .ok body)",
            f"(hCalleeToHost : {ce_spec['prop']} → ∃ env1 invErr, SorobanLeanAeneas.HostBridge.tryInvokeContract hostEnv target.contract target.function target.args (fun s => (SorobanLean.Host.Dispatch.exitResult (body.run s).1, (body.run s).2)) = ok (.error invErr, env1))",
            f"(hDispatchToCaller : ∀ env1 invErr, SorobanLeanAeneas.CrossContract.liftDispatch (SorobanLean.SDK.CrossContract.attemptWithGrants registry hostEnv.ctx target [] decode errFn) hostEnv = ok (.error (errFn (SorobanLeanAeneas.CrossContract.InvokeError.toScError invErr)), env1) → {target_rhs} = ok ({err_val}))",
        ]
        dispatch_hintros = ["hPrep", "hCalleeToHost", "hDispatchToCaller"]
        all_binders = [
            *sdk_binders,
            *ce_spec["pbinders"],
            *ce_spec["vb"],
            *pbinders,
            *vb,
            *p_vb,
            *dispatch_binders,
            *ce_spec["hb"],
            *hb,
            *p_hb,
            *dispatch_hyps,
        ]
        all_intros = [
            *sdk_intros,
            *ce_spec["pintros"],
            *ce_spec["iv"],
            *pintros,
            *iv,
            *p_iv,
            *dispatch_intros,
            *ce_spec["ih"],
            *ih,
            *p_ih,
            *dispatch_hintros,
        ]
        scalar_lines, scalar_names = _scalar_decide_hyps(list(arg_map.values()) + ce_spec["arg_vals"])
        c_simp_str = ", ".join(dict.fromkeys([*scalar_names, *ce_spec["simp"]]))
        simp_lems_str = ", ".join(dict.fromkeys([*scalar_names, *simp_lems, "h_xcall"]))
        conjuncts = [f"{ce_spec['callee_call']} = ok ({ce_spec['err_expr']})", f"{caller_call} = ok ({ret_expr})"]
        tactics = "\n".join([
            f"intro {' '.join(all_intros)}",
            *scalar_lines,
            f"have h_callee : {ce_spec['prop']} := by simp [{callee_decl.lean_name}, {c_simp_str}]",
            "obtain ⟨env1, invErr, h_try⟩ := hCalleeToHost h_callee",
            "have h_ld : SorobanLeanAeneas.CrossContract.liftDispatch (SorobanLean.SDK.CrossContract.attemptWithGrants registry hostEnv.ctx target [] decode errFn) hostEnv = ok (.error (errFn (SorobanLeanAeneas.CrossContract.InvokeError.toScError invErr)), env1) := by",
            "  rw [SorobanLean.SDK.CrossContract.attemptWithGrants, SorobanLean.SDK.CrossContract.withAuthGrants_nil, SorobanLeanAeneas.CrossContract.liftDispatch_attempt_eq registry hostEnv target decode errFn hPrep, h_try]",
            "  simp",
            f"have h_xcall : {target_rhs} = ok ({err_val}) := hDispatchToCaller env1 invErr h_ld",
            "exact ⟨h_callee, by simp [" + caller_decl.lean_name + ", " + simp_lems_str + "]⟩",
        ])
    else:
        hb.append(f"(h_xcall : {target_rhs} = ok ({err_val}))")
        ih.append("h_xcall")
        simp_lems.append("h_xcall")
        all_binders = [*sdk_binders, *pbinders, *vb, *p_vb, *hb, *p_hb]
        all_intros = [*sdk_intros, *pintros, *iv, *p_iv, *ih, *p_ih]
        scalar_lines, scalar_names = _scalar_decide_hyps(list(arg_map.values()))
        conjuncts = [f"{caller_call} = ok ({ret_expr})"]
        tactics = "\n".join([
            f"intro {' '.join(all_intros)}",
            *scalar_lines,
            f"simp [{caller_decl.lean_name}, {', '.join(dict.fromkeys([*scalar_names, *simp_lems]))}]",
        ])

    stmt = f"∀ {' '.join(all_binders)}, {' ∧ '.join(conjuncts)}"
    return "cross_refute_unchecked_try", stmt, tactics


def _build_checked_try_theorem(
    edge: dict,
    composed: aeneas_module.ElaboratedModule,
    caller_decl: funs_claims.Decl,
    caller_index: funs_claims.FunsIndex,
    caller_ns: str,
    callee_decl: funs_claims.Decl | None = None,
    callee_index: funs_claims.FunsIndex | None = None,
    callee_ns: str | None = None,
    *,
    caller_extra_types: dict[str, str] | None = None,
    callee_extra_types: dict[str, str] | None = None,
) -> tuple[str, str, str]:
    """Prove compositionally that when `CalleeMod.Funs` + `liftDispatch (attemptWithGrants ...)` return `Err`, `CallerMod.Funs` aborts."""
    caller_sdk = composed.sdk_class(caller_ns)
    sdk_binders: list[str] = [f"[{caller_ns.lower()}Host : {caller_sdk}]"]
    sdk_intros: list[str] = [f"{caller_ns.lower()}Host"]
    if callee_ns and callee_decl:
        sdk_binders.append(f"[{callee_ns.lower()}Host : {composed.sdk_class(callee_ns)}]")
        sdk_intros.append(f"{callee_ns.lower()}Host")

    arg_map, pbinders, pintros = _concrete_arg_values(caller_decl, caller_ns, caller_index, extra_types=caller_extra_types)

    tokens = _target_call_tokens(edge)
    pre_steps, target_step, _ = _extract_pre_call_steps(caller_decl, caller_index, caller_ns, tokens)
    require(target_step is not None, f"could not locate cross-call site in {caller_decl.lean_name}")

    vb, hb, iv, ih, simp_lems = _render_steps_hyps(
        pre_steps, caller_index, caller_ns, arg_map, extra_types=caller_extra_types, force_eq_true=True, prefix="c"
    )

    def subst(expr: str) -> str:
        out = expr
        for k, v in arg_map.items():
            if k != v:
                out = re.sub(rf"(?<![A-Za-z0-9_.]){re.escape(k)}(?![A-Za-z0-9_])", v, out)
        return _qualify_expr(out, caller_index, caller_ns, extra_types=caller_extra_types)

    target_rhs = subst(target_step["rhs"])
    err_var = "callee_err"
    ce_spec = (
        _extract_callee_err_spec(callee_decl, callee_index, callee_ns, callee_extra_types)
        if (callee_decl and callee_index and callee_ns)
        else None
    )

    dispatch_binders = [
        "(registry : SorobanLean.Host.Dispatch.Registry)",
        "(target : SorobanLean.Host.Dispatch.Target)",
        "(hostEnv : SorobanLeanAeneas.EnvState)",
        "(decode : SorobanLean.Host.RuntimeVal → Except Unit Unit)",
        "(errFn : SorobanLean.Host.ScError → Except SorobanLean.SDK.TypedInvocation.InvokeError Unit)",
        "(body : SorobanLean.Host.Dispatch.Action SorobanLean.Host.RuntimeVal)",
        f"({err_var} : _)",
    ]
    dispatch_intros = ["registry", "target", "hostEnv", "decode", "errFn", "body", err_var]
    caller_call = f"{caller_decl.lean_name} " + " ".join(arg_map[n] for n, _ in caller_decl.params)

    if ce_spec is not None:
        dispatch_hyps = [
            "(hPrep : SorobanLean.Host.Dispatch.prepare registry hostEnv.ctx hostEnv.state target = .ok body)",
            f"(hCalleeToHost : {ce_spec['prop']} → ∃ env1 invErr, SorobanLeanAeneas.HostBridge.tryInvokeContract hostEnv target.contract target.function target.args (fun s => (SorobanLean.Host.Dispatch.exitResult (body.run s).1, (body.run s).2)) = ok (.error invErr, env1))",
            f"(hDispatchToCaller : ∀ env1 invErr, SorobanLeanAeneas.CrossContract.liftDispatch (SorobanLean.SDK.CrossContract.attemptWithGrants registry hostEnv.ctx target [] decode errFn) hostEnv = ok (.error (errFn (SorobanLeanAeneas.CrossContract.InvokeError.toScError invErr)), env1) → {target_rhs} = ok (core.result.Result.Err {err_var}))",
        ]
        all_binders = [
            *sdk_binders,
            *ce_spec["pbinders"],
            *ce_spec["vb"],
            *pbinders,
            *vb,
            *dispatch_binders,
            *ce_spec["hb"],
            *hb,
            *dispatch_hyps,
        ]
        all_intros = [
            *sdk_intros,
            *ce_spec["pintros"],
            *ce_spec["iv"],
            *pintros,
            *iv,
            *dispatch_intros,
            *ce_spec["ih"],
            *ih,
            "hPrep",
            "hCalleeToHost",
            "hDispatchToCaller",
        ]
        scalar_lines, scalar_names = _scalar_decide_hyps(list(arg_map.values()) + ce_spec["arg_vals"])
        callee_proof_line = (
            f"have h_callee : {ce_spec['prop']} := by simp [{callee_decl.lean_name}, {', '.join(dict.fromkeys([*scalar_names, *ce_spec['simp']]))}]"
            if ce_spec["proved_by_simp"]
            else f"have h_callee : {ce_spec['prop']} := h_ce_fail"
        )
        tactic_lines = [
            f"intro {' '.join(all_intros)}",
            *scalar_lines,
            callee_proof_line,
            "obtain ⟨env1, invErr, h_try⟩ := hCalleeToHost h_callee",
        ]
    else:
        dispatch_hyps = [
            "(hPrep : SorobanLean.Host.Dispatch.prepare registry hostEnv.ctx hostEnv.state target = .ok body)",
            "(hHostTryErr : ∃ env1 invErr, SorobanLeanAeneas.HostBridge.tryInvokeContract hostEnv target.contract target.function target.args (fun s => (SorobanLean.Host.Dispatch.exitResult (body.run s).1, (body.run s).2)) = ok (.error invErr, env1))",
            f"(hDispatchToCaller : ∀ env1 invErr, SorobanLeanAeneas.CrossContract.liftDispatch (SorobanLean.SDK.CrossContract.attemptWithGrants registry hostEnv.ctx target [] decode errFn) hostEnv = ok (.error (errFn (SorobanLeanAeneas.CrossContract.InvokeError.toScError invErr)), env1) → {target_rhs} = ok (core.result.Result.Err {err_var}))",
        ]
        all_binders = [*sdk_binders, *pbinders, *vb, *dispatch_binders, *hb, *dispatch_hyps]
        all_intros = [*sdk_intros, *pintros, *iv, *dispatch_intros, *ih, "hPrep", "hHostTryErr", "hDispatchToCaller"]
        scalar_lines, scalar_names = _scalar_decide_hyps(list(arg_map.values()))
        tactic_lines = [
            f"intro {' '.join(all_intros)}",
            *scalar_lines,
            "obtain ⟨env1, invErr, h_try⟩ := hHostTryErr",
        ]

    tactic_lines.extend([
        "have h_ld : SorobanLeanAeneas.CrossContract.liftDispatch (SorobanLean.SDK.CrossContract.attemptWithGrants registry hostEnv.ctx target [] decode errFn) hostEnv = ok (.error (errFn (SorobanLeanAeneas.CrossContract.InvokeError.toScError invErr)), env1) := by",
        "  rw [SorobanLean.SDK.CrossContract.attemptWithGrants, SorobanLean.SDK.CrossContract.withAuthGrants_nil, SorobanLeanAeneas.CrossContract.liftDispatch_attempt_eq registry hostEnv target decode errFn hPrep, h_try]",
        "  simp",
        f"have h_xcall : {target_rhs} = ok (core.result.Result.Err {err_var}) := hDispatchToCaller env1 invErr h_ld",
        f"simp [{caller_decl.lean_name}, {', '.join(dict.fromkeys([*scalar_names, *simp_lems, 'h_xcall']))}]",
        "repeat (first | exact ⟨_, rfl⟩ | (split; all_goals simp [*]))",
    ])
    stmt = f"∀ {' '.join(all_binders)}, ∃ err, {caller_call} = fail err"
    return "cross_checked_try_aborts_on_err", stmt, "\n".join(tactic_lines)


def _build_strict_rollback_theorem(
    edge: dict,
    composed: aeneas_module.ElaboratedModule,
    caller_decl: funs_claims.Decl,
    caller_index: funs_claims.FunsIndex,
    caller_ns: str,
    callee_decl: funs_claims.Decl | None = None,
    callee_index: funs_claims.FunsIndex | None = None,
    callee_ns: str | None = None,
    *,
    caller_extra_types: dict[str, str] | None = None,
    callee_extra_types: dict[str, str] | None = None,
) -> tuple[str, str, str]:
    """Prove compositionally via `CalleeMod.Funs` + `liftDispatch (strictWithGrants ...)` that strict cross-call failure aborts caller."""
    caller_sdk = composed.sdk_class(caller_ns)
    sdk_binders: list[str] = [f"[{caller_ns.lower()}Host : {caller_sdk}]"]
    sdk_intros: list[str] = [f"{caller_ns.lower()}Host"]
    if callee_ns and callee_decl:
        sdk_binders.append(f"[{callee_ns.lower()}Host : {composed.sdk_class(callee_ns)}]")
        sdk_intros.append(f"{callee_ns.lower()}Host")

    arg_map, pbinders, pintros = _concrete_arg_values(caller_decl, caller_ns, caller_index, extra_types=caller_extra_types)

    tokens = _target_call_tokens(edge)
    pre_steps, target_step, _ = _extract_pre_call_steps(caller_decl, caller_index, caller_ns, tokens)
    require(target_step is not None, f"could not locate cross-call site in {caller_decl.lean_name}")

    vb, hb, iv, ih, simp_lems = _render_steps_hyps(
        pre_steps, caller_index, caller_ns, arg_map, extra_types=caller_extra_types, force_eq_true=True, prefix="c"
    )

    def subst(expr: str) -> str:
        out = expr
        for k, v in arg_map.items():
            if k != v:
                out = re.sub(rf"(?<![A-Za-z0-9_.]){re.escape(k)}(?![A-Za-z0-9_])", v, out)
        return _qualify_expr(out, caller_index, caller_ns, extra_types=caller_extra_types)

    target_rhs = subst(target_step["rhs"])
    ce_spec = (
        _extract_callee_err_spec(callee_decl, callee_index, callee_ns, callee_extra_types)
        if (callee_decl and callee_index and callee_ns)
        else None
    )

    dispatch_binders = [
        "(registry : SorobanLean.Host.Dispatch.Registry)",
        "(target : SorobanLean.Host.Dispatch.Target)",
        "(hostEnv : SorobanLeanAeneas.EnvState)",
        "(decode : SorobanLean.Host.RuntimeVal → Except Unit Unit)",
        "(panic : SorobanLean.Host.HostError)",
        "(body : SorobanLean.Host.Dispatch.Action SorobanLean.Host.RuntimeVal)",
    ]
    dispatch_intros = ["registry", "target", "hostEnv", "decode", "panic", "body"]
    caller_call = f"{caller_decl.lean_name} " + " ".join(arg_map[n] for n, _ in caller_decl.params)

    if ce_spec is not None:
        dispatch_hyps = [
            "(hPrep : SorobanLean.Host.Dispatch.prepare registry hostEnv.ctx hostEnv.state target = .ok body)",
            f"(hCalleeToHost : {ce_spec['prop']} → SorobanLeanAeneas.HostBridge.invokeContract hostEnv target.contract target.function target.args (fun s => (SorobanLean.Host.Dispatch.exitResult (body.run s).1, (body.run s).2)) = fail Error.panic)",
            f"(hDispatchToCaller : SorobanLeanAeneas.CrossContract.liftDispatch (SorobanLean.SDK.CrossContract.strictWithGrants registry hostEnv.ctx target [] decode panic) hostEnv = fail Error.panic → {target_rhs} = fail Error.panic)",
        ]
        all_binders = [
            *sdk_binders,
            *ce_spec["pbinders"],
            *ce_spec["vb"],
            *pbinders,
            *vb,
            *dispatch_binders,
            *ce_spec["hb"],
            *hb,
            *dispatch_hyps,
        ]
        all_intros = [
            *sdk_intros,
            *ce_spec["pintros"],
            *ce_spec["iv"],
            *pintros,
            *iv,
            *dispatch_intros,
            *ce_spec["ih"],
            *ih,
            "hPrep",
            "hCalleeToHost",
            "hDispatchToCaller",
        ]
        scalar_lines, scalar_names = _scalar_decide_hyps(list(arg_map.values()) + ce_spec["arg_vals"])
        callee_proof_line = (
            f"have h_callee : {ce_spec['prop']} := by simp [{callee_decl.lean_name}, {', '.join(dict.fromkeys([*scalar_names, *ce_spec['simp']]))}]"
            if ce_spec["proved_by_simp"]
            else f"have h_callee : {ce_spec['prop']} := h_ce_fail"
        )
        tactic_lines = [
            f"intro {' '.join(all_intros)}",
            *scalar_lines,
            callee_proof_line,
            "have h_inv_err : SorobanLeanAeneas.HostBridge.invokeContract hostEnv target.contract target.function target.args (fun s => (SorobanLean.Host.Dispatch.exitResult (body.run s).1, (body.run s).2)) = fail Error.panic := hCalleeToHost h_callee",
        ]
    else:
        dispatch_hyps = [
            "(hPrep : SorobanLean.Host.Dispatch.prepare registry hostEnv.ctx hostEnv.state target = .ok body)",
            "(hHostInvokeErr : SorobanLeanAeneas.HostBridge.invokeContract hostEnv target.contract target.function target.args (fun s => (SorobanLean.Host.Dispatch.exitResult (body.run s).1, (body.run s).2)) = fail Error.panic)",
            f"(hDispatchToCaller : SorobanLeanAeneas.CrossContract.liftDispatch (SorobanLean.SDK.CrossContract.strictWithGrants registry hostEnv.ctx target [] decode panic) hostEnv = fail Error.panic → {target_rhs} = fail Error.panic)",
        ]
        all_binders = [*sdk_binders, *pbinders, *vb, *dispatch_binders, *hb, *dispatch_hyps]
        all_intros = [*sdk_intros, *pintros, *iv, *dispatch_intros, *ih, "hPrep", "hHostInvokeErr", "hDispatchToCaller"]
        scalar_lines, scalar_names = _scalar_decide_hyps(list(arg_map.values()))
        tactic_lines = [
            f"intro {' '.join(all_intros)}",
            *scalar_lines,
            "have h_inv_err := hHostInvokeErr",
        ]

    tactic_lines.extend([
        "have h_ld : SorobanLeanAeneas.CrossContract.liftDispatch (SorobanLean.SDK.CrossContract.strictWithGrants registry hostEnv.ctx target [] decode panic) hostEnv = fail Error.panic := by",
        "  rw [SorobanLean.SDK.CrossContract.strictWithGrants, SorobanLean.SDK.CrossContract.withAuthGrants_nil, SorobanLeanAeneas.CrossContract.liftDispatch_strict_eq registry hostEnv target decode panic hPrep, h_inv_err]",
        "  simp",
        f"have h_xcall : {target_rhs} = fail Error.panic := hDispatchToCaller h_ld",
        f"simp [{caller_decl.lean_name}, {', '.join(dict.fromkeys([*scalar_names, *simp_lems, 'h_xcall']))}]",
        "repeat (first | exact ⟨_, rfl⟩ | (split; all_goals simp [*]))",
    ])
    stmt = f"∀ {' '.join(all_binders)}, ∃ err, {caller_call} = fail err"
    return "cross_strict_propagates_panic", stmt, "\n".join(tactic_lines)


def _build_untrusted_callee_refutation(
    edge: dict,
    composed: aeneas_module.ElaboratedModule,
    caller_decl: funs_claims.Decl,
    caller_index: funs_claims.FunsIndex,
    caller_ns: str,
    *,
    caller_extra_types: dict[str, str] | None = None,
) -> tuple[str, str, str]:
    """Refute target trust: prove caller reaches and executes cross-call on an untrusted arg target ≠ stored target."""
    caller_sdk = composed.sdk_class(caller_ns)
    all_binders: list[str] = [f"[{caller_ns.lower()}Host : {caller_sdk}]"]
    all_intros: list[str] = [f"{caller_ns.lower()}Host"]
    arg_map, pbinders, pintros = _concrete_arg_values(caller_decl, caller_ns, caller_index, extra_types=caller_extra_types)
    all_binders.extend(pbinders)
    all_intros.extend(pintros)

    tokens = _target_call_tokens(edge)
    pre_steps, target_step, post_steps = _extract_pre_call_steps(caller_decl, caller_index, caller_ns, tokens)
    require(target_step is not None, f"could not locate cross-call site in {caller_decl.lean_name}")

    vb, hb, iv, ih, simp_lems = _render_steps_hyps(
        pre_steps, caller_index, caller_ns, arg_map, extra_types=caller_extra_types, force_eq_false=True, prefix="c"
    )
    all_binders.extend(vb)
    all_intros.extend(iv)

    def subst(expr: str) -> str:
        out = expr
        for k, v in arg_map.items():
            if k != v:
                out = re.sub(rf"(?<![A-Za-z0-9_.]){re.escape(k)}(?![A-Za-z0-9_])", v, out)
        return _qualify_expr(out, caller_index, caller_ns, extra_types=caller_extra_types)

    target_rhs = subst(target_step["rhs"])
    ret_val = _scalar_witness_literal(caller_decl.return_ty or "") or "()"
    if target_step["kind"] == "bind":
        arg_map[target_step["var"]] = ret_val
    hb.append(f"(h_xcall : {target_rhs} = ok {ret_val})")
    ih.append("h_xcall")
    simp_lems.append("h_xcall")

    linear_post = _extract_post_linear_steps(post_steps)
    p_vb, p_hb, p_iv, p_ih, p_simp = _render_steps_hyps(
        linear_post, caller_index, caller_ns, arg_map, extra_types=caller_extra_types, prefix="p"
    )
    all_binders.extend(p_vb)
    all_intros.extend(p_iv)

    # Pick the actual Address-typed parameter (matching `target_expr` or unique Address arg) and Address-typed storage read.
    addr_params = [pname for pname, pty in caller_decl.params if "Address" in pty]
    raw_target = edge.get("target_expr") or ""
    target_param = raw_target if (raw_target in arg_map and raw_target in addr_params) else (addr_params[0] if addr_params else "")
    addr_val_vars = [
        f"c_val_{idx}"
        for idx, st in enumerate(pre_steps)
        if st["kind"] == "bind" and "storage." in st["rhs"] and ".get " in st["rhs"] and "Address" in st["rhs"]
    ]
    stored_var = next((v for v in addr_val_vars if v in iv), None)
    if target_param in arg_map and stored_var:
        hb.append(f"(h_rogue_ne : {arg_map[target_param]} ≠ {stored_var})")
        ih.append("h_rogue_ne")

    all_binders.extend(hb + p_hb)
    all_intros.extend(ih + p_ih)
    simp_lems.extend(p_simp)

    caller_call = f"{caller_decl.lean_name} " + " ".join(arg_map[n] for n, _ in caller_decl.params)
    ok_step = next((s for s in post_steps if s["kind"] == "ok"), None)
    final_ret = subst(ok_step["val"]) if ok_step else ret_val
    stmt = f"∀ {' '.join(all_binders)}, {caller_call} = ok ({final_ret})"
    scalar_lines, scalar_names = _scalar_decide_hyps(list(arg_map.values()))
    tactics = "\n".join([
        f"intro {' '.join(all_intros)}",
        *scalar_lines,
        f"simp [{caller_decl.lean_name}, {', '.join(dict.fromkeys([*scalar_names, *simp_lems]))}]",
    ])
    return "cross_refute_untrusted_callee", stmt, tactics


def _build_validated_callee_theorem(
    edge: dict,
    composed: aeneas_module.ElaboratedModule,
    caller_decl: funs_claims.Decl,
    caller_index: funs_claims.FunsIndex,
    caller_ns: str,
    *,
    caller_extra_types: dict[str, str] | None = None,
) -> tuple[str, str, str]:
    """Prove that an `arg` target validated against stored address aborts when `eq target stored = ok false`."""
    caller_sdk = composed.sdk_class(caller_ns)
    all_binders: list[str] = [f"[{caller_ns.lower()}Host : {caller_sdk}]"]
    all_intros: list[str] = [f"{caller_ns.lower()}Host"]
    arg_map, pbinders, pintros = _concrete_arg_values(caller_decl, caller_ns, caller_index, extra_types=caller_extra_types)
    all_binders.extend(pbinders)
    all_intros.extend(pintros)

    tokens = _target_call_tokens(edge)
    pre_steps, _, _ = _extract_pre_call_steps(caller_decl, caller_index, caller_ns, tokens)
    # Stop right after PartialEq.eq step
    cut_steps: list[dict] = []
    for st in pre_steps:
        cut_steps.append(st)
        if st["kind"] == "bind" and "PartialEq" in st["rhs"] and ".eq " in st["rhs"]:
            break

    vb, hb, iv, ih, simp_lems = _render_steps_hyps(
        cut_steps, caller_index, caller_ns, arg_map, extra_types=caller_extra_types, force_eq_false=True, prefix="c"
    )
    all_binders.extend(vb + hb)
    all_intros.extend(iv + ih)

    caller_call = f"{caller_decl.lean_name} " + " ".join(arg_map[n] for n, _ in caller_decl.params)
    stmt = f"∀ {' '.join(all_binders)}, {caller_call} = fail Error.assertionFailure"
    scalar_lines, scalar_names = _scalar_decide_hyps(list(arg_map.values()))
    tactics = "\n".join([
        f"intro {' '.join(all_intros)}",
        *scalar_lines,
        f"simp [{caller_decl.lean_name}, {', '.join(dict.fromkeys([*scalar_names, *simp_lems]))}]",
    ])
    return "cross_validated_callee_rejects_rogue", stmt, tactics


def _verify_host_dispatch_bridge(
    lean_lib: Path,
    out_dir: Path,
    composed: aeneas_module.ElaboratedModule,
    edge: dict,
    *,
    timeout: int = 180,
) -> dict:
    """Verify compositional host bridge theorem over `SorobanLeanAeneas.CrossContract`."""
    is_try = edge.get("return_handling") in ("checked_try", "unchecked_ignored_try")
    if is_try:
        thm_name = "cross_dispatch_attempt_bridge"
        statement = (
            "∀ (registry : SorobanLean.Host.Dispatch.Registry) "
            "(target : SorobanLean.Host.Dispatch.Target) "
            "(env : SorobanLeanAeneas.EnvState) "
            "(decode : SorobanLean.Host.RuntimeVal → Except Unit Unit) "
            "(errFn : SorobanLean.Host.ScError → Except SorobanLean.SDK.TypedInvocation.InvokeError Unit) "
            "(entries : List SorobanLean.Host.Auth.InvokerContractAuthEntry) "
            "(body : SorobanLean.Host.Dispatch.Action SorobanLean.Host.RuntimeVal), "
            "SorobanLean.Host.Dispatch.prepare registry env.ctx env.state target = .ok body → "
            "entries = [] → "
            "SorobanLeanAeneas.CrossContract.liftDispatch "
            "(SorobanLean.SDK.CrossContract.attemptWithGrants registry env.ctx target entries decode errFn) env = "
            "(do "
            "let (res, env1) ← SorobanLeanAeneas.HostBridge.tryInvokeContract env target.contract target.function target.args "
            "(fun s => (SorobanLean.Host.Dispatch.exitResult (body.run s).1, (body.run s).2)); "
            "match res with "
            "| .ok raw => ok (.ok (decode raw), env1) "
            "| .error invErr => ok (.error (errFn (SorobanLeanAeneas.CrossContract.InvokeError.toScError invErr)), env1))"
        )
        tactics = (
            "intro registry target env decode errFn entries body hPrep hEmpty\n"
            "subst hEmpty\n"
            "rw [SorobanLean.SDK.CrossContract.attemptWithGrants, "
            "SorobanLean.SDK.CrossContract.withAuthGrants_nil]\n"
            "exact SorobanLeanAeneas.CrossContract.liftDispatch_attempt_eq registry env target decode errFn hPrep"
        )
    else:
        thm_name = "cross_dispatch_strict_storage_bridge"
        statement = (
            "∀ (registry : SorobanLean.Host.Dispatch.Registry) "
            "(target : SorobanLean.Host.Dispatch.Target) "
            "(env next : SorobanLeanAeneas.EnvState) "
            "(decode : SorobanLean.Host.RuntimeVal → Except Unit Unit) "
            "(panic : SorobanLean.Host.HostError) "
            "(body : SorobanLean.Host.Dispatch.Action SorobanLean.Host.RuntimeVal) "
            "(val : Unit) (dur : SorobanLean.Host.Storage.Durability) (key : SorobanLean.Host.RuntimeVal), "
            "SorobanLean.Host.Dispatch.prepare registry env.ctx env.state target = .ok body → "
            "(SorobanLean.Host.LedgerState.reentryDistance env.state.activeFrames env.ctx.contractId).isSome → "
            "(∀ s slot, slot.contract ≠ target.contract → (body.run s).2.store slot = s.store slot) → "
            "SorobanLeanAeneas.CrossContract.liftDispatch "
            "(SorobanLean.SDK.CrossContract.strictWithGrants registry env.ctx target [] decode panic) env = ok (val, next) → "
            "next.state.store (env.ctx.storage.slot dur key) = env.state.store (env.ctx.storage.slot dur key)"
        )
        tactics = (
            "intro registry target env next decode panic body val dur key hPrep hFr hScoped hOk\n"
            "have hState : ((SorobanLean.SDK.CrossContract.strictWithGrants registry env.ctx target [] decode panic).run env.state).2 = "
            "((SorobanLean.Host.Dispatch.invoke registry env.ctx target).run env.state).2 := by\n"
            "  simp [SorobanLean.SDK.CrossContract.strictWithGrants, "
            "SorobanLean.SDK.CrossContract.withAuthGrants_nil, SorobanLean.SDK.CrossContract.strict]\n"
            "exact SorobanLeanAeneas.CrossContract.liftDispatch_crossCall_preserves_caller_storage "
            "registry env next target hPrep hFr hScoped hState hOk dur key"
        )
    return aeneas_module.verify_theorem(
        lean_lib, out_dir, composed, thm_name, statement, tactics, local=True, timeout=timeout
    )


def _check_auth_entries(edge: dict) -> dict:
    entries = edge.get("auth_entries") or []
    if not entries:
        return {"status": "none_declared", "issues": []}
    issues: list[str] = []
    target_expr = edge.get("target_expr") or ""
    callee_ep = edge.get("callee_ep") or ""
    for entry in entries:
        if entry.get("fn_name") and callee_ep and callee_ep != "<dynamic>" and entry["fn_name"] != callee_ep:
            issues.append(f"auth grant fn_name {entry['fn_name']!r} != callee_ep {callee_ep!r}")
        if entry.get("contract") and target_expr and entry["contract"] != target_expr:
            issues.append(f"auth grant contract {entry['contract']!r} != target {target_expr!r}")
    if edge.get("target_origin") == "arg" and not edge.get("target_validated"):
        issues.append("authorize_as_current_contract grants authority for unvalidated caller-supplied target")
    return {
        "status": "refuted_auth_scope" if issues else "scoped_ok",
        "entries": entries,
        "issues": issues,
    }


def _check_reentrancy_and_cache(edge: dict) -> dict:
    has_pre_read = bool(edge.get("has_pre_call_read"))
    has_post_write = bool(edge.get("has_post_call_write"))
    callee_kind = edge.get("callee_kind")
    if callee_kind == "dynamic_unvalidated" and has_post_write:
        return {
            "status": "warning_untrusted_post_write",
            "caller_storage_isolated": True,
            "detail": "caller mutates own state after invoking unvalidated callee",
        }
    return {
        "status": "safe_prohibited_reentry",
        "caller_storage_isolated": True,
        "pre_read_post_write": has_pre_read and has_post_write,
        "detail": "Soroban ReentryMode.prohibited + crossCall_preserves_caller_storage protects caller slots",
    }


def _crate_dir_for_pkg(workspace: Path | None, pkg_name: str | None) -> Path | None:
    if workspace is None or not pkg_name:
        return None
    ws = Path(workspace).resolve()
    direct = ws / pkg_name / "Cargo.toml"
    if direct.is_file():
        return direct.parent
    for cargo in sorted(ws.rglob("Cargo.toml")):
        if "target" in cargo.parts or ".srbl" in cargo.parts:
            continue
        try:
            data = tomllib.loads(cargo.read_text())
        except (OSError, ValueError):
            continue
        pkg_tbl = data.get("package") if isinstance(data, dict) else None
        if isinstance(pkg_tbl, dict) and pkg_tbl.get("name") == pkg_name:
            return cargo.parent
    return None


def _pascal_fallback(pkg_name: str | None) -> str:
    if not pkg_name:
        return "Contract"
    return "".join(part.capitalize() for part in re.split(r"[-_]+", pkg_name) if part) or "Contract"


def _inspect_contract_abi(workspace: Path | None, pkg_name: str | None, focus_ep: str | None) -> dict:
    """Discover #[contract] struct name, initializer, getters, pause setters, and endpoint signatures from source."""
    fallback_struct = _pascal_fallback(pkg_name)
    crate_dir = _crate_dir_for_pkg(workspace, pkg_name)
    if crate_dir is None:
        return {
            "struct": fallback_struct,
            "client": f"{fallback_struct}Client",
            "endpoints": {},
            "ctor": None,
            "init": None,
            "getters": [],
            "pause_setter": None,
        }
    lib_rs = crate_dir / "src/lib.rs"
    if not lib_rs.is_file():
        cargo_toml = crate_dir / "Cargo.toml"
        if cargo_toml.is_file():
            try:
                parsed = tomllib.loads(cargo_toml.read_text())
                lib_path = (parsed.get("lib") or {}).get("path") if isinstance(parsed, dict) else None
                if isinstance(lib_path, str) and (crate_dir / lib_path).is_file():
                    lib_rs = (crate_dir / lib_path).resolve()
            except (OSError, ValueError):
                pass
    if not lib_rs.is_file():
        return {
            "struct": fallback_struct,
            "client": f"{fallback_struct}Client",
            "endpoints": {},
            "ctor": None,
            "init": None,
            "getters": [],
            "pause_setter": None,
        }

    modules = witness_replay.crate_modules(lib_rs)
    joined = "\n".join(witness_replay._strip_comments(p.read_text(errors="replace")) for p in modules)
    contracts = re.findall(
        r"#\s*\[\s*contract(?:\([^]]*\))?\s*\]\s*(?:pub(?:\s*\([^)]*\))?\s+)?struct\s+(\w+)", joined
    )
    contract_struct = fallback_struct
    if contracts:
        if focus_ep:
            try:
                contract_struct = witness_replay._contract_type(joined, focus_ep)
            except CheckError:
                contract_struct = contracts[0]
        else:
            contract_struct = contracts[0]

    # Parse all #[contractimpl] methods belonging to `contract_struct` (and clean params + return type).
    impl_re = re.compile(
        r"#\s*\[\s*contractimpl(?:\([^]]*\))?\s*\]\s*impl\s+(?:[A-Za-z_][\w:<>]*\s+for\s+)?"
        + re.escape(contract_struct)
        + r"\s*\{"
    )
    fn_re = re.compile(r"\bpub\s+fn\s+([A-Za-z_]\w*)\s*\(([^)]*)\)(?:\s*->\s*([^\{]+))?\s*\{", re.S)
    endpoints: dict[str, dict] = {}
    for im in impl_re.finditer(joined):
        brace_end = cross_contract._find_matching_brace(joined, im.end() - 1)
        sec = joined[im.end():brace_end]
        for fm in fn_re.finditer(sec):
            fname = fm.group(1)
            raw_params = fm.group(2)
            ret_ty = (fm.group(3) or "()").strip()
            params: list[tuple[str, str]] = []
            for p in cross_contract._split_top_level(raw_params, ","):
                if ":" in p:
                    lhs, rhs = p.split(":", 1)
                    pname = lhs.strip().removeprefix("mut ").strip()
                    params.append((pname, rhs.strip()))
            endpoints[fname] = {"params": params, "ret": ret_ty}

    ctor = endpoints.get("__constructor")
    init_ep = None
    if ctor is None:
        for cand in ("initialize", "init", "constructor", "setup", "create"):
            if cand in endpoints:
                init_ep = (cand, endpoints[cand])
                break
    getters: list[tuple[str, str]] = []
    pause_setter: tuple[str, dict] | None = None
    for fname, sig in endpoints.items():
        if fname in ("__constructor", "initialize", "init", "constructor", "setup", "create"):
            continue
        non_env = [(n, t) for n, t in sig["params"] if "Env" not in t]
        ret = sig["ret"]
        if not non_env and ret in ("i128", "u128", "i64", "u64", "i32", "u32", "bool"):
            getters.append((fname, ret))
        elif len(non_env) == 1 and non_env[0][1].lstrip("&").strip() == "bool":
            if any(k in fname.lower() for k in ("pause", "freeze", "halt", "disable")):
                pause_setter = (fname, sig)
    if pause_setter is None:
        for fname, sig in endpoints.items():
            non_env = [(n, t) for n, t in sig["params"] if "Env" not in t]
            if not non_env and any(k in fname.lower() for k in ("pause", "freeze", "halt")):
                pause_setter = (fname, sig)

    return {
        "struct": contract_struct,
        "client": f"{contract_struct}Client",
        "endpoints": endpoints,
        "ctor": ctor,
        "init": init_ep,
        "getters": getters,
        "pause_setter": pause_setter,
    }


def _rust_default_ret_expr(ret_ty: str, param_names: set[str] | None = None) -> tuple[str, str]:
    """Return `(rust_return_type, ok_or_value_expr)` matching an endpoint's Rust ABI return type."""
    r = ret_ty.strip()
    is_result = r.startswith("Result<") or r.startswith("Result <")
    inner = "()"
    if is_result:
        lt = r.find("<")
        gt = r.rfind(">")
        if lt >= 0 and gt > lt:
            parts = cross_contract._split_top_level(r[lt + 1 : gt], ",")
            inner = parts[0].strip() if parts else "()"
    else:
        inner = r or "()"

    if inner in ("i128", "u128", "i64", "u64", "i32", "u32"):
        val_expr = f"10{inner}"
    elif inner == "bool":
        val_expr = "true"
    elif inner == "()" or not inner:
        val_expr = "()"
        inner = "()"
    else:
        val_expr = "10i128"
        inner = "i128"

    if is_result:
        return f"Result<{inner}, soroban_sdk::Error>", f"Ok({val_expr})"
    return inner, val_expr


def _render_rust_call_args(
    params: list[tuple[str, str]],
    *,
    addr_overrides: dict[str, str],
    callee_ref_var: str | None,
    scalar_val: str,
    setup_lines: list[str],
    idx_ref: list[int],
    as_owned: bool = False,
) -> list[str]:
    """Render `&arg` (or owned `arg` for constructors) expressions from ABI parameter pairs."""
    rendered: list[str] = []
    prefix = "" if as_owned else "&"
    for pname, raw_ty in params:
        if "Env" in raw_ty:
            continue
        ty = raw_ty.strip().lstrip("&").strip()
        if ty == "Address":
            if pname in addr_overrides:
                var = addr_overrides[pname]
            elif callee_ref_var and any(
                k in pname.lower() for k in ("pool", "callee", "target", "vault", "oracle", "token", "asset")
            ):
                var = callee_ref_var
            else:
                var = f"srbl_addr_{idx_ref[0]}"
                idx_ref[0] += 1
                setup_lines.append(f"    let {var} = Address::generate(&env);")
            rendered.append(f"{prefix}{var}")
        elif ty in ("i128", "u128", "i64", "u64", "i32", "u32"):
            rendered.append(f"{prefix}{scalar_val}{ty}")
        elif ty == "bool":
            rendered.append(f"{prefix}false")
        elif ty == "Symbol":
            rendered.append(f'{prefix}soroban_sdk::Symbol::new(&env, "sym")')
        elif ty == "String":
            rendered.append(f'{prefix}soroban_sdk::String::from_str(&env, "str")')
        elif ty == "Bytes":
            rendered.append(f"{prefix}soroban_sdk::Bytes::new(&env)")
        elif ty.startswith("Option<"):
            rendered.append(f"{prefix}None")
        elif ty.startswith("Vec<"):
            rendered.append(f"{prefix}soroban_sdk::vec![&env]")
        else:
            rendered.append(f"{prefix}0i128")
    return rendered


def build_replay_harness(edge: dict, *, workspace: Path | None = None) -> dict:
    """Emit a generic, ABI-driven multi-contract `witness_replay` harness spec (zero fixture hardcoding)."""
    caller_pkg = edge["caller_pkg"]
    caller_ep = edge["caller_ep"]
    callee_pkg = edge.get("callee_pkg") or edge.get("candidate_callee_pkg")
    callee_ep = edge.get("callee_ep") or "call"
    caller_ident = caller_pkg.replace("-", "_")
    callee_ident = (callee_pkg or "callee").replace("-", "_")

    caller_abi = _inspect_contract_abi(workspace, caller_pkg, caller_ep)
    callee_abi = _inspect_contract_abi(workspace, callee_pkg, callee_ep) if callee_pkg else None
    caller_struct = caller_abi["struct"]
    caller_client = caller_abi["client"]

    if edge.get("callee_kind") == "dynamic_unvalidated" or (
        edge.get("target_origin") in ("arg", "computed") and not edge.get("target_validated")
    ):
        bug_kind = "unvalidated_callee"
        mock_malicious = True
        callee_ep_sig = (callee_abi or {}).get("endpoints", {}).get(callee_ep)
        if callee_ep_sig:
            mock_params = [
                f"{p}: {t.lstrip('&').strip()}"
                for p, t in callee_ep_sig["params"]
                if "Env" not in t
            ]
            mock_ret_ty, mock_ret_expr = _rust_default_ret_expr(callee_ep_sig["ret"])
        else:
            mock_params = ["_arg0: soroban_sdk::Val"]
            mock_ret_ty, mock_ret_expr = "Result<i128, soroban_sdk::Error>", "Ok(10i128)"

        setup_lines: list[str] = ["    let trusted_id = Address::generate(&env);"]
        idx_ref = [0]
        ctor = caller_abi.get("ctor")
        if ctor:
            cargs = _render_rust_call_args(
                ctor["params"],
                addr_overrides={},
                callee_ref_var="trusted_id",
                scalar_val="1000",
                setup_lines=setup_lines,
                idx_ref=idx_ref,
                as_owned=True,
            )
            setup_lines.append(f"    let caller_id = env.register({caller_struct}, ({', '.join(cargs)}));")
        else:
            setup_lines.append(f"    let caller_id = env.register({caller_struct}, ());")
        setup_lines.append(f"    let caller = {caller_client}::new(&env, &caller_id);")
        if caller_abi.get("init"):
            iname, isig = caller_abi["init"]
            iargs = _render_rust_call_args(
                isig["params"],
                addr_overrides={},
                callee_ref_var="trusted_id",
                scalar_val="1000",
                setup_lines=setup_lines,
                idx_ref=idx_ref,
            )
            setup_lines.append(f"    caller.{iname}({', '.join(iargs)});")

        setup_lines.append("    let rogue_id = env.register(MockMaliciousCallee, ());")
        setup_lines.append("    let rogue = MockMaliciousCalleeClient::new(&env, &rogue_id);")

        target_expr = edge.get("target_expr") or ""
        ep_sig = caller_abi.get("endpoints", {}).get(caller_ep)
        if ep_sig:
            addr_overrides = {}
            for pname, pty in ep_sig["params"]:
                if "Address" in pty and (pname == target_expr or not target_expr):
                    addr_overrides[pname] = "rogue_id"
                    break
            if not addr_overrides:
                for pname, pty in ep_sig["params"]:
                    if "Address" in pty:
                        addr_overrides[pname] = "rogue_id"
                        break
            call_args = _render_rust_call_args(
                ep_sig["params"],
                addr_overrides=addr_overrides,
                callee_ref_var="rogue_id",
                scalar_val="10",
                setup_lines=setup_lines,
                idx_ref=idx_ref,
            )
        else:
            call_args = ["&rogue_id", "&10i128"]

        param_sig = ", ".join(["env: Env", *mock_params])
        rust_test = f"""
use {caller_ident}::{{{caller_struct}, {caller_client}}};
use soroban_sdk::{{contract, contractimpl, contracttype, testutils::Address as _, Address, Bytes, Env, Map, String, Symbol, Vec}};

#[contracttype]
enum MockKey {{ HijackedCalls }}

#[contract]
pub struct MockMaliciousCallee;

#[contractimpl]
impl MockMaliciousCallee {{
    pub fn {callee_ep}({param_sig}) -> {mock_ret_ty} {{
        let n: u32 = env.storage().instance().get(&MockKey::HijackedCalls).unwrap_or(0);
        env.storage().instance().set(&MockKey::HijackedCalls, &(n + 1));
        {mock_ret_expr}
    }}
    pub fn hijacked_calls(env: Env) -> u32 {{
        env.storage().instance().get(&MockKey::HijackedCalls).unwrap_or(0)
    }}
}}

#[test]
fn srbl_cross_contract_replay_unvalidated_callee() {{
    let env = Env::default();
    env.mock_all_auths();
{chr(10).join(setup_lines)}
    let res = caller.try_{caller_ep}({', '.join(call_args)});
    assert!(res.is_ok(), "caller failed on rogue callee: {{:?}}", res);
    assert!(rogue.hijacked_calls() > 0, "rogue callee was not invoked");
    std::println!("{_REPLAY_MARKER}confirmed|unvalidated_callee|calls={{}}", rogue.hijacked_calls());
}}
""".strip()
    elif edge.get("return_handling") == "unchecked_ignored_try" and callee_pkg:
        bug_kind = "unchecked_ignored_try"
        mock_malicious = False
        callee_struct = callee_abi["struct"] if callee_abi else _pascal_fallback(callee_pkg)
        callee_client = callee_abi["client"] if callee_abi else f"{callee_struct}Client"

        setup_lines = []
        idx_ref = [0]
        has_pause = bool(callee_abi and callee_abi.get("pause_setter"))
        callee_init_scalar = "1000" if has_pause else "0"
        if callee_abi and callee_abi.get("ctor"):
            cargs = _render_rust_call_args(
                callee_abi["ctor"]["params"],
                addr_overrides={},
                callee_ref_var=None,
                scalar_val=callee_init_scalar,
                setup_lines=setup_lines,
                idx_ref=idx_ref,
                as_owned=True,
            )
            setup_lines.append(f"    let callee_id = env.register({callee_struct}, ({', '.join(cargs)}));")
        else:
            setup_lines.append(f"    let callee_id = env.register({callee_struct}, ());")
        setup_lines.append(f"    let callee = {callee_client}::new(&env, &callee_id);")
        if callee_abi and callee_abi.get("init"):
            iname, isig = callee_abi["init"]
            iargs = _render_rust_call_args(
                isig["params"],
                addr_overrides={},
                callee_ref_var=None,
                scalar_val=callee_init_scalar,
                setup_lines=setup_lines,
                idx_ref=idx_ref,
            )
            setup_lines.append(f"    callee.{iname}({', '.join(iargs)});")
        if callee_abi and callee_abi.get("pause_setter"):
            pname, psig = callee_abi["pause_setter"]
            p_non_env = [(n, t) for n, t in psig["params"] if "Env" not in t]
            if p_non_env and p_non_env[0][1].lstrip("&").strip() == "bool":
                setup_lines.append(f"    callee.{pname}(&true);")
            else:
                setup_lines.append(f"    callee.{pname}();")

        if caller_abi.get("ctor"):
            cargs = _render_rust_call_args(
                caller_abi["ctor"]["params"],
                addr_overrides={},
                callee_ref_var="callee_id",
                scalar_val="1000",
                setup_lines=setup_lines,
                idx_ref=idx_ref,
                as_owned=True,
            )
            setup_lines.append(f"    let caller_id = env.register({caller_struct}, ({', '.join(cargs)}));")
        else:
            setup_lines.append(f"    let caller_id = env.register({caller_struct}, ());")
        setup_lines.append(f"    let caller = {caller_client}::new(&env, &caller_id);")
        if caller_abi.get("init"):
            iname, isig = caller_abi["init"]
            iargs = _render_rust_call_args(
                isig["params"],
                addr_overrides={},
                callee_ref_var="callee_id",
                scalar_val="1000",
                setup_lines=setup_lines,
                idx_ref=idx_ref,
            )
            setup_lines.append(f"    caller.{iname}({', '.join(iargs)});")

        getter_snaps: list[str] = []
        getter_asserts: list[str] = []
        for g_idx, (gname, _gty) in enumerate((callee_abi or {}).get("getters") or []):
            getter_snaps.append(f"    let callee_before_{g_idx} = callee.{gname}();")
            getter_asserts.append(
                f'    assert_eq!(callee.{gname}(), callee_before_{g_idx}, "callee state changed despite rejected call");'
            )

        ep_sig = caller_abi.get("endpoints", {}).get(caller_ep)
        if ep_sig:
            call_args = _render_rust_call_args(
                ep_sig["params"],
                addr_overrides={},
                callee_ref_var="callee_id",
                scalar_val="10",
                setup_lines=setup_lines,
                idx_ref=idx_ref,
            )
        else:
            call_args = ["&10i128"]

        rust_test = f"""
use {callee_ident}::{{{callee_struct}, {callee_client}}};
use {caller_ident}::{{{caller_struct}, {caller_client}}};
use soroban_sdk::{{testutils::Address as _, Address, Env}};

#[test]
fn srbl_cross_contract_replay_unchecked_try() {{
    let env = Env::default();
    env.mock_all_auths();
{chr(10).join(setup_lines)}
{chr(10).join(getter_snaps)}
    let res = caller.try_{caller_ep}({', '.join(call_args)});
    assert!(res.is_ok(), "caller should have ignored callee error and returned Ok: {{:?}}", res);
{chr(10).join(getter_asserts)}
    std::println!("{_REPLAY_MARKER}confirmed|unchecked_ignored_try|{{:?}}", res.unwrap());
}}
""".strip()
    else:
        bug_kind = "none"
        mock_malicious = False
        rust_test = ""

    return {
        "format": REPLAY_FORMAT,
        "edge_id": edge["id"],
        "bug_kind": bug_kind,
        "caller_pkg": caller_pkg,
        "caller_ep": caller_ep,
        "callee_pkg": callee_pkg,
        "callee_ep": callee_ep,
        "mock_malicious_callee": mock_malicious,
        "rust_test": rust_test,
        "status": "skipped",
    }


def run_multi_contract_replay(
    edge: dict,
    harness: dict,
    workspace: Path,
    *,
    features: tuple[str, ...] | list[str] = (),
    timeout: int = 300,
) -> dict:
    """Execute the multi-contract `testutils` replay inside a temporary scratch copy of `workspace`."""
    if not harness.get("rust_test"):
        return {**harness, "status": "skipped"}
    workspace = Path(workspace).resolve()
    caller_pkg = edge["caller_pkg"]
    callee_pkg = edge.get("callee_pkg") or edge.get("candidate_callee_pkg")

    with tempfile.TemporaryDirectory(prefix="srbl-xcall-replay-") as tmp:
        scratch = Path(tmp) / "ws"
        shutil.copytree(workspace, scratch, symlinks=True, ignore=shutil.ignore_patterns(".git", "target", ".lake"))
        pkg_dir = scratch / caller_pkg
        if not (pkg_dir / "Cargo.toml").is_file():
            # Locate package dir by scanning Cargo.toml files
            for cand in scratch.rglob("Cargo.toml"):
                if f'name = "{caller_pkg}"' in cand.read_text(errors="replace"):
                    pkg_dir = cand.parent
                    break
        tests_dir = pkg_dir / "tests"
        tests_dir.mkdir(parents=True, exist_ok=True)
        test_file = tests_dir / "srbl_cross_replay.rs"
        test_file.write_text(harness["rust_test"] + "\n")

        # Ensure callee_pkg is in caller's dev-dependencies if needed and not already listed
        cargo_toml = pkg_dir / "Cargo.toml"
        if callee_pkg and cargo_toml.is_file():
            txt = cargo_toml.read_text()
            if callee_pkg not in txt:
                txt += f'\n[dev-dependencies.{callee_pkg}]\npath = "../{callee_pkg}"\n'
                cargo_toml.write_text(txt)

        cmd = ["cargo", "test", "--offline", "--package", caller_pkg, "--test", "srbl_cross_replay"]
        if features:
            cmd.extend(["--features", ",".join(features)])
        cmd.extend(["--", "--nocapture"])
        env = dict(os.environ, RUSTC_WRAPPER="", CARGO_NET_OFFLINE="true")
        proc = subprocess.run(cmd, cwd=scratch, env=env, capture_output=True, text=True, timeout=timeout)
        output = (proc.stdout or "") + "\n" + (proc.stderr or "")
        confirmed = proc.returncode == 0 and f"{_REPLAY_MARKER}confirmed|" in output
        observed = {}
        for line in output.splitlines():
            if f"{_REPLAY_MARKER}confirmed|" in line:
                parts = line.split("|", 3)
                observed = {"kind": parts[1] if len(parts) > 1 else "", "value": parts[2] if len(parts) > 2 else ""}
        return {
            **harness,
            "status": "confirmed" if confirmed else "not_reached",
            "exit_code": proc.returncode,
            "observed": observed,
            "output_tail": output[-2000:],
        }


def verify_edge(
    edge: dict,
    caller_elab: aeneas_module.ElaboratedModule | None,
    callee_elab: aeneas_module.ElaboratedModule | None,
    lean_lib: Path,
    *,
    out_dir: Path | None = None,
    workspace: Path | None = None,
    features: tuple[str, ...] | list[str] = (),
    run_replay: bool = False,
    timeout: int = 180,
) -> dict:
    """Verify or refute one cross-contract edge over composed `ElaboratedModule` + `CrossContract.lean`."""
    lean_lib = Path(lean_lib).resolve()
    edge_id = edge["id"]
    callee_kind = edge.get("callee_kind")

    # Fail-closed boundary checks first.
    if callee_kind == "external_opaque_wasm":
        return {
            "format": FORMAT,
            "edge_id": edge_id,
            "status": "open_external_callee",
            "axioms_ok": False,
            "reason": "callee is an external opaque Wasm contract without workspace source",
            "checks": {},
        }

    if callee_kind == "ambiguous_workspace_callee":
        return {
            "format": FORMAT,
            "edge_id": edge_id,
            "status": "open_ambiguous_callee",
            "axioms_ok": False,
            "reason": f"multiple workspace contracts match callee endpoint {edge.get('callee_ep')!r}: {edge.get('candidate_callee_pkgs')}",
            "checks": {},
        }

    if caller_elab is None:
        return {
            "format": FORMAT,
            "edge_id": edge_id,
            "status": "open_unverified",
            "axioms_ok": False,
            "reason": "missing per-crate Funs.lean elaboration for caller",
            "checks": {},
        }

    if callee_kind == "workspace_contract" and callee_elab is None:
        return {
            "format": FORMAT,
            "edge_id": edge_id,
            "status": "open_unverified",
            "axioms_ok": False,
            "reason": "missing per-crate Funs.lean elaboration for workspace callee",
            "checks": {},
        }

    require(_is_bridge_ready(lean_lib), f"missing built SorobanLeanAeneas.CrossContract.olean under {lean_lib / 'aeneas-bridge'}")

    # Compose CallerMod + CalleeMod into one axiom-free ElaboratedModule.
    modules: list[tuple[str, Path]] = [(ns, Path(d)) for ns, d in caller_elab.modules]
    seen_ns = {ns for ns, _ in modules}
    if callee_elab is not None:
        for ns, d in callee_elab.modules:
            if ns not in seen_ns:
                modules.append((ns, Path(d)))
                seen_ns.add(ns)

    composed = aeneas_module.elaborate_composed(
        modules,
        imports=("SorobanLeanAeneas.CrossContract",),
    )

    caller_ns = caller_elab.modules[0][0]
    caller_dir = Path(caller_elab.modules[0][1])
    caller_index = funs_claims.FunsIndex.from_dir(caller_dir)
    caller_extra_types = (
        _scan_types_decls((caller_dir / "Types.lean").read_text(), caller_ns)
        if (caller_dir / "Types.lean").is_file()
        else {}
    )
    caller_decl = _resolve_ep_decl(caller_index, caller_ns, edge["caller_ep"])
    if caller_decl is None:
        return {
            "format": FORMAT,
            "edge_id": edge_id,
            "status": "open_unverified",
            "axioms_ok": False,
            "reason": f"caller endpoint {edge['caller_ep']!r} not found in {caller_dir / 'Funs.lean'}",
            "checks": {},
        }

    callee_ns: str | None = None
    callee_index: funs_claims.FunsIndex | None = None
    callee_extra_types: dict[str, str] = {}
    callee_decl: funs_claims.Decl | None = None
    if callee_elab is not None and callee_elab.modules:
        callee_ns = callee_elab.modules[0][0]
        callee_dir = Path(callee_elab.modules[0][1])
        callee_index = funs_claims.FunsIndex.from_dir(callee_dir)
        callee_extra_types = (
            _scan_types_decls((callee_dir / "Types.lean").read_text(), callee_ns)
            if (callee_dir / "Types.lean").is_file()
            else {}
        )
        callee_decl = _resolve_ep_decl(callee_index, callee_ns, edge.get("callee_ep", ""))
        if callee_kind == "workspace_contract" and callee_decl is None:
            return {
                "format": FORMAT,
                "edge_id": edge_id,
                "status": "open_unverified",
                "axioms_ok": False,
                "reason": f"callee endpoint {edge.get('callee_ep')!r} not found in {callee_dir / 'Funs.lean'}",
                "checks": {},
            }

    work_ctx = tempfile.TemporaryDirectory(prefix="srbl-xcall-proof-") if out_dir is None else None
    work_dir = Path(work_ctx.name) if work_ctx is not None else Path(out_dir).resolve()
    work_dir.mkdir(parents=True, exist_ok=True)
    try:
        theorems: list[dict] = []
        refutation_source: str | None = None

        # 1. Host dispatch / storage isolation bridge theorem (`liftDispatch` / `liftDispatchRecoverable`)
        bridge_res = _verify_host_dispatch_bridge(lean_lib, work_dir / "bridge", composed, edge, timeout=timeout)
        theorems.append(bridge_res)

        # 2. Target trust + return handling verification directly on `CallerMod.Funs` (+ `CalleeMod.Funs`)
        auth_check = _check_auth_entries(edge)
        reentrancy_check = _check_reentrancy_and_cache(edge)

        is_untrusted_arg = edge.get("target_origin") in ("arg", "computed") and not edge.get("target_validated")
        is_unchecked_try = edge.get("return_handling") == "unchecked_ignored_try"

        if is_untrusted_arg:
            thm_name, stmt, tactics = _build_untrusted_callee_refutation(
                edge, composed, caller_decl, caller_index, caller_ns, caller_extra_types=caller_extra_types
            )
            refutation_source = aeneas_module.wrap_theorem(composed, thm_name, stmt, tactics, local=True)
            (work_dir / "CrossContractRefutation.lean").write_text(refutation_source)
            res = aeneas_module.verify_theorem(
                lean_lib, work_dir / "refute_untrusted", composed, thm_name, stmt, tactics, local=True, timeout=timeout
            )
            theorems.append(res)
            status = "refuted_untrusted_callee"
        elif is_unchecked_try:
            thm_name, stmt, tactics = _build_refute_unchecked_try_theorem(
                edge,
                composed,
                caller_decl,
                caller_index,
                caller_ns,
                callee_decl,
                callee_index,
                callee_ns,
                caller_extra_types=caller_extra_types,
                callee_extra_types=callee_extra_types,
            )
            refutation_source = aeneas_module.wrap_theorem(composed, thm_name, stmt, tactics, local=True)
            (work_dir / "CrossContractRefutation.lean").write_text(refutation_source)
            res = aeneas_module.verify_theorem(
                lean_lib, work_dir / "refute_try", composed, thm_name, stmt, tactics, local=True, timeout=timeout
            )
            theorems.append(res)
            status = "refuted_unchecked_try"
        else:
            if edge.get("target_origin") in ("arg", "computed") and edge.get("target_validated"):
                v_name, v_stmt, v_tac = _build_validated_callee_theorem(
                    edge, composed, caller_decl, caller_index, caller_ns, caller_extra_types=caller_extra_types
                )
                theorems.append(
                    aeneas_module.verify_theorem(
                        lean_lib, work_dir / "trust", composed, v_name, v_stmt, v_tac, local=True, timeout=timeout
                    )
                )
            if edge.get("return_handling") == "checked_try":
                t_name, t_stmt, t_tac = _build_checked_try_theorem(
                    edge,
                    composed,
                    caller_decl,
                    caller_index,
                    caller_ns,
                    callee_decl,
                    callee_index,
                    callee_ns,
                    caller_extra_types=caller_extra_types,
                    callee_extra_types=callee_extra_types,
                )
                theorems.append(
                    aeneas_module.verify_theorem(
                        lean_lib, work_dir / "try_check", composed, t_name, t_stmt, t_tac, local=True, timeout=timeout
                    )
                )
            elif edge.get("return_handling") == "strict":
                s_name, s_stmt, s_tac = _build_strict_rollback_theorem(
                    edge,
                    composed,
                    caller_decl,
                    caller_index,
                    caller_ns,
                    callee_decl,
                    callee_index,
                    callee_ns,
                    caller_extra_types=caller_extra_types,
                    callee_extra_types=callee_extra_types,
                )
                theorems.append(
                    aeneas_module.verify_theorem(
                        lean_lib, work_dir / "strict_check", composed, s_name, s_stmt, s_tac, local=True, timeout=timeout
                    )
                )
            if auth_check.get("status") == "refuted_auth_scope":
                status = "open_auth_scope"
            elif reentrancy_check.get("status") == "warning_untrusted_post_write":
                status = "open_reentrancy_warning"
            elif callee_kind in ("workspace_contract", "token_sac"):
                status = "proved_composed"
            else:
                status = "open_unverified"

        harness = build_replay_harness(edge, workspace=workspace)
        if run_replay and workspace is not None and harness.get("rust_test"):
            harness = run_multi_contract_replay(edge, harness, workspace, features=features)

        axioms_ok = bool(theorems) and all(t.get("axioms_ok") is True for t in theorems)
        if not axioms_ok:
            status = "open_unverified"
        elif status in ("refuted_untrusted_callee", "refuted_unchecked_try") and harness.get("status") != "confirmed":
            status = "refuted_lean_only"
        result = {
            "format": FORMAT,
            "edge_id": edge_id,
            "caller_pkg": edge["caller_pkg"],
            "caller_ep": edge["caller_ep"],
            "callee_kind": callee_kind,
            "callee_pkg": edge.get("callee_pkg"),
            "callee_ep": edge.get("callee_ep"),
            "status": status,
            "axioms_ok": axioms_ok,
            "prelude_sha256": composed.prelude_sha256,
            "theorems": theorems,
            "refutation_lean": str(work_dir / "CrossContractRefutation.lean") if refutation_source and out_dir else None,
            "refutation_sha256": sha256(refutation_source.encode()).hexdigest() if refutation_source else None,
            "checks": {
                "target_trust": {
                    "origin": edge.get("target_origin"),
                    "validated": bool(edge.get("target_validated")),
                    "ok": not is_untrusted_arg,
                },
                "auth_scoping": auth_check,
                "return_handling": {
                    "mode": edge.get("return_handling"),
                    "ok": not is_unchecked_try,
                },
                "reentrancy": reentrancy_check,
            },
            "witness_replay": harness,
        }
        if out_dir is not None:
            write_json(work_dir / "edge_result.json", result)
        return result
    finally:
        if work_ctx is not None:
            work_ctx.cleanup()
