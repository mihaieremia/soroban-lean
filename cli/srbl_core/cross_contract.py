"""Cross-contract call discovery and collision-free per-crate Aeneas extraction (SPEC §3.1-§3.2)."""

from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tomllib

from . import contract_imports, diverging_calls, llbc_effects, llbc_lower, project
from .evidence import fingerprint
from .execution import CheckError, binaries, digest, require, run, write_json
from .infer import _Unsupported, _spans

FORMAT = "srbl-cross-contract-graph-v1"
EXTRACTION_FORMAT = "srbl-per-crate-extraction-v1"

_OZ_CRATES = frozenset({
    "stellar-access",
    "stellar-contract-utils",
    "stellar-tokens",
    "stellar-governance",
})
_HEAVY_SH = Path.home() / ".srbl-coordination" / "heavy.sh"


def _strip_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def _sanitized_stem(pkg_name: str, canonical_id: str | Path) -> tuple[str, str]:
    sanitized = re.sub(r"[^A-Za-z0-9]+", "_", pkg_name).strip("_").lower()
    if not sanitized or not sanitized[0].isalpha():
        sanitized = "c_" + sanitized
    sanitized = sanitized[:24].rstrip("_")
    h6 = sha256(f"{pkg_name}:{canonical_id}".encode()).hexdigest()[:6]
    return sanitized, h6


def _lean_namespace(pkg_name: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", pkg_name) if p]
    require(parts, f"invalid crate package name {pkg_name!r}")
    ns = "".join(p[0].upper() + p[1:] for p in parts)
    if not ns[0].isalpha():
        ns = "Crate" + ns
    return ns


def per_crate_shim_names(pkg_name: str, canonical_id: str | Path) -> dict[str, str]:
    """Return deterministic, collision-checked per-crate wrapper package and Lean namespace names."""
    sanitized, h6 = _sanitized_stem(pkg_name, canonical_id)
    return {
        "sdk_shim": f"srbl_sdk_shim_{sanitized}_{h6}",
        "oz_shim": f"srbl_oz_shim_{sanitized}_{h6}",
        "fpm_shim": f"srbl_fpm_shim_{sanitized}_{h6}",
        "crate_ns": _lean_namespace(pkg_name),
    }


def _assert_no_shim_collisions(entries: list[dict[str, str]]) -> None:
    """Reject any normalized Rust identifier (`-` -> `_`) or Lean namespace collisions."""
    seen_pkgs: dict[str, str] = {}
    seen_ns: dict[str, str] = {}
    for item in entries:
        for role in ("sdk_shim", "oz_shim", "fpm_shim"):
            raw = item[role]
            norm = raw.replace("-", "_")
            if norm in seen_pkgs and seen_pkgs[norm] != raw:
                raise CheckError(f"normalized shim package collision: {raw!r} vs {seen_pkgs[norm]!r}")
            if norm in seen_pkgs:
                raise CheckError(f"duplicate per-crate shim identifier {norm!r}")
            seen_pkgs[norm] = raw
        ns = item["crate_ns"]
        if ns in seen_ns:
            raise CheckError(f"colliding Lean namespace {ns!r}")
        seen_ns[ns] = ns


def _crate_features(pkg_report: dict) -> set[str]:
    proj = pkg_report.get("project") or {}
    feats = set(proj.get("features") or ())
    flags = proj.get("feature_flags") or ()
    for i, flag in enumerate(flags):
        if flag == "--features" and i + 1 < len(flags):
            feats.update(f.strip() for f in flags[i + 1].split(",") if f.strip())
    return feats


def _eval_cfg_expr(expr: str, active_features: set[str]) -> bool | None:
    expr = expr.strip()
    m = re.fullmatch(r'feature\s*=\s*"([^"]+)"', expr)
    if m:
        return m.group(1) in active_features
    m = re.fullmatch(r'not\s*\((.+)\)', expr, flags=re.S)
    if m:
        inner = _eval_cfg_expr(m.group(1), active_features)
        return None if inner is None else (not inner)
    m = re.fullmatch(r'all\s*\((.+)\)', expr, flags=re.S)
    if m:
        parts = _split_top_level(m.group(1), ",")
        vals = [_eval_cfg_expr(p, active_features) for p in parts]
        if any(v is False for v in vals):
            return False
        if all(v is True for v in vals):
            return True
        return None
    m = re.fullmatch(r'any\s*\((.+)\)', expr, flags=re.S)
    if m:
        parts = _split_top_level(m.group(1), ",")
        vals = [_eval_cfg_expr(p, active_features) for p in parts]
        if any(v is True for v in vals):
            return True
        if all(v is False for v in vals):
            return False
        return None
    if expr == "test":
        return False
    return None


def _split_top_level(text: str, sep: str) -> list[str]:
    out, start, depth = [], 0, 0
    in_str = False
    escape = False
    for i, ch in enumerate(text):
        if escape:
            escape = False
            continue
        if ch == "\\" and in_str:
            escape = True
            continue
        if ch == '"':
            in_str = not in_str
            continue
        if in_str:
            continue
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth = max(0, depth - 1)
        elif ch == sep and depth == 0:
            out.append(text[start:i].strip())
            start = i + 1
    tail = text[start:].strip()
    if tail:
        out.append(tail)
    return out


def _filter_inactive_cfg_blocks(text: str, active_features: set[str]) -> str:
    """Remove statements/items guarded by `#[cfg(...)]` that evaluate to False."""
    lines = text.splitlines(keepends=True)
    out: list[str] = []
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^\s*#\s*\[\s*cfg\s*\((.*)\)\s*\]\s*$", line)
        if m:
            verdict = _eval_cfg_expr(m.group(1), active_features)
            if verdict is False:
                # Skip the next statement or braced block.
                i += 1
                depth = 0
                saw_brace = False
                while i < len(lines):
                    cur = lines[i]
                    for ch in cur:
                        if ch == "{":
                            depth += 1
                            saw_brace = True
                        elif ch == "}":
                            depth = max(0, depth - 1)
                    i += 1
                    if saw_brace and depth == 0:
                        break
                    if not saw_brace and ";" in cur:
                        break
                continue
        out.append(line)
        i += 1
    return "".join(out)


def _find_matching_brace(text: str, open_pos: int) -> int:
    depth = 0
    in_str = False
    escape = False
    for i in range(open_pos, len(text)):
        ch = text[i]
        if escape:
            escape = False
            continue
        if ch == "\\" and in_str:
            escape = True
            continue
        if ch == '"':
            in_str = not in_str
            continue
        if in_str:
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
    return len(text) - 1


def _find_matching_paren(text: str, open_pos: int) -> int:
    depth = 0
    in_str = False
    escape = False
    for i in range(open_pos, len(text)):
        ch = text[i]
        if escape:
            escape = False
            continue
        if ch == "\\" and in_str:
            escape = True
            continue
        if ch == '"':
            in_str = not in_str
            continue
        if in_str:
            continue
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return i
    return len(text) - 1


def _collect_rs_files(crate_dir: Path) -> list[Path]:
    src = crate_dir / "src"
    if not src.is_dir():
        return []
    return sorted(p for p in src.rglob("*.rs") if p.is_file())


def _discover_client_traits(metadata: dict | None, workspace: Path) -> dict[str, dict]:
    """Scan workspace crates (especially interfaces/*) for #[contractclient(name = ...)] traits."""
    traits: dict[str, dict] = {}
    crates: list[tuple[str, Path]] = []
    if metadata:
        member_ids = set(metadata.get("workspace_members") or ())
        for pkg in metadata.get("packages") or ():
            if pkg.get("id") in member_ids:
                crates.append((pkg["name"], Path(pkg["manifest_path"]).parent))
    else:
        for cargo in sorted(workspace.rglob("Cargo.toml")):
            if "target" in cargo.parts or ".srbl" in cargo.parts:
                continue
            try:
                data = tomllib.loads(cargo.read_text())
            except (OSError, ValueError):
                continue
            pkg_name = (data.get("package") or {}).get("name")
            if pkg_name:
                crates.append((pkg_name, cargo.parent))

    attr_re = re.compile(
        r'#\s*\[\s*contractclient\s*\(\s*name\s*=\s*"([^"]+)"\s*\)\s*\]\s*'
        r'(?:pub(?:\s*\([^)]*\))?\s+)?trait\s+([A-Za-z_]\w*)\s*\{',
        re.S,
    )
    fn_re = re.compile(r"\bfn\s+([A-Za-z_]\w*)\s*\(([^)]*)\)(?:\s*->\s*([^;{]+))?", re.S)
    for pkg_name, crate_dir in crates:
        for rs in _collect_rs_files(crate_dir):
            text = _strip_comments(rs.read_text(errors="replace"))
            for m in attr_re.finditer(text):
                client_name, trait_name = m.group(1), m.group(2)
                brace_end = _find_matching_brace(text, m.end() - 1)
                body = text[m.end():brace_end]
                methods = {}
                for fm in fn_re.finditer(body):
                    fn_name = fm.group(1)
                    ret = (fm.group(3) or "()").strip()
                    methods[fn_name] = {
                        "return_type": ret,
                        "fallible": "Result<" in ret or "Result <" in ret,
                    }
                traits[client_name] = {
                    "client_name": client_name,
                    "trait": trait_name,
                    "crate": pkg_name,
                    "methods": methods,
                }
    return traits


def _discover_contractimports(metadata: dict | None, scan_report: dict, workspace: Path) -> dict[str, list[dict]]:
    """Map caller_pkg -> linked contractimport! rows."""
    by_pkg: dict[str, list[dict]] = {}
    if metadata:
        for row in contract_imports.link_imports(metadata):
            by_pkg.setdefault(row["importer"], []).append(row)
        return by_pkg
    for pkg_name, pkg_report in (scan_report.get("packages") or {}).items():
        rows = pkg_report.get("contract_imports") or []
        if rows:
            by_pkg[pkg_name] = list(rows)
    return by_pkg


def _extract_auth_entries_from_source(prefix_text: str) -> list[dict]:
    """Parse `authorize_as_current_contract` / `ContractContext { ... }` blocks preceding a call."""
    entries: list[dict] = []
    ctx_re = re.compile(r"ContractContext\s*\{")
    for m in ctx_re.finditer(prefix_text):
        end = _find_matching_brace(prefix_text, m.end() - 1)
        body = prefix_text[m.end():end]
        fields: dict[str, str] = {}
        for item in _split_top_level(body, ","):
            if ":" in item:
                k, v = item.split(":", 1)
                fields[k.strip()] = v.strip()
        raw_contract = fields.get("contract", "")
        raw_fn = fields.get("fn_name", "")
        raw_args = fields.get("args", "")
        contract_expr = raw_contract.removesuffix(".clone()").lstrip("&").strip() if raw_contract else "<unknown>"
        lit_fn = re.search(r'"([^"]+)"', raw_fn)
        fn_name = lit_fn.group(1) if lit_fn else (raw_fn or "<unknown>")
        args_list: list[str] = []
        if raw_args:
            tup = re.match(r"^\((.*)\)\.into_val", raw_args, flags=re.S)
            if tup:
                args_list = [
                    p.strip().removesuffix(".clone()").lstrip("&")
                    for p in _split_top_level(tup.group(1), ",")
                    if p.strip()
                ]
            else:
                args_list = [raw_args.splitlines()[0].strip()]
        entries.append({
            "contract": contract_expr,
            "fn_name": fn_name,
            "args": args_list,
        })
    return entries


def _parse_endpoint_bodies(source_text: str, active_features: set[str]) -> dict[str, dict]:
    """Extract {fn_name: {params, body, start_line, filtered_text}} from Rust source."""
    filtered = _filter_inactive_cfg_blocks(source_text, active_features)
    cleaned = _strip_comments(filtered)
    out: dict[str, dict] = {}
    fn_re = re.compile(r"\b(?:pub(?:\s*\([^)]*\))?\s+)?fn\s+([A-Za-z_]\w*)\s*\(")
    for m in fn_re.finditer(cleaned):
        name = m.group(1)
        paren_end = _find_matching_paren(cleaned, m.end() - 1)
        params_raw = cleaned[m.end():paren_end]
        rest = cleaned[paren_end + 1:]
        brace_match = re.match(r"^[^{;]*\{", rest, flags=re.S)
        if not brace_match:
            continue
        brace_open = paren_end + 1 + brace_match.end() - 1
        brace_end = _find_matching_brace(cleaned, brace_open)
        body = cleaned[brace_open + 1:brace_end]
        params: list[tuple[str, str]] = []
        for p in _split_top_level(params_raw, ","):
            if ":" in p:
                lhs, rhs = p.split(":", 1)
                pname = lhs.strip().removeprefix("mut ").strip()
                params.append((pname, rhs.strip()))
        start_line = cleaned.count("\n", 0, brace_open) + 1
        out[name] = {
            "params": params,
            "body": body,
            "start_line": start_line,
            "body_offset": brace_open + 1,
            "full_text": cleaned,
        }
    return out


def _origin_map(params: list[tuple[str, str]], body: str) -> dict[str, str]:
    """Infer variable origins ('arg', 'storage', 'self', 'constant') inside a function body."""
    origins: dict[str, str] = {}
    store_vars: set[str] = set()
    for pname, pty in params:
        if "Env" not in pty:
            origins[pname] = "arg"
    for raw_stmt in body.split(";"):
        stmt = re.sub(r"\s+", " ", raw_stmt).strip()
        m = re.search(r"\blet\s+(?:mut\s+)?([A-Za-z_]\w*)(?:\s*:[^=]+)?\s*=\s*(.+)$", stmt)
        if not m:
            continue
        var, rhs = m.group(1), m.group(2).strip()
        is_env_storage = bool(re.search(r"\b\w+\s*\.\s*storage\s*\(\s*\)", rhs))
        store_get_m = re.match(r"^([A-Za-z_]\w*)\s*\.\s*get\b", rhs)
        is_store_var_get = bool(store_get_m and store_get_m.group(1) in store_vars)
        if "current_contract_address" in rhs:
            origins[var] = "self"
        elif is_env_storage and ".get" not in rhs:
            store_vars.add(var)
        elif (is_env_storage and ".get" in rhs) or is_store_var_get:
            origins[var] = "storage"
        elif "from_str" in rhs or "from_string" in rhs:
            origins[var] = "constant"
        elif rhs.removesuffix(".clone()").lstrip("&") in origins:
            origins[var] = origins[rhs.removesuffix(".clone()").lstrip("&")]
    return origins


def _resolve_target_origin(
    target_var: str,
    origins: dict[str, str],
    params: list[tuple[str, str]],
    *,
    has_const_fn: bool = False,
) -> str:
    if target_var in origins:
        return origins[target_var]
    if target_var in {p[0] for p in params}:
        return "arg"
    if not target_var and has_const_fn:
        return "constant"
    return "computed"


def _is_target_validated(target_var: str, target_origin: str, prefix: str, origins: dict[str, str]) -> bool:
    if target_origin in ("storage", "self", "constant"):
        return True
    if not target_var or not re.fullmatch(r"[A-Za-z_]\w*", target_var):
        return False
    # Look for equality assertions/checks comparing `target_var` against a verified trusted-origin variable.
    trusted = {v for v, o in origins.items() if o in ("storage", "self", "constant")}
    eq_patterns = (
        re.compile(rf"\bassert!\s*\(\s*{re.escape(target_var)}\s*==\s*([A-Za-z_]\w*)"),
        re.compile(rf"\bassert!\s*\(\s*([A-Za-z_]\w*)\s*==\s*{re.escape(target_var)}"),
        re.compile(rf"\bassert_eq!\s*\(\s*{re.escape(target_var)}\s*,\s*([A-Za-z_]\w*)"),
        re.compile(rf"\bassert_eq!\s*\(\s*([A-Za-z_]\w*)\s*,\s*{re.escape(target_var)}"),
        re.compile(rf"\bassert_with_error!\s*\([^,]+,\s*{re.escape(target_var)}\s*==\s*([A-Za-z_]\w*)"),
        re.compile(rf"\bif\s+{re.escape(target_var)}\s*!=\s*([A-Za-z_]\w*)\s*\{{\s*(?:panic!|return\s+Err)"),
        re.compile(rf"\bif\s+([A-Za-z_]\w*)\s*!=\s*{re.escape(target_var)}\s*\{{\s*(?:panic!|return\s+Err)"),
    )
    for pat in eq_patterns:
        for m in pat.finditer(prefix):
            other = m.group(1)
            if other in trusted:
                return True
    return False


def _arm_aborts_or_propagates(arm_body: str) -> bool:
    return bool(
        re.search(r"\b(?:panic!|panic_with_error!|unreachable!)\s*\(", arm_body)
        or re.search(r"\bpanic_with_error\s*\(", arm_body)
        or re.search(r"\breturn\s+Err\s*\(", arm_body)
        or re.search(r"(?:^|\W)Err\s*\([^)]*\)\s*$", arm_body.strip())
        or arm_body.strip().endswith("?")
    )


def _split_match_arms(arms_text: str) -> list[tuple[str, str]]:
    """Split Rust `match` arms `pat => body` cleanly even when bodies use `{ ... }` without commas."""
    out: list[tuple[str, str]] = []
    n = len(arms_text)
    i = 0
    while i < n:
        while i < n and arms_text[i] in " \t\r\n,":
            i += 1
        if i >= n:
            break
        # Scan pattern up to top-level `=>`
        depth = 0
        in_str = False
        esc = False
        pat_start = i
        arrow_pos = -1
        while i < n - 1:
            ch = arms_text[i]
            if esc:
                esc = False
            elif ch == "\\" and in_str:
                esc = True
            elif ch == '"':
                in_str = not in_str
            elif not in_str:
                if ch in "([{":
                    depth += 1
                elif ch in ")]}":
                    depth = max(0, depth - 1)
                elif depth == 0 and arms_text[i : i + 2] == "=>":
                    arrow_pos = i
                    i += 2
                    break
            i += 1
        if arrow_pos < 0:
            break
        pat = arms_text[pat_start:arrow_pos].strip()
        while i < n and arms_text[i] in " \t\r\n":
            i += 1
        body_start = i
        if i < n and arms_text[i] == "{":
            body_end = _find_matching_brace(arms_text, i) + 1
            i = body_end
        else:
            depth = 0
            in_str = False
            esc = False
            while i < n:
                ch = arms_text[i]
                if esc:
                    esc = False
                elif ch == "\\" and in_str:
                    esc = True
                elif ch == '"':
                    in_str = not in_str
                elif not in_str:
                    if ch in "([{":
                        depth += 1
                    elif ch in ")]}":
                        if depth == 0:
                            break
                        depth -= 1
                    elif ch == "," and depth == 0:
                        break
                i += 1
            body_end = i
        out.append((pat, arms_text[body_start:body_end].strip()))
    return out


def _classify_try_return(lhs_var: str | None, suffix: str) -> str:
    """Classify how a `try_invoke_contract` / `try_*` return value is handled (fail-closed default)."""
    if lhs_var in (None, "_"):
        return "unchecked_ignored_try"
    if re.search(rf"\blet\s+_\s*=\s*{re.escape(lhs_var)}\s*;", suffix):
        return "unchecked_ignored_try"
    if re.search(rf"(?m)^\s*{re.escape(lhs_var)}\.ok\(\)\s*;", suffix):
        return "unchecked_ignored_try"
    if re.search(rf"\b{re.escape(lhs_var)}\s*\.\s*unwrap_or(?:_default)?\s*\(", suffix):
        return "unchecked_ignored_try"
    # Direct aborting unwrap/expect/? propagation
    if re.search(rf"\b{re.escape(lhs_var)}\s*\.\s*(?:unwrap|expect|unwrap_optimized)\s*\(", suffix):
        return "checked_try"
    if re.search(rf"\b{re.escape(lhs_var)}\s*\?", suffix):
        return "checked_try"
    # `match <lhs_var> { ... }`: verify EVERY error / wildcard arm aborts or propagates.
    m = re.search(rf"\bmatch\s+{re.escape(lhs_var)}\s*\{{", suffix)
    if m:
        end = _find_matching_brace(suffix, m.end() - 1)
        arms = _split_match_arms(suffix[m.end():end])
        if not arms:
            return "unchecked_ignored_try"
        saw_error_arm = False
        for pat, arm_body in arms:
            is_err_pat = ("Err" in pat) or pat.strip() == "_"
            if is_err_pat:
                saw_error_arm = True
                if not _arm_aborts_or_propagates(arm_body):
                    return "unchecked_ignored_try"
        return "checked_try" if saw_error_arm else "unchecked_ignored_try"
    # `if let Ok(...) = <lhs_var> { ... } else { ... }`: require aborting `else`.
    m_if_let = re.search(rf"\bif\s+let\s+(Ok\s*\([^)]*\)|Ok\s*\(\s*Ok\s*\([^)]*\)\s*\))\s*=\s*{re.escape(lhs_var)}\b", suffix)
    if m_if_let:
        brace_open = suffix.find("{", m_if_let.end())
        if brace_open >= 0:
            then_end = _find_matching_brace(suffix, brace_open)
            after_then = suffix[then_end + 1:].lstrip()
            if after_then.startswith("else"):
                else_open = after_then.find("{")
                if else_open >= 0:
                    else_end = _find_matching_brace(after_then, else_open)
                    if _arm_aborts_or_propagates(after_then[else_open + 1:else_end]):
                        return "checked_try"
        return "unchecked_ignored_try"
    # `if <lhs_var>.is_err() { ... }`: require aborting `then` block.
    m_err = re.search(rf"\bif\s+{re.escape(lhs_var)}\s*\.\s*is_err\s*\(\s*\)\s*\{{", suffix)
    if m_err:
        then_end = _find_matching_brace(suffix, m_err.end() - 1)
        if _arm_aborts_or_propagates(suffix[m_err.end():then_end]):
            return "checked_try"
        return "unchecked_ignored_try"
    return "unchecked_ignored_try"


def _resolve_workspace_callee(
    callee_ep: str,
    client_name: str | None,
    caller_pkg: str,
    caller_deps: set[str],
    client_traits: dict[str, dict],
    import_rows: list[dict],
    workspace_endpoints: dict[str, set[str]],
    caller_body: str,
) -> tuple[str, str | None, dict]:
    """Resolve (callee_kind, callee_pkg, meta) for a cross-contract call (unique match required)."""
    meta: dict = {}
    if client_name and client_name in client_traits:
        trait_info = client_traits[client_name]
        iface_crate = trait_info["crate"]
        meta["interface_crate"] = iface_crate
        meta["client_name"] = client_name
        candidates = [
            pkg for pkg, eps in workspace_endpoints.items()
            if pkg != caller_pkg and callee_ep in eps
        ]
        if len(candidates) == 1:
            return "workspace_contract", candidates[0], meta
        if len(candidates) > 1:
            prefer = [c for c in candidates if c in caller_deps]
            if len(prefer) == 1:
                return "workspace_contract", prefer[0], meta
            return "ambiguous_workspace_callee", None, {**meta, "candidate_callee_pkgs": candidates}

    ws_import_matches = []
    for row in import_rows:
        if row.get("callee_kind") == "workspace_contract" and row.get("callee_pkg"):
            cpkg = row["callee_pkg"]
            if callee_ep in workspace_endpoints.get(cpkg, set()) or callee_ep == "<dynamic>":
                ws_import_matches.append((cpkg, row.get("literal")))
        elif row.get("callee_kind") == "external_opaque_wasm":
            if client_name in ("Client", None):
                return "external_opaque_wasm", None, {"import_literal": row.get("literal")}
    if len(ws_import_matches) == 1:
        cpkg, lit = ws_import_matches[0]
        return "workspace_contract", cpkg, {"import_literal": lit}
    if len(ws_import_matches) > 1:
        return "ambiguous_workspace_callee", None, {**meta, "candidate_callee_pkgs": [c for c, _ in ws_import_matches]}

    if callee_ep and callee_ep != "<dynamic>":
        candidates = [
            pkg for pkg, eps in workspace_endpoints.items()
            if pkg != caller_pkg and callee_ep in eps
        ]
        if len(candidates) == 1:
            return "workspace_contract", candidates[0], meta
        if len(candidates) > 1:
            prefer = [c for c in candidates if c in caller_deps]
            if len(prefer) == 1:
                return "workspace_contract", prefer[0], meta
            return "ambiguous_workspace_callee", None, {**meta, "candidate_callee_pkgs": candidates}
    return "external_opaque_wasm", None, meta


def _llbc_cross_call_facts(scan_report: dict, pkg_name: str, ep_name: str) -> list[dict]:
    """Extract LLBC external/token call facts for `(pkg_name, ep_name)` when LLBC is available."""
    pkg_report = (scan_report.get("packages") or {}).get(pkg_name) or {}
    llbc_path = None
    for attempt in reversed(pkg_report.get("attempts") or ()):
        lean_p = attempt.get("lean")
        if lean_p:
            cand = Path(lean_p).parent.parent / "contract.llbc"
            if cand.is_file():
                llbc_path = cand
                break
        artifacts = attempt.get("artifacts") or {}
        if "contract.llbc" in artifacts and attempt.get("inventory"):
            cand = Path(attempt["inventory"]).parent / "contract.llbc"
            if cand.is_file():
                llbc_path = cand
                break
    if llbc_path is None or not llbc_path.is_file():
        return []
    try:
        raw = json.loads(llbc_path.read_text())
    except (OSError, ValueError):
        return []
    if not isinstance(raw, dict) or not isinstance(raw.get("translated"), dict):
        return []
    data = raw["translated"]
    prog = llbc_effects._Program(data)
    ep_row = next((e for e in pkg_report.get("endpoints") or () if e.get("name") == ep_name), None)
    llbc_id = None
    if ep_row:
        for ev in ep_row.get("evidence") or ():
            if isinstance(ev.get("llbc_id"), int):
                llbc_id = ev["llbc_id"]
                break
    if llbc_id is None:
        for fid, path in prog.paths.items():
            if prog.local(fid) and path.endswith(f"::{ep_name}") and "::invoke_raw" not in path:
                llbc_id = fid
                break
    if llbc_id is None:
        return []
    ep_ir = llbc_effects.endpoint(prog, llbc_id)
    facts: list[dict] = []
    for path in ep_ir.get("paths") or ():
        for eff in path.get("effects") or ():
            if eff.get("effect") in ("external_call", "token"):
                facts.append(eff)
    return facts


def discover_workspace_graph(scan_report: dict, workspace: Path) -> dict:
    """Discover cross-contract calls across a Soroban workspace (`srbl-cross-contract-graph-v1`)."""
    workspace = Path(workspace).resolve()
    metadata = None
    if (workspace / "Cargo.toml").is_file():
        try:
            metadata = project.cargo_metadata(workspace, workspace / "Cargo.toml")
        except (OSError, CheckError, ValueError):
            metadata = None

    packages_report = scan_report.get("packages") or {}
    client_traits = _discover_client_traits(metadata, workspace)
    imports_by_pkg = _discover_contractimports(metadata, scan_report, workspace)

    # Collect workspace endpoints per package (from scan ABI + source fallback).
    workspace_endpoints: dict[str, set[str]] = {}
    pkg_deps: dict[str, set[str]] = {}
    contracts: dict[str, dict] = {}

    for pkg_name, pkg_report in packages_report.items():
        proj = pkg_report.get("project") or {}
        manifest_rel = proj.get("contract") or f"{pkg_name}/Cargo.toml"
        manifest_path = (workspace / manifest_rel).resolve()
        crate_dir = manifest_path.parent
        src_rel = proj.get("source") or f"{pkg_name}/src/lib.rs"
        src_path = (workspace / src_rel).resolve()
        sdk_list = proj.get("sdk") or (pkg_report.get("sdk_selection") or {}).get("sdk") or []
        sdk_ver = sdk_list[0] if sdk_list else "unknown"
        shims = per_crate_shim_names(pkg_name, manifest_path)
        deps = {
            d.get("name")
            for d in (proj.get("dependencies") or ())
            if isinstance(d, dict) and d.get("name")
        }
        pkg_deps[pkg_name] = deps
        contracts[pkg_name] = {
            "crate_dir": str(crate_dir),
            "manifest_path": str(manifest_path),
            "source_path": str(src_path),
            "crate_ident": pkg_name.replace("-", "_"),
            "sdk": sdk_ver,
            "shim_pkg": shims["sdk_shim"],
            "oz_shim_pkg": shims["oz_shim"],
            "crate_ns": shims["crate_ns"],
            "uses_oz": bool(deps & (_OZ_CRATES | {"stellar-macros"})),
        }
        eps = {ep["name"] for ep in pkg_report.get("endpoints") or () if ep.get("name")}
        if not eps and src_path.is_file():
            eps = set(_parse_endpoint_bodies(src_path.read_text(errors="replace"), _crate_features(pkg_report)).keys())
        workspace_endpoints[pkg_name] = eps

    edges: list[dict] = []
    seen_edges: set[tuple[str, str, int, str]] = set()

    for caller_pkg, pkg_report in sorted(packages_report.items()):
        cinfo = contracts[caller_pkg]
        src_path = Path(cinfo["source_path"])
        crate_dir = Path(cinfo["crate_dir"])
        active_features = _crate_features(pkg_report)
        rs_files = _collect_rs_files(crate_dir) if crate_dir.is_dir() else ([src_path] if src_path.is_file() else [])
        parsed_fns: dict[str, tuple[Path, dict]] = {}
        for rs in rs_files:
            text = rs.read_text(errors="replace")
            for fn_name, info in _parse_endpoint_bodies(text, active_features).items():
                parsed_fns.setdefault(fn_name, (rs, info))

        ep_names = [ep["name"] for ep in pkg_report.get("endpoints") or () if ep.get("name")]
        if not ep_names:
            ep_names = sorted(parsed_fns.keys())

        caller_imports = imports_by_pkg.get(caller_pkg, [])
        caller_deps = pkg_deps.get(caller_pkg, set())

        for caller_ep in ep_names:
            llbc_facts = _llbc_cross_call_facts(scan_report, caller_pkg, caller_ep)
            if caller_ep not in parsed_fns:
                # Fallback solely from LLBC if source file wasn't matched.
                for idx, eff in enumerate(llbc_facts):
                    if eff.get("effect") == "token":
                        tok = eff.get("token")
                        origin = "arg" if isinstance(tok, dict) and "arg" in tok else "storage"
                        llbc_try = eff.get("return_checked")
                        ret_mode = (
                            "checked_try"
                            if (str(eff.get("method", "")).startswith("try_") and llbc_try is True)
                            else "unchecked_ignored_try"
                            if str(eff.get("method", "")).startswith("try_")
                            else "strict"
                        )
                        edges.append({
                            "id": f"xcall:{caller_pkg}::{caller_ep}:llbc_{idx}",
                            "caller_pkg": caller_pkg,
                            "caller_ep": caller_ep,
                            "callee_kind": "token_sac",
                            "callee_pkg": None,
                            "callee_ep": eff.get("method", "transfer"),
                            "call_mechanism": "token_client",
                            "target_origin": origin,
                            "target_validated": origin != "arg",
                            "auth_entries": [],
                            "return_handling": ret_mode,
                            "span": {"file": src_path.name, "line": 1},
                        })
                    elif eff.get("effect") == "external_call":
                        tgt = eff.get("contract")
                        origin = "arg" if isinstance(tgt, dict) and "arg" in tgt else "storage"
                        fn_term = eff.get("function")
                        callee_ep = fn_term.get("const", "<dynamic>") if isinstance(fn_term, dict) else "<dynamic>"
                        fallible = bool(eff.get("fallible"))
                        llbc_try = eff.get("return_checked")
                        ret_mode = (
                            "checked_try"
                            if (fallible and llbc_try is True)
                            else "unchecked_ignored_try"
                            if fallible
                            else "strict"
                        )
                        edges.append({
                            "id": f"xcall:{caller_pkg}::{caller_ep}:llbc_{idx}",
                            "caller_pkg": caller_pkg,
                            "caller_ep": caller_ep,
                            "callee_kind": "dynamic_unvalidated" if origin == "arg" else "external_opaque_wasm",
                            "callee_pkg": None,
                            "callee_ep": str(callee_ep),
                            "call_mechanism": "try_invoke_contract" if fallible else "invoke_contract",
                            "target_origin": origin,
                            "target_validated": origin != "arg",
                            "auth_entries": [],
                            "return_handling": ret_mode,
                            "span": {"file": src_path.name, "line": 1},
                        })
                continue

            rs_file, fn_info = parsed_fns[caller_ep]
            try:
                rel_file = rs_file.relative_to(workspace).as_posix()
            except ValueError:
                rel_file = rs_file.name
            body = fn_info["body"]
            origins = _origin_map(fn_info["params"], body)
            base_line = fn_info["start_line"]

            # 1. Detect raw `env.invoke_contract` / `env.try_invoke_contract`
            inv_re = re.compile(
                r"(?:let\s+(?:mut\s+)?([A-Za-z_]\w*|_)\s*(?::[^=]+)?=\s*)?"
                r"[A-Za-z_]\w*\s*\.\s*(try_invoke_contract|invoke_contract)(?:\s*::\s*<[^>]+>)?\s*\(",
                re.S,
            )
            for m in inv_re.finditer(body):
                lhs_var = m.group(1)
                method = m.group(2)
                call_paren_end = _find_matching_paren(body, m.end() - 1)
                raw_call_args = body[m.end():call_paren_end]
                call_args = _split_top_level(raw_call_args, ",")
                target_raw = call_args[0] if len(call_args) >= 1 else ""
                fn_raw = call_args[1] if len(call_args) >= 2 else ""
                target_var = target_raw.strip().lstrip("&").removesuffix(".clone()").strip()
                fn_lit = re.search(r'"([^"]+)"', fn_raw)
                callee_ep = fn_lit.group(1) if fn_lit else "<dynamic>"
                target_origin = _resolve_target_origin(target_var, origins, fn_info["params"], has_const_fn=bool(fn_lit))
                prefix = body[:m.start()]
                suffix = body[call_paren_end + 1:]
                line = base_line + body.count("\n", 0, m.start())
                validated = _is_target_validated(target_var, target_origin, prefix, origins)
                auth_entries = _extract_auth_entries_from_source(prefix)
                return_handling = _classify_try_return(lhs_var, suffix) if method == "try_invoke_contract" else "strict"

                callee_kind, callee_pkg, meta = _resolve_workspace_callee(
                    callee_ep, None, caller_pkg, caller_deps, client_traits, caller_imports, workspace_endpoints, body
                )
                candidate_pkg = callee_pkg
                if target_origin in ("arg", "computed") and not validated:
                    callee_kind = "dynamic_unvalidated"
                    callee_pkg = None

                dedup = (caller_pkg, caller_ep, line, callee_ep)
                if dedup in seen_edges:
                    continue
                seen_edges.add(dedup)
                edges.append({
                    "id": f"xcall:{caller_pkg}::{caller_ep}:L{line}",
                    "caller_pkg": caller_pkg,
                    "caller_ep": caller_ep,
                    "callee_kind": callee_kind,
                    "callee_pkg": callee_pkg,
                    **({"candidate_callee_pkg": candidate_pkg} if candidate_pkg and callee_pkg is None else {}),
                    "callee_ep": callee_ep,
                    "call_mechanism": method,
                    "target_origin": target_origin,
                    "target_expr": target_var,
                    "target_validated": validated,
                    "args": call_args[2:],
                    "auth_entries": auth_entries,
                    "return_handling": return_handling,
                    "span": {"file": rel_file, "line": line},
                    "has_post_call_write": bool(re.search(r"\.set\s*\(", suffix)),
                    "has_pre_call_read": bool(re.search(r"\.get\s*\(", prefix)),
                    "llbc_facts": llbc_facts,
                    **meta,
                })

            # 2. Detect `Client::new(&env, &addr).method(...)` or `let client = Client::new(...); client.method(...)`
            client_vars: dict[str, tuple[str, str]] = {}
            for cm in re.finditer(
                r"let\s+(?:mut\s+)?([A-Za-z_]\w*)\s*=\s*([A-Za-z_][\w:]*Client)\s*::\s*new\s*\(\s*[^,]+\s*,\s*([^)]+)\)",
                body,
            ):
                var_name, cls_path, addr_arg = cm.group(1), cm.group(2), cm.group(3)
                addr_var = addr_arg.strip().lstrip("&").removesuffix(".clone()").strip()
                client_vars[var_name] = (cls_path, addr_var)

            # Inline `FooClient::new(&env, &addr).method(...)`
            inline_client_re = re.compile(
                r"(?:let\s+(?:mut\s+)?([A-Za-z_]\w*|_)\s*(?::[^=]+)?=\s*)?"
                r"([A-Za-z_][\w:]*Client)\s*::\s*new\s*\(\s*[^,]+\s*,\s*([^)]+)\)\s*\.\s*([A-Za-z_]\w*)\s*\(",
                re.S,
            )
            for m in inline_client_re.finditer(body):
                lhs_var, cls_path, addr_arg, method_name = m.group(1), m.group(2), m.group(3), m.group(4)
                call_paren_end = _find_matching_paren(body, m.end() - 1)
                call_args = _split_top_level(body[m.end():call_paren_end], ",")
                target_var = addr_arg.strip().lstrip("&").removesuffix(".clone()").strip()
                prefix = body[:m.start()]
                suffix = body[call_paren_end + 1:]
                line = base_line + body.count("\n", 0, m.start())
                cls_short = cls_path.rsplit("::", 1)[-1]
                target_origin = _resolve_target_origin(target_var, origins, fn_info["params"])
                validated = _is_target_validated(target_var, target_origin, prefix, origins)
                auth_entries = _extract_auth_entries_from_source(prefix)
                is_try = method_name.startswith("try_")
                callee_ep = method_name[4:] if is_try else method_name
                return_handling = _classify_try_return(lhs_var, suffix) if is_try else "strict"

                if "token::" in cls_path or cls_short in ("TokenClient", "StellarAssetClient"):
                    callee_kind, callee_pkg, mechanism, meta = "token_sac", None, "token_client", {"client_class": cls_path}
                    candidate_pkg = None
                else:
                    callee_kind, callee_pkg, meta = _resolve_workspace_callee(
                        callee_ep, cls_short, caller_pkg, caller_deps, client_traits, caller_imports, workspace_endpoints, body
                    )
                    candidate_pkg = callee_pkg
                    mechanism = "contractimport" if any(
                        r.get("callee_pkg") == callee_pkg or cls_path.startswith(r.get("file", "").split(".")[0])
                        for r in caller_imports
                    ) and cls_short not in client_traits else "contractclient"
                    if target_origin in ("arg", "computed") and not validated:
                        callee_kind = "dynamic_unvalidated"
                        callee_pkg = None

                dedup = (caller_pkg, caller_ep, line, callee_ep)
                if dedup in seen_edges:
                    continue
                seen_edges.add(dedup)
                edges.append({
                    "id": f"xcall:{caller_pkg}::{caller_ep}:L{line}",
                    "caller_pkg": caller_pkg,
                    "caller_ep": caller_ep,
                    "callee_kind": callee_kind,
                    "callee_pkg": callee_pkg,
                    **({"candidate_callee_pkg": candidate_pkg} if candidate_pkg and callee_pkg is None else {}),
                    "callee_ep": callee_ep,
                    "call_mechanism": mechanism,
                    "target_origin": target_origin,
                    "target_expr": target_var,
                    "target_validated": validated,
                    "args": call_args,
                    "auth_entries": auth_entries,
                    "return_handling": return_handling,
                    "span": {"file": rel_file, "line": line},
                    "has_post_call_write": bool(re.search(r"\.set\s*\(", suffix)),
                    "has_pre_call_read": bool(re.search(r"\.get\s*\(", prefix)),
                    "llbc_facts": llbc_facts,
                    **meta,
                })

            # Variable-bound `client.method(...)`
            for var_name, (cls_path, target_var) in client_vars.items():
                var_call_re = re.compile(
                    rf"(?:let\s+(?:mut\s+)?([A-Za-z_]\w*|_)\s*(?::[^=]+)?=\s*)?"
                    rf"\b{re.escape(var_name)}\s*\.\s*([A-Za-z_]\w*)\s*\(",
                )
                for m in var_call_re.finditer(body):
                    lhs_var, method_name = m.group(1), m.group(2)
                    call_paren_end = _find_matching_paren(body, m.end() - 1)
                    call_args = _split_top_level(body[m.end():call_paren_end], ",")
                    prefix = body[:m.start()]
                    suffix = body[call_paren_end + 1:]
                    line = base_line + body.count("\n", 0, m.start())
                    cls_short = cls_path.rsplit("::", 1)[-1]
                    target_origin = _resolve_target_origin(target_var, origins, fn_info["params"])
                    validated = _is_target_validated(target_var, target_origin, prefix, origins)
                    auth_entries = _extract_auth_entries_from_source(prefix)
                    is_try = method_name.startswith("try_")
                    callee_ep = method_name[4:] if is_try else method_name
                    return_handling = _classify_try_return(lhs_var, suffix) if is_try else "strict"
                    if "token::" in cls_path or cls_short in ("TokenClient", "StellarAssetClient", "Client"):
                        if "token::" in cls_path or cls_short in ("TokenClient", "StellarAssetClient"):
                            callee_kind, callee_pkg, mechanism, meta = "token_sac", None, "token_client", {"client_class": cls_path}
                            candidate_pkg = None
                        else:
                            callee_kind, callee_pkg, meta = _resolve_workspace_callee(
                                callee_ep, cls_short, caller_pkg, caller_deps, client_traits, caller_imports, workspace_endpoints, body
                            )
                            candidate_pkg = callee_pkg
                            mechanism = "contractimport"
                    else:
                        callee_kind, callee_pkg, meta = _resolve_workspace_callee(
                            callee_ep, cls_short, caller_pkg, caller_deps, client_traits, caller_imports, workspace_endpoints, body
                        )
                        candidate_pkg = callee_pkg
                        mechanism = "contractclient"
                    if target_origin in ("arg", "computed") and not validated and callee_kind != "token_sac":
                        callee_kind = "dynamic_unvalidated"
                        callee_pkg = None
                    dedup = (caller_pkg, caller_ep, line, callee_ep)
                    if dedup in seen_edges:
                        continue
                    seen_edges.add(dedup)
                    edges.append({
                        "id": f"xcall:{caller_pkg}::{caller_ep}:L{line}",
                        "caller_pkg": caller_pkg,
                        "caller_ep": caller_ep,
                        "callee_kind": callee_kind,
                        "callee_pkg": callee_pkg,
                        **({"candidate_callee_pkg": candidate_pkg} if candidate_pkg and callee_pkg is None else {}),
                        "callee_ep": callee_ep,
                        "call_mechanism": mechanism,
                        "target_origin": target_origin,
                        "target_expr": target_var,
                        "target_validated": validated,
                        "args": call_args,
                        "auth_entries": auth_entries,
                        "return_handling": return_handling,
                        "span": {"file": rel_file, "line": line},
                        "has_post_call_write": bool(re.search(r"\.set\s*\(", suffix)),
                        "has_pre_call_read": bool(re.search(r"\.get\s*\(", prefix)),
                        "llbc_facts": llbc_facts,
                        **meta,
                    })

    return {
        "format": FORMAT,
        "workspace": str(workspace),
        "contracts": contracts,
        "client_traits": client_traits,
        "edges": edges,
    }


def _rewrite_dep_crate(
    dep_pkg: dict,
    dep_map: dict[str, dict],
    shims: dict[str, str],
    shim_dirs: dict[str, Path],
    rust_root: Path,
    deps_out: Path,
    visited: dict[str, Path],
) -> Path:
    """Create a per-crate-shim-wired Cargo wrapper for a workspace path dependency."""
    name = dep_pkg["name"]
    if name in visited:
        return visited[name]
    dest = deps_out / name.replace("-", "_")
    dest.mkdir(parents=True, exist_ok=True)
    visited[name] = dest

    lib_target = next(
        (t for t in dep_pkg["targets"] if {"lib", "rlib", "cdylib"} & set(t["crate_types"])),
        dep_pkg["targets"][0],
    )
    src_path = Path(lib_target["src_path"]).resolve()
    dep_lines = _render_rewritten_deps(
        dep_pkg, dep_map, shims, shim_dirs, rust_root, deps_out, dest, visited, active_features=()
    )
    toml_text = (
        "[package]\n"
        f'name = {json.dumps(name)}\n'
        'version = "0.1.0"\npublish = false\n'
        f'edition = {json.dumps(dep_pkg.get("edition", "2021"))}\n'
        "[lib]\n"
        f'name = {json.dumps(lib_target["name"].replace("-", "_"))}\n'
        f'path = {json.dumps(os.path.relpath(src_path, dest))}\n'
        "[dependencies]\n"
        + "\n".join(dep_lines)
        + "\n"
    )
    (dest / "Cargo.toml").write_text(toml_text)
    return dest


def _render_rewritten_deps(
    pkg: dict,
    pkg_by_name: dict[str, dict],
    shims: dict[str, str],
    shim_dirs: dict[str, Path],
    rust_root: Path,
    deps_out: Path,
    manifest_dir: Path,
    visited: dict[str, Path],
    *,
    active_features: tuple[str, ...] | list[str] = (),
) -> list[str]:
    deps = [
        dep for dep in pkg.get("dependencies", [])
        if dep.get("kind") not in ("dev", "build") and dep.get("target") is None
    ]
    enabled_opt = project._active_optional_deps(pkg, active_features)
    dep_lines: list[str] = []
    seen_keys: set[str] = set()
    saw_macros = False
    for dep in deps:
        dep_name = dep["name"]
        dep_key = dep.get("rename") or dep_name
        if dep_name.startswith("cvlr") and dep_key not in enabled_opt and dep_name not in enabled_opt:
            continue
        if dep.get("optional") and dep_key not in enabled_opt and dep_name not in enabled_opt:
            continue
        if dep_key in seen_keys:
            continue
        seen_keys.add(dep_key)
        if dep_name == "soroban-sdk":
            rel = os.path.relpath(shim_dirs["sdk"], manifest_dir)
            dep_lines.append(
                f'{json.dumps(dep_key)} = {{ package = {json.dumps(shims["sdk_shim"])}, path = {json.dumps(rel)} }}'
            )
        elif dep_name == "stellar-macros":
            saw_macros = True
            rel = os.path.relpath(rust_root / "stellar-macros-aeneas-shim", manifest_dir)
            dep_lines.append(
                f'{json.dumps(dep_key)} = {{ package = "stellar-macros-aeneas-shim", path = {json.dumps(rel)} }}'
            )
        elif dep_name in _OZ_CRATES:
            rel = os.path.relpath(shim_dirs["oz"], manifest_dir)
            dep_lines.append(
                f'{json.dumps(dep_key)} = {{ package = {json.dumps(shims["oz_shim"])}, path = {json.dumps(rel)} }}'
            )
        elif dep_name == "soroban-fixed-point-math" and (rust_root / "fixed-point-math-1.3.0").is_dir():
            rel = os.path.relpath(shim_dirs["fpm"], manifest_dir)
            dep_lines.append(
                f'{json.dumps(dep_key)} = {{ package = {json.dumps(shims["fpm_shim"])}, path = {json.dumps(rel)} }}'
            )
        elif dep.get("path") and dep_name in pkg_by_name:
            dep_dir = _rewrite_dep_crate(pkg_by_name[dep_name], pkg_by_name, shims, shim_dirs, rust_root, deps_out, visited)
            rel = os.path.relpath(dep_dir, manifest_dir)
            parts = [f"path = {json.dumps(rel)}"]
            if dep.get("rename"):
                parts.insert(0, f'package = {json.dumps(dep_name)}')
            dep_lines.append(f'{json.dumps(dep_key)} = {{ {", ".join(parts)} }}')
        elif dep.get("path"):
            rel = os.path.relpath(dep["path"], manifest_dir)
            parts = [f"path = {json.dumps(rel)}"]
            if dep.get("rename"):
                parts.insert(0, f'package = {json.dumps(dep_name)}')
            dep_lines.append(f'{json.dumps(dep_key)} = {{ {", ".join(parts)} }}')
        else:
            parts = [f'version = {json.dumps(dep.get("req") or "*")}']
            if dep.get("rename"):
                parts.insert(0, f'package = {json.dumps(dep_name)}')
            if dep.get("features"):
                parts.append(f'features = {json.dumps(dep["features"])}')
            if dep.get("uses_default_features") is False:
                parts.append("default-features = false")
            dep_lines.append(f'{json.dumps(dep_key)} = {{ {", ".join(parts)} }}')
    if saw_macros and "stellar-oz-aeneas-shim" not in seen_keys:
        rel = os.path.relpath(shim_dirs["oz"], manifest_dir)
        dep_lines.append(
            f'"stellar-oz-aeneas-shim" = {{ package = {json.dumps(shims["oz_shim"])}, path = {json.dumps(rel)} }}'
        )
    return dep_lines


def _in_heavy_slot() -> bool:
    """Return True when this process already executes inside an acquired `heavy.sh` slot."""
    fd_dir = Path("/proc/self/fd")
    if fd_dir.is_dir():
        try:
            for entry in fd_dir.iterdir():
                try:
                    if "heavy-slot-" in os.readlink(entry):
                        return True
                except OSError:
                    continue
        except OSError:
            pass
    pid = os.getppid()
    for _ in range(32):
        if pid <= 1:
            break
        proc_dir = Path(f"/proc/{pid}")
        try:
            cmdline = (proc_dir / "cmdline").read_bytes()
        except OSError:
            break
        if any(tok == b"heavy.sh" or tok.endswith(b"/heavy.sh") for tok in cmdline.split(b"\x00") if tok):
            return True
        try:
            stat = (proc_dir / "stat").read_text(errors="replace")
        except OSError:
            break
        rparen = stat.rfind(")")
        if rparen < 0:
            break
        rest = stat[rparen + 2 :].split()
        if len(rest) < 2:
            break
        try:
            next_pid = int(rest[1])
        except ValueError:
            break
        if next_pid == pid:
            break
        pid = next_pid
    return False


def _run_tool(argv: list[str], cwd: Path, log: Path, *, env: dict[str, str], timeout: int, use_heavy: bool) -> None:
    tool_env = dict(env)
    tool_env.setdefault("RUSTC_WRAPPER", "")
    cmd = (
        [str(_HEAVY_SH), *map(str, argv)]
        if (use_heavy and _HEAVY_SH.is_file() and not _in_heavy_slot())
        else list(map(str, argv))
    )
    run(cmd, cwd, log, env=tool_env, timeout=timeout)


def extract_contract_crate(
    pkg_name: str,
    workspace: Path,
    lean_lib: Path,
    out_dir: Path,
    *,
    features: tuple[str, ...] | list[str] = (),
    timeout: int = 600,
    use_heavy: bool = True,
    shims: dict[str, str] | None = None,
    lean_dest: Path | None = None,
) -> dict:
    """Extract a single contract crate using collision-free per-crate Cargo wrappers and Aeneas `-namespace`/`-subdir`."""
    workspace = Path(workspace).resolve()
    lean_lib = Path(lean_lib).resolve()
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    bridge, shim = project.bridge_paths(lean_lib)
    rust_root = shim.parent

    metadata = project.cargo_metadata(workspace, workspace / "Cargo.toml")
    member_ids = set(metadata.get("workspace_members") or ())
    pkg_by_name = {p["name"]: p for p in metadata["packages"] if p["id"] in member_ids}
    require(pkg_name in pkg_by_name, f"unknown workspace contract crate {pkg_name!r}")
    pkg = pkg_by_name[pkg_name]
    target = next((t for t in pkg["targets"] if "cdylib" in t["crate_types"]), pkg["targets"][0])
    manifest_path = Path(pkg["manifest_path"]).resolve()
    src_path = Path(target["src_path"]).resolve()

    shims = shims or per_crate_shim_names(pkg_name, manifest_path)
    _assert_no_shim_collisions([shims])

    shims_root = out_dir / "shims"
    sdk_dir = shims_root / "sdk"
    oz_dir = shims_root / "oz"
    fpm_dir = shims_root / "fpm"
    crate_dir = out_dir / "crate"
    deps_dir = out_dir / "deps"
    for d in (sdk_dir, oz_dir, fpm_dir, crate_dir, deps_dir):
        d.mkdir(parents=True, exist_ok=True)

    # 1. Per-crate soroban-sdk wrapper manifest
    sdk_toml = (
        "[package]\n"
        f'name = {json.dumps(shims["sdk_shim"])}\n'
        'version = "0.1.0"\nedition = "2021"\npublish = false\n\n'
        "[lib]\n"
        f'path = {json.dumps(str((shim / "src/lib.rs").resolve()))}\n\n'
        "[dependencies]\n"
        f'soroban-sdk-aeneas-macros = {{ path = {json.dumps(str((rust_root / "soroban-sdk-aeneas-macros").resolve()))} }}\n'
    )
    (sdk_dir / "Cargo.toml").write_text(sdk_toml)

    # 2. Per-crate stellar-oz wrapper wired to the per-crate SDK wrapper
    oz_src = (rust_root / "stellar-oz-aeneas-shim/src/lib.rs").resolve()
    oz_toml = (
        "[package]\n"
        f'name = {json.dumps(shims["oz_shim"])}\n'
        'version = "0.1.0"\nedition = "2021"\npublish = false\n\n'
        "[lib]\n"
        f'path = {json.dumps(str(oz_src))}\n\n'
        "[dependencies]\n"
        f'soroban-sdk-aeneas-shim = {{ package = {json.dumps(shims["sdk_shim"])}, path = "../sdk" }}\n'
        f'stellar-macros-aeneas-shim = {{ path = {json.dumps(str((rust_root / "stellar-macros-aeneas-shim").resolve()))} }}\n'
    )
    (oz_dir / "Cargo.toml").write_text(oz_toml)

    # 3. Per-crate fixed-point-math wrapper wired to the per-crate SDK wrapper
    fpm_src = (rust_root / "fixed-point-math-1.3.0/src/lib.rs").resolve()
    fpm_toml = (
        "[package]\n"
        f'name = {json.dumps(shims["fpm_shim"])}\n'
        'version = "1.3.0"\nedition = "2021"\npublish = false\n\n'
        "[lib]\n"
        f'path = {json.dumps(str(fpm_src))}\n\n'
        "[dependencies]\n"
        f'soroban-sdk = {{ package = {json.dumps(shims["sdk_shim"])}, path = "../sdk" }}\n'
    )
    (fpm_dir / "Cargo.toml").write_text(fpm_toml)

    shim_dirs = {"sdk": sdk_dir, "oz": oz_dir, "fpm": fpm_dir}
    visited_deps: dict[str, Path] = {}
    dep_lines = _render_rewritten_deps(
        pkg, pkg_by_name, shims, shim_dirs, rust_root, deps_dir, crate_dir, visited_deps, active_features=features
    )

    # Stage source directory inside `crate_dir` and rewrite relative `contractimport!(file = "...")`
    # paths against the original crate manifest directory so Charon runs from `crate_dir` cleanly.
    orig_crate_dir = manifest_path.parent
    staged_src_root = crate_dir / "src"
    if (orig_crate_dir / "src").is_dir():
        if staged_src_root.exists():
            shutil.rmtree(staged_src_root)
        shutil.copytree(orig_crate_dir / "src", staged_src_root, symlinks=True)
        ci_path_re = re.compile(r'(contractimport!\s*\(\s*file\s*=\s*)"([^"]+)"')
        for rs_file in staged_src_root.rglob("*.rs"):
            rs_text = rs_file.read_text(errors="replace")
            if "contractimport!" not in rs_text:
                continue
            def _rewrite_ci(match: re.Match) -> str:
                raw_rel = match.group(2)
                if Path(raw_rel).is_absolute():
                    return match.group(0)
                abs_wasm = (orig_crate_dir / raw_rel).resolve()
                return f'{match.group(1)}{json.dumps(str(abs_wasm))}'
            rs_file.write_text(ci_path_re.sub(_rewrite_ci, rs_text))
        try:
            staged_lib = staged_src_root / src_path.relative_to(orig_crate_dir / "src")
        except ValueError:
            staged_lib = staged_src_root / src_path.name
            shutil.copy2(src_path, staged_lib)
    else:
        staged_lib = src_path

    # Preserve declared package features so feature-gated variants extract faithfully.
    orig_toml = tomllib.loads(manifest_path.read_text())
    feat_table = orig_toml.get("features") or {}
    feat_lines = ["[features]"] + [f"{k} = {json.dumps(v)}" for k, v in feat_table.items()] if feat_table else []

    audit_toml = "\n".join([
        "[package]",
        f'name = {json.dumps(pkg_name + "-srbl-audit")}',
        'version = "0.1.0"',
        "publish = false",
        f'edition = {json.dumps(pkg.get("edition", "2021"))}',
        "",
        "[lib]",
        f'name = {json.dumps(target["name"].replace("-", "_"))}',
        f'path = {json.dumps(os.path.relpath(staged_lib, crate_dir))}',
        "",
        *feat_lines,
        "",
        "[dependencies]",
        *dep_lines,
        "",
        "[workspace]",
        "",
    ])
    (crate_dir / "Cargo.toml").write_text(audit_toml)

    charon, aeneas = binaries()
    env = dict(os.environ, RUSTC_WRAPPER="", CARGO_NET_OFFLINE="true")
    llbc = out_dir / "contract.llbc"
    lean_root = Path(lean_dest).resolve() if lean_dest is not None else (out_dir / "lean")
    lean_root.mkdir(parents=True, exist_ok=True)
    crate_ns = shims["crate_ns"]

    cargo_flags = ["--offline"]
    if features:
        cargo_flags.extend(["--features", ",".join(features)])

    _run_tool(
        [charon, "cargo", "--preset=aeneas", "--dest-file", str(llbc), "--", *cargo_flags],
        crate_dir,
        out_dir / "charon.log",
        env=env,
        timeout=timeout,
        use_heavy=use_heavy,
    )
    require(llbc.is_file(), f"Charon did not produce {llbc}")
    rewrite = diverging_calls.terminate(llbc)

    aeneas_cmd = [
        aeneas,
        "-backend",
        "lean",
        "-abort-on-error",
        "-dest",
        str(lean_root),
        "-subdir",
        crate_ns,
        "-namespace",
        crate_ns,
        "-split-files",
        str(llbc),
    ]
    try:
        _run_tool(aeneas_cmd, out_dir, out_dir / "aeneas.log", env=env, timeout=timeout, use_heavy=use_heavy)
    except CheckError:
        candidate = out_dir / "contract.lower.tmp.llbc"
        shutil.copy2(llbc, candidate)
        if llbc_lower.lower(candidate):
            shutil.move(str(candidate), str(llbc))
            llbc.with_name(diverging_calls.ORIGINAL).unlink(missing_ok=True)
            llbc.with_name(diverging_calls.RECORD).unlink(missing_ok=True)
            rewrite = diverging_calls.terminate(llbc)
            _run_tool(aeneas_cmd, out_dir, out_dir / "aeneas.log", env=env, timeout=timeout, use_heavy=use_heavy)
        else:
            candidate.unlink(missing_ok=True)
            raise

    module_dir = lean_root / crate_ns
    generated_files = {
        stem: module_dir / f"{stem}.lean"
        for stem in ("TypesExternal_Template", "Types", "FunsExternal_Template", "Funs")
    }
    for stem, fpath in generated_files.items():
        require(fpath.is_file(), f"Aeneas did not generate {stem}.lean in {module_dir}")

    combined_generated = "\n".join(fpath.read_text() for fpath in generated_files.values())
    if re.search(r"(?<![A-Za-z0-9_])soroban_sdk_aeneas_shim\.", combined_generated):
        raise CheckError(f"{pkg_name}: un-renamed soroban_sdk_aeneas_shim reference remained in {module_dir}")

    provenance = {
        "format": EXTRACTION_FORMAT,
        "package": pkg_name,
        "crate_ns": crate_ns,
        "shims": shims,
        "features": list(features),
        "wrapper_manifests_sha256": {
            "sdk": digest(sdk_dir / "Cargo.toml"),
            "oz": digest(oz_dir / "Cargo.toml"),
            "fpm": digest(fpm_dir / "Cargo.toml"),
            "crate": digest(crate_dir / "Cargo.toml"),
        },
        "shared_shim_sha256": {
            "soroban_sdk_shim": digest(shim / "src/lib.rs"),
            "soroban_sdk_macros": digest(rust_root / "soroban-sdk-aeneas-macros/src/lib.rs"),
            "stellar_oz_shim": digest(oz_src),
        },
        "llbc_sha256": digest(llbc),
        "llbc_rewrite": diverging_calls.summarize(rewrite) if rewrite else None,
        "lean_sha256": {stem: digest(fpath) for stem, fpath in generated_files.items()},
    }
    write_json(out_dir / "provenance.json", provenance)
    return {
        "package": pkg_name,
        "crate_ns": crate_ns,
        "sdk_shim": shims["sdk_shim"],
        "oz_shim": shims["oz_shim"],
        "module_dir": str(module_dir),
        "llbc": str(llbc),
        "provenance": provenance,
    }


def extract_workspace_pair(
    caller_pkg: str,
    callee_pkg: str | None,
    workspace: Path,
    lean_lib: Path,
    out_dir: Path,
    *,
    caller_features: tuple[str, ...] | list[str] = (),
    callee_features: tuple[str, ...] | list[str] = (),
    timeout: int = 600,
    use_heavy: bool = True,
) -> dict:
    """Extract caller and callee crates with disjoint per-crate Cargo wrappers into one Lean root."""
    workspace = Path(workspace).resolve()
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    lean_dest = out_dir / "lean"
    lean_dest.mkdir(parents=True, exist_ok=True)

    metadata = project.cargo_metadata(workspace, workspace / "Cargo.toml")
    member_ids = set(metadata.get("workspace_members") or ())
    pkg_by_name = {p["name"]: p for p in metadata["packages"] if p["id"] in member_ids}
    require(caller_pkg in pkg_by_name, f"unknown caller crate {caller_pkg!r}")
    caller_shims = per_crate_shim_names(caller_pkg, Path(pkg_by_name[caller_pkg]["manifest_path"]).resolve())
    all_shims = [caller_shims]
    callee_shims = None
    if callee_pkg is not None:
        require(callee_pkg in pkg_by_name, f"unknown callee crate {callee_pkg!r}")
        callee_shims = per_crate_shim_names(callee_pkg, Path(pkg_by_name[callee_pkg]["manifest_path"]).resolve())
        all_shims.append(callee_shims)
    _assert_no_shim_collisions(all_shims)

    caller_res = extract_contract_crate(
        caller_pkg,
        workspace,
        lean_lib,
        out_dir / "caller",
        features=caller_features,
        timeout=timeout,
        use_heavy=use_heavy,
        shims=caller_shims,
        lean_dest=lean_dest,
    )
    callee_res = None
    if callee_pkg is not None:
        callee_res = extract_contract_crate(
            callee_pkg,
            workspace,
            lean_lib,
            out_dir / "callee",
            features=callee_features,
            timeout=timeout,
            use_heavy=use_heavy,
            shims=callee_shims,
            lean_dest=lean_dest,
        )
    pair = {
        "format": "srbl-workspace-pair-v1",
        "caller": caller_res,
        "callee": callee_res,
        "lean_dest": str(lean_dest),
        "provenance_sha256": fingerprint({
            "caller": caller_res["provenance"],
            "callee": callee_res["provenance"] if callee_res else None,
        }),
    }
    write_json(out_dir / "pair.json", pair)
    return pair
