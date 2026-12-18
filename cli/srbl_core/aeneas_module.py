"""Uniform parametric SDK elaboration for Aeneas-generated Lean modules.

Aeneas external templates (`TypesExternal_Template.lean` and
`FunsExternal_Template.lean`) emit `axiom` declarations for every external Rust
type and function. Importing those axioms directly violates the standard-axiom
gate (`propext`, `Classical.choice`, `Quot.sound`).

This module elaborates one or more Aeneas module directories without any
`axiom` declarations:
- Every `axiom T ... : Type` becomes a nominal `inductive T ... where | token : Nat → T ...`.
- Every `axiom op ...` becomes a method on `class <Ns>SDK` with an `abbrev`
  projection `[s : <Ns>SDK]`.
- `Funs.lean` is enclosed in `section ... variable [<Ns>SDK] ... end` so every
  extracted Rust function is parametric in the SDK implementation.
- Theorems are wrapped with `#audit_local_soroban_theorem`,
  `#emit_soroban_theorem_type`, and `#assert_module_standard_axioms`.
"""

from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

from . import lean_env
from .evidence import fingerprint
from .execution import CheckError, digest, require, run
from .lean import PROOF_FILE, statement_hashes
from .manifest import IDENT

TEMPLATE_FILES = ("TypesExternal_Template", "Types", "FunsExternal_Template", "Funs")
HASH_KEYS = ("types_external_sha256", "types_sha256", "funs_external_sha256", "funs_sha256")

_FORBIDDEN_LEAN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|run_cmd|run_tac|"
    r"elab|macro|initialize|implemented_by|extern|partial|set_option\s+debug)\b"
    r"|#(?:eval|print|audit|assert|emit|check)|SRBL_THEOREM_TYPE"
)


@dataclass(frozen=True)
class ElaboratedModule:
    """Self-contained, axiom-free Lean elaboration of one or more Aeneas crates."""

    crate_ns: str
    modules: tuple[tuple[str, str], ...]
    sdk_classes: dict[str, str]
    sdk_ops: dict[str, tuple[dict, ...]]
    external_types: tuple[dict, ...]
    namespaces: tuple[str, ...]
    prelude: str
    prelude_sha256: str
    digests: dict[str, dict[str, str]]
    binders: dict[str, dict[str, tuple[str, ...]]]
    assumptions: tuple[str, ...] = ()

    def sdk_class(self, crate_ns: str | None = None) -> str:
        key = crate_ns or self.crate_ns
        require(key in self.sdk_classes, f"unknown elaborated crate namespace {key!r}")
        return self.sdk_classes[key]

    def ops_for(self, crate_ns: str | None = None) -> tuple[dict, ...]:
        key = crate_ns or self.crate_ns
        require(key in self.sdk_ops, f"unknown elaborated crate namespace {key!r}")
        return self.sdk_ops[key]

    def binder_header(self, crate_ns: str | None = None, *, var: str = "host") -> str:
        cls = self.sdk_class(crate_ns)
        return f"[{var} : {cls}]"


def _hash(text: str) -> str:
    return sha256(text.encode()).hexdigest()


def _strip_comments(text: str) -> str:
    return re.sub(r"/--.*?-/", "", text, flags=re.S)


def _sdk_class_name(crate_ns: str) -> str:
    require(isinstance(crate_ns, str) and bool(crate_ns.strip()), "expected non-empty crate_ns")
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", crate_ns.strip()) if p]
    require(parts, f"invalid crate_ns {crate_ns!r}")
    stem = "".join(p[0].upper() + p[1:] if p else "" for p in parts)
    if not stem[0].isalpha():
        stem = "Crate" + stem
    if not stem.endswith("SDK"):
        stem += "SDK"
    require(re.fullmatch(r"[A-Za-z_]\w*", stem) is not None, f"invalid SDK class name {stem!r}")
    return stem


def _split_binders(params: str) -> tuple[list[str], list[str]]:
    """Parse Lean parameter binders like `(K V : Type _) (N : Std.Usize)`."""
    binders = re.findall(r"\(([^()]+)\)", params)
    clauses: list[str] = []
    names: list[str] = []
    for raw in binders:
        require(":" in raw, f"unsupported external type binder ({raw})")
        lhs, rhs = raw.split(":", 1)
        lhs_names = lhs.split()
        rhs_norm = " ".join(rhs.split())
        require(
            lhs_names
            and all(re.fullmatch(r"[A-Za-z_]\w*", n) for n in lhs_names)
            and re.fullmatch(r"(?:Type(?:\s+_|(?:\s+\d+))?|[A-Za-z_][\w.]*)", rhs_norm),
            f"unsupported external type binder ({raw})",
        )
        clauses.append(f" ({' '.join(lhs_names)} : {rhs_norm})")
        names.extend(lhs_names)
    return clauses, names


def _parse_external_types(types_template: str) -> list[dict]:
    """Parse every `axiom` in TypesExternal_Template.lean into nominal inductive decls."""
    cleaned = _strip_comments(types_template)
    # Remove @[...] attribute lines/blocks preceding axioms.
    stripped = re.sub(r"@\[[^\]]*\]\s*", "", cleaned, flags=re.S)
    declared = len(re.findall(r"^\s*axiom\b", stripped, re.M))
    entries: list[dict] = []
    pattern = re.compile(
        r"^\s*axiom\s+(\S+)((?:\s*\([^()]*\))*)\s*:\s*(Type(?:\s+_|(?:\s+\d+))?)\s*$",
        re.M,
    )
    for match in pattern.finditer(stripped):
        name, params, sort_expr = match.groups()
        clauses, arg_names = _split_binders(params)
        param_str = "".join(clauses)
        result = " ".join([name, *arg_names])
        sort_clean = " ".join(sort_expr.split())
        suffix = f" : {sort_clean}" if sort_clean != "Type" else ""
        decl = f"inductive {name}{param_str}{suffix} where\n  | token : Nat → {result}"
        entries.append(dict(name=name, params=param_str, decl=decl))
    require(len(entries) == declared, f"unsupported external type in TypesExternal_Template.lean ({len(entries)}/{declared})")
    return entries


def _signature_param_names(signature: str) -> list[str]:
    """Extract parameter binder names before the top-level `:` of a Lean axiom signature."""
    depth = 0
    prefix_end = len(signature)
    for idx, ch in enumerate(signature):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            prefix_end = idx
            break
    prefix = signature[:prefix_end]
    names: list[str] = []
    anon_idx = 0
    close_map = {"(": ")", "{": "}", "[": "]"}
    i = 0
    while i < len(prefix):
        ch = prefix[i]
        if ch in close_map:
            open_ch, close_ch = ch, close_map[ch]
            j = i + 1
            bdepth = 1
            while j < len(prefix) and bdepth > 0:
                if prefix[j] == open_ch:
                    bdepth += 1
                elif prefix[j] == close_ch:
                    bdepth -= 1
                j += 1
            inner = prefix[i + 1 : j - 1]
            if ":" in inner:
                lhs, _ = inner.split(":", 1)
                for ident in lhs.split():
                    if ident == "_":
                        names.append(f"_arg{anon_idx}")
                        anon_idx += 1
                    elif re.fullmatch(r"[A-Za-z_]\w*", ident):
                        names.append(ident)
            elif open_ch == "[" and inner.strip():
                names.append(f"_arg{anon_idx}")
                anon_idx += 1
            i = j
        else:
            i += 1
    return names


def _normalize_anon_binders(signature: str) -> str:
    """Replace `(_ : ...)` and unnamed `[...]` binders in external op signatures with `_argN`."""
    depth = 0
    prefix_end = len(signature)
    for idx, ch in enumerate(signature):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            prefix_end = idx
            break
    prefix = signature[:prefix_end]
    out: list[str] = []
    anon_idx = 0
    close_map = {"(": ")", "{": "}", "[": "]"}
    i = 0
    while i < len(prefix):
        ch = prefix[i]
        if ch in close_map:
            open_ch, close_ch = ch, close_map[ch]
            j = i + 1
            bdepth = 1
            while j < len(prefix) and bdepth > 0:
                if prefix[j] == open_ch:
                    bdepth += 1
                elif prefix[j] == close_ch:
                    bdepth -= 1
                j += 1
            inner = prefix[i + 1 : j - 1]
            if ":" in inner:
                lhs, rhs = inner.split(":", 1)
                new_lhs = []
                for ident in lhs.split():
                    if ident == "_":
                        new_lhs.append(f"_arg{anon_idx}")
                        anon_idx += 1
                    else:
                        new_lhs.append(ident)
                out.append(f"{open_ch}{' '.join(new_lhs)} :{rhs}{close_ch}")
            elif open_ch == "[" and inner.strip():
                out.append(f"[_arg{anon_idx} : {inner.strip()}]")
                anon_idx += 1
            else:
                out.append(prefix[i:j])
            i = j
        else:
            out.append(ch)
            i += 1
    return "".join(out) + signature[prefix_end:]


def _parse_external_funs(funs_template: str) -> tuple[list[str], list[dict]]:
    """Parse `open` statements and every `axiom` in FunsExternal_Template.lean."""
    cleaned = _strip_comments(funs_template)
    stripped = re.sub(r"@\[[^\]]*\]\s*", "", cleaned, flags=re.S)
    opens = [
        m.group(1)
        for m in re.finditer(r"^\s*open\s+(\S+)\s*$", stripped, re.M)
        if m.group(1) != "Aeneas"
    ]
    declared = len(re.findall(r"^\s*axiom\b", stripped, re.M))
    ops: list[dict] = []
    block_re = re.compile(
        r"^\s*axiom\s+(\S+)(.*?)(?=\n\s*(?:axiom|end|section|namespace|open)\b|\Z)",
        re.M | re.S,
    )
    for index, match in enumerate(block_re.finditer(stripped)):
        name, raw_sig = match.groups()
        signature = " ".join(raw_sig.split()).replace("Type _", "Type")
        require(":" in signature, f"malformed external function axiom {name}")
        # Fix missing parentheses emitted by Aeneas for FnOnce callback traits.
        if name.endswith("CoreOpsFunctionFnOnceTupleTU.call_once"):
            signature = signature.replace(
                ": T → Result U → T → Result U",
                ": (T → Result U) → T → Result U",
            )
        signature = _normalize_anon_binders(signature)
        params = _signature_param_names(signature)
        ops.append(dict(index=index, name=name, signature=signature, params=params))
    require(len(ops) == declared, f"unsupported external function in FunsExternal_Template.lean ({len(ops)}/{declared})")
    return opens, ops


def _dedupe_parent_clauses(block: str) -> str:
    def _sub(match):
        items = re.findall(r'"([^"]+)"', match.group(2))
        seen: dict[str, int] = {}
        renamed = []
        for item in items:
            n = seen.get(item, 0)
            seen[item] = n + 1
            renamed.append(json.dumps(item if n == 0 else f"{item}_{n}"))
        return f"{match.group(1)}{', '.join(renamed)}{match.group(3)}"

    return re.sub(r"(\(parentClauses\s*:=\s*\[)(.*?)(\]\))", _sub, block, flags=re.S)


def _dedupe_struct_fields(text: str) -> str:
    """Deduplicate repeated field names emitted by Aeneas inside `structure` and struct literals."""
    text = _dedupe_parent_clauses(text)
    lines = text.splitlines(keepends=True)
    out: list[str] = []
    in_struct = False
    struct_seen: dict[str, int] = {}
    brace_stack: list[dict[str, int]] = []
    struct_start = re.compile(r"^\s*(?:structure|class)\b")
    struct_field = re.compile(r"^(\s+)([A-Za-z_]\w*)(\s*:(?!=)\s*.*)$")
    lit_field = re.compile(r"^(\s+)([A-Za-z_]\w*|«[^»]+»)(\s*:=\s*.*)$")
    decl_end = re.compile(r"^\s*(?:@\[|/--|structure\b|inductive\b|def\b|theorem\b|impl_def\b|abbrev\b|opaque\b|axiom\b|namespace\b|end\b|mutual\b)")

    for line in lines:
        stripped = line.rstrip("\r\n")
        eol = line[len(stripped) :]
        if in_struct:
            m = struct_field.match(stripped)
            if m:
                indent, fname, rest = m.groups()
                n = struct_seen.get(fname, 0)
                struct_seen[fname] = n + 1
                if n > 0:
                    fname = f"{fname}_{n}"
                out.append(indent + fname + rest + eol)
                continue
            if stripped.strip() == "" or stripped.lstrip().startswith(("|", "deriving ")):
                out.append(line)
                continue
            if decl_end.match(stripped) or not stripped.startswith((" ", "\t")):
                in_struct = False
                struct_seen = {}

        if struct_start.match(stripped):
            if re.search(r"\bwhere\b", stripped):
                in_struct = True
                struct_seen = {}
        elif in_struct is False and brace_stack:
            m_lit = lit_field.match(stripped)
            if m_lit:
                indent, fname, rest = m_lit.groups()
                seen = brace_stack[-1]
                n = seen.get(fname, 0)
                seen[fname] = n + 1
                if n > 0:
                    fname = f"{fname}_{n}"
                out.append(indent + fname + rest + eol)
                opens = rest.count("{")
                closes = rest.count("}")
                for _ in range(opens):
                    brace_stack.append({})
                for _ in range(closes):
                    if brace_stack:
                        brace_stack.pop()
                continue

        # Update struct-literal brace tracking on regular lines.
        if not in_struct:
            for ch in stripped:
                if ch == "{":
                    brace_stack.append({})
                elif ch == "}" and brace_stack:
                    brace_stack.pop()
            if not re.search(r"\bwhere\b", stripped) and re.search(r"^\s*where\s*$", stripped):
                in_struct = True
                struct_seen = {}
        if struct_start.match(stripped) and not in_struct and "where" in stripped:
            in_struct = True
            struct_seen = {}

        out.append(line)

    # Handle multi-line `structure ... \n ... where` headers cleanly.
    final: list[str] = []
    saw_struct_hdr = False
    in_struct = False
    struct_seen = {}
    for line in out:
        stripped = line.rstrip("\r\n")
        eol = line[len(stripped) :]
        if struct_start.match(stripped):
            saw_struct_hdr = True
            in_struct = bool(re.search(r"\bwhere\s*$", stripped))
            struct_seen = {}
            final.append(line)
            continue
        if saw_struct_hdr and not in_struct:
            if re.search(r"\bwhere\s*$", stripped):
                in_struct = True
                saw_struct_hdr = False
                struct_seen = {}
            elif decl_end.match(stripped):
                saw_struct_hdr = False
            final.append(line)
            continue
        if in_struct:
            m = struct_field.match(stripped)
            if m:
                indent, fname, rest = m.groups()
                n = struct_seen.get(fname, 0)
                struct_seen[fname] = n + 1
                if n > 0:
                    fname = f"{fname}_{n}"
                final.append(indent + fname + rest + eol)
                continue
            if stripped.strip() and not stripped.lstrip().startswith(("|", "deriving ")):
                if decl_end.match(stripped) or not stripped.startswith((" ", "\t")):
                    in_struct = False
                    struct_seen = {}
        final.append(line)
    return "".join(final)


def _types_body(types_text: str) -> tuple[str, list[str]]:
    cleaned = _strip_comments(types_text)
    namespaces = re.findall(r"^\s*namespace\s+([\w.]+)", cleaned, re.M)
    idx = cleaned.find("namespace ")
    if idx == -1:
        return "", namespaces
    return _dedupe_struct_fields(cleaned[idx:].strip()), namespaces


def _qualify_shadowed_modules(funs_body: str, namespaces: list[str], types_body: str = "") -> str:
    """Qualify module paths when a local parameter or `let` binding shadows a submodule inside `namespace`."""
    if not namespaces:
        return funs_body
    ns = namespaces[0]
    declared = set(re.findall(r"^\s*(?:def|impl_def|abbrev)\s*\n?\s*(\S+)", funs_body, re.M))
    declared.update(re.findall(r"^\s*(?:structure|inductive|abbrev)\s*\n?\s*(\S+)", types_body, re.M))
    dotted_by_root: dict[str, list[str]] = {}
    for name in declared:
        if "." in name:
            dotted_by_root.setdefault(name.split(".", 1)[0], []).append(name)
    if not dotted_by_root:
        return funs_body
    patterns_by_root = {
        root_seg: re.compile(
            r"(?<![\w.«@])("
            + "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True))
            + r")(?![\w.»])"
        )
        for root_seg, names in dotted_by_root.items()
    }
    def_re = re.compile(r"^(def\s+.*?)(?=\n(?:@\[|def\b|theorem\b|impl_def\b|namespace\b|end\b)|\Z)", re.M | re.S)

    def _split_top_colon(hdr: str) -> tuple[str, str]:
        depth = 0
        for idx, ch in enumerate(hdr):
            if ch in "({[":
                depth += 1
            elif ch in ")}]":
                depth = max(0, depth - 1)
            elif ch == ":" and depth == 0:
                return hdr[: idx + 1], hdr[idx + 1 :]
        return hdr, ""

    def _fix_def(match):
        block = match.group(1)
        hdr, sep, body = block.partition(":=")
        if not sep:
            return block
        hdr_params, hdr_ret = _split_top_colon(hdr)
        bound = set(_signature_param_names(hdr))
        bound.update(re.findall(r"\blet\s+(?:\([^)]*\b)?([A-Za-z_]\w*)", body))
        for var in sorted(bound & patterns_by_root.keys()):
            pat = patterns_by_root[var]
            hdr_ret = pat.sub(rf"_root_.{ns}.\1", hdr_ret)
            body = pat.sub(rf"_root_.{ns}.\1", body)
        return hdr_params + hdr_ret + sep + body

    return def_re.sub(_fix_def, funs_body)


def _funs_body(funs_text: str, types_body: str = "") -> tuple[str, list[str], bool]:
    cleaned = _strip_comments(funs_text)
    namespaces = re.findall(r"^\s*namespace\s+([\w.]+)", cleaned, re.M)
    idx = cleaned.find("noncomputable section")
    has_noncomputable = idx != -1
    if not has_noncomputable:
        idx = cleaned.find("namespace ")
    require(idx != -1, "Funs.lean does not contain a namespace or noncomputable section")
    body = cleaned[idx:].replace("Type _", "Type").strip()
    body = _dedupe_struct_fields(body)
    body = _qualify_shadowed_modules(body, namespaces, types_body)
    return body, namespaces, has_noncomputable


def _rewrite_impl_defs(
    funs_body: str, sdk_cls: str, op_names: set[str] | frozenset[str] = frozenset()
) -> tuple[str, list[str]]:
    """Handle `[host : <Ns>SDK]` on `impl_def` declarations conditionally on external op usage."""
    out: list[str] = []
    stubbed_names: list[str] = []
    lines = funs_body.splitlines(keepends=True)
    i = 0
    header_start = re.compile(r"^(\s*impl_def\b)(.*)$", re.DOTALL)
    while i < len(lines):
        line = lines[i]
        m = header_start.match(line.rstrip("\r\n"))
        if not m:
            out.append(line)
            i += 1
            continue
        block_lines = [line]
        started = "{" in line
        depth = line.count("{") - line.count("}") if started else 0
        body_start_line_idx = 0 if started else None
        i += 1
        while i < len(lines) and (not started or depth > 0):
            cur = lines[i]
            if not started and "{" in cur:
                started = True
                body_start_line_idx = len(block_lines)
            if started:
                depth += cur.count("{") - cur.count("}")
            block_lines.append(cur)
            i += 1
        if not started or body_start_line_idx is None:
            out.extend(block_lines)
            continue

        hdr_full = "".join(block_lines[:body_start_line_idx + 1])
        pre_brace_all, _, _ = hdr_full.partition("{")
        nm = re.match(r"^\s*impl_def\s+(\S+)", pre_brace_all, re.S)
        if not nm:
            out.extend(block_lines)
            continue
        impl_name = nm.group(1)

        body_text = "".join(block_lines[body_start_line_idx:])
        _, _, after_brace = body_text.partition("{")
        body_inner = after_brace.rsplit("}", 1)[0]
        tokens_in_body = set(re.findall(r"[A-Za-z_«][\w'.»]*", body_inner))
        uses_ops = bool(op_names and (tokens_in_body & op_names))
        if not uses_ops:
            # Pure Lean trait-default impl_def: leave untouched so Aeneas `impl_def` elaborates directly.
            out.extend(block_lines)
            continue

        self_pat = re.compile(rf"(?<![\w.«@]){re.escape(impl_name)}(?![\w.»])")
        field_chunks = re.findall(r"(?m)^\s*([A-Za-z_]\w*|«[^»]+»)\s*:=\s*(.*?)(?=^\s*(?:[A-Za-z_]\w*|«[^»]+»)\s*:=|\Z)", body_inner, re.S)
        opaque_recursive_fields = [
            fname for fname, fval in field_chunks
            if self_pat.search(fval) and (set(re.findall(r"[A-Za-z_«][\w'.»]*", fval)) & op_names)
        ]
        if opaque_recursive_fields:
            pre_brace, sep, _ = hdr_full.partition("{")
            # Extract expected trait type between top-level `:` and `:=`.
            pre_assign = pre_brace.rsplit(":=", 1)[0]
            trait_type = ""
            pdepth = 0
            for idx_c, ch in enumerate(pre_assign):
                if ch in "({[":
                    pdepth += 1
                elif ch in ")}]":
                    pdepth = max(0, pdepth - 1)
                elif ch == ":" and pdepth == 0:
                    trait_type = " ".join(pre_assign[idx_c + 1 :].split())
                    break
            pre_brace = re.sub(
                rf"^(\s*)impl_def(\s+{re.escape(impl_name)})",
                rf"\1def\2 [host : {sdk_cls}]",
                pre_brace,
                count=1,
            )
            witness_fields = []
            for fname, fval in field_chunks:
                if fname in opaque_recursive_fields:
                    stub = "(fun _ _ => Result.fail Error.panic)" if fname == "publish" else "(Result.fail Error.panic)"
                    witness_fields.append(f"{fname} := {stub}")
                else:
                    witness_fields.append(f"{fname} := {fval.strip()}")
            witness = "{ " + ", ".join(witness_fields) + " }"
            if trait_type:
                witness = f"({witness} : {trait_type})"
            new_body = self_pat.sub(witness, body_inner)
            out.append(pre_brace + sep + new_body + "}\n")
            stubbed_names.append(f"{impl_name}.{','.join(opaque_recursive_fields)}")
            continue

        # Inject `[host : <Ns>SDK]` right after `impl_name` and rewrite self-refs.
        inserted = False
        for li in range(body_start_line_idx + 1):
            if impl_name in block_lines[li] and f"[host : {sdk_cls}]" not in block_lines[li]:
                block_lines[li] = block_lines[li].replace(impl_name, f"{impl_name} [host : {sdk_cls}]", 1)
                inserted = True
                break
        if inserted or f"[host : {sdk_cls}]" in hdr_full:
            for idx in range(body_start_line_idx, len(block_lines)):
                if idx == body_start_line_idx:
                    pre, sep, body_part = block_lines[idx].partition("{")
                    if sep:
                        block_lines[idx] = pre + sep + self_pat.sub(f"(@{impl_name} host)", body_part)
                else:
                    block_lines[idx] = self_pat.sub(f"(@{impl_name} host)", block_lines[idx])
        out.extend(block_lines)
    assumptions = (
        [
            "Recursive external trait default self-references in impl_def ("
            + ", ".join(stubbed_names)
            + ") were lowered to non-recursive defs with panic witnesses on those self-referential default slots."
        ]
        if stubbed_names
        else []
    )
    return "".join(out), assumptions


def _classify_ops(ops: list[dict]) -> dict[str, tuple[str, ...]]:
    cats: dict[str, list[str]] = {
        "storage": [],
        "auth": [],
        "math": [],
        "cross_call": [],
        "other": [],
    }
    for op in ops:
        name = op["name"]
        low = name.lower()
        if any(tok in low for tok in ("storage", "persistent", "instance", "temporary", "extend_ttl")):
            cats["storage"].append(name)
        elif any(tok in low for tok in ("require_auth", "authorize_as_current_contract", "ownable", "access_control", "pausable")):
            cats["auth"].append(name)
        elif any(tok in low for tok in ("i256", "u256", "fixed_point", "checked_")):
            cats["math"].append(name)
        elif any(tok in low for tok in ("invoke_contract", "try_invoke_contract", "client")):
            cats["cross_call"].append(name)
        else:
            cats["other"].append(name)
    return {k: tuple(v) for k, v in cats.items()}


def _find_scan_report(module_dir: Path) -> Path | None:
    for parent in module_dir.parents:
        candidate = parent / "report.json"
        if candidate.is_file():
            try:
                data = json.loads(candidate.read_text())
            except (OSError, ValueError):
                continue
            if isinstance(data, dict) and "packages" in data and "workspace" in data:
                return candidate
    return None


def _verify_against_scan_report(module_dir: Path, raw_bytes: dict[str, bytes], scan_report: dict | Path | None) -> None:
    report_path: Path | None = None
    report_data: dict | None = None
    if isinstance(scan_report, dict):
        report_data = scan_report
    elif isinstance(scan_report, (str, Path)):
        report_path = Path(scan_report)
        require(report_path.is_file(), f"missing scan report {report_path}")
        report_data = json.loads(report_path.read_text())
    else:
        report_path = _find_scan_report(module_dir)
        if report_path is not None:
            report_data = json.loads(report_path.read_text())
    if report_data is None:
        return
    funs_resolved = (module_dir / "Funs.lean").resolve()
    actual = {
        f"{module_dir.name}/{stem}.lean": sha256(raw_bytes[stem]).hexdigest()
        for stem in TEMPLATE_FILES
    }
    for pkg in (report_data.get("packages") or {}).values():
        for attempt in pkg.get("attempts", []):
            lean_path = attempt.get("lean")
            if not lean_path:
                continue
            if Path(lean_path).resolve() == funs_resolved:
                artifacts = attempt.get("artifacts") or {}
                for rel, expected_sha in actual.items():
                    if rel in artifacts:
                        require(
                            artifacts[rel] == expected_sha,
                            f"module artifact {rel} digest differs from scan/report.json",
                        )


def _read_module_inputs(
    module_dir: Path,
    *,
    scan_report: dict | Path | None = None,
    expected_digests: dict[str, str] | None = None,
) -> tuple[dict[str, str], dict[str, str]]:
    module_dir = Path(module_dir).resolve()
    require(module_dir.is_dir(), f"missing Aeneas module directory: {module_dir}")
    texts: dict[str, str] = {}
    raw_bytes: dict[str, bytes] = {}
    for stem in TEMPLATE_FILES:
        path = module_dir / f"{stem}.lean"
        require(path.is_file(), f"missing {stem}.lean in {module_dir}")
        data = path.read_bytes()
        raw_bytes[stem] = data
        texts[stem] = data.decode("utf-8")
    digests = {
        key: sha256(raw_bytes[stem]).hexdigest()
        for key, stem in zip(HASH_KEYS, TEMPLATE_FILES)
    }
    if expected_digests is not None:
        for key, expected in expected_digests.items():
            require(key in digests and digests[key] == expected, f"digest mismatch for {key}")
    _verify_against_scan_report(module_dir, raw_bytes, scan_report)
    return texts, digests


def _assert_no_axioms(prelude: str) -> None:
    cleaned = _strip_comments(prelude)
    bad = re.findall(r"^\s*axiom\b.*$", cleaned, re.M)
    if bad:
        raise CheckError(f"unexpected axiom declaration remained after elaboration: {bad[0]}")


def _render_imports(imports: tuple[str, ...] | list[str]) -> list[str]:
    seen = {"Aeneas", "SorobanLean.ProofAudit"}
    lines = ["import Aeneas"]
    for mod in imports:
        mod = mod.strip()
        if not mod or mod in seen:
            continue
        require(re.fullmatch(r"[A-Za-z_][\w.]*", mod) is not None, f"invalid Lean import {mod!r}")
        seen.add(mod)
        lines.append(f"import {mod}")
    return lines


def _binder_helpers(sdk_cls: str, ops: list[dict]) -> list[str]:
    """Emit convenience binder abbreviations connecting [<Ns>SDK] to Lean theorems."""
    if not ops:
        return []
    return [
        f"-- [<Ns>SDK] parametric binder helpers for {sdk_cls}",
        f"abbrev {sdk_cls}.Assumes [host : {sdk_cls}] (P : Prop) : Prop := P",
    ]


def elaborate_single(
    module_dir: Path,
    *,
    crate_ns: str,
    imports: list[str] | tuple[str, ...] = (),
    scan_report: dict | Path | None = None,
    expected_digests: dict[str, str] | None = None,
) -> ElaboratedModule:
    """Elaborate a single Aeneas module directory into an axiom-free parametric Lean prelude."""
    return elaborate_composed(
        [(crate_ns, module_dir)],
        imports=imports,
        scan_report=scan_report,
        expected_digests={crate_ns: expected_digests} if expected_digests is not None else None,
    )


def elaborate_composed(
    modules: list[tuple[str, Path]],
    *,
    imports: list[str] | tuple[str, ...] = (),
    scan_report: dict | Path | None = None,
    expected_digests: dict[str, dict[str, str]] | None = None,
) -> ElaboratedModule:
    """Elaborate one or more disjoint Aeneas modules into one axiom-free Lean environment."""
    require(bool(modules), "elaborate_composed requires at least one (crate_ns, module_dir) entry")
    sdk_classes: dict[str, str] = {}
    used_classes: set[str] = set()
    parsed_modules: list[dict] = []
    all_digests: dict[str, dict[str, str]] = {}
    module_paths: list[tuple[str, str]] = []

    for crate_ns, raw_dir in modules:
        require(crate_ns not in sdk_classes, f"duplicate crate_ns {crate_ns!r}")
        sdk_cls = _sdk_class_name(crate_ns)
        require(sdk_cls not in used_classes, f"colliding SDK class name {sdk_cls!r}")
        used_classes.add(sdk_cls)
        sdk_classes[crate_ns] = sdk_cls
        mod_dir = Path(raw_dir).resolve()
        module_paths.append((crate_ns, str(mod_dir)))
        exp = expected_digests.get(crate_ns) if expected_digests else None
        texts, digests = _read_module_inputs(mod_dir, scan_report=scan_report, expected_digests=exp)
        all_digests[crate_ns] = digests
        ext_types = _parse_external_types(texts["TypesExternal_Template"])
        types_body, type_ns = _types_body(texts["Types"])
        opens, ops = _parse_external_funs(texts["FunsExternal_Template"])
        funs_body, fun_ns, has_noncomputable = _funs_body(texts["Funs"], types_body)
        parsed_modules.append(
            dict(
                crate_ns=crate_ns,
                sdk_cls=sdk_cls,
                ext_types=ext_types,
                types_body=types_body,
                opens=opens,
                ops=ops,
                funs_body=funs_body,
                namespaces=list(dict.fromkeys([*type_ns, *fun_ns])),
                has_noncomputable=has_noncomputable,
            )
        )

    lines = [
        *_render_imports(imports),
        "open Aeneas Aeneas.Std Result ControlFlow Error",
        "set_option maxHeartbeats 3000000",
        "set_option maxRecDepth 8192",
        "set_option linter.all false",
    ]

    # Deduplicate identical external inductive types across composed crates (e.g. core.* types),
    # while failing closed if the same name has conflicting signatures.
    seen_types: dict[str, str] = {}
    external_types_out: list[dict] = []
    for mod in parsed_modules:
        for typ in mod["ext_types"]:
            prev = seen_types.get(typ["name"])
            if prev is not None:
                require(prev == typ["decl"], f"conflicting external type definition for {typ['name']}")
                continue
            seen_types[typ["name"]] = typ["decl"]
            external_types_out.append(typ)
            lines.append(typ["decl"])

    for mod in parsed_modules:
        if mod["types_body"]:
            lines.append(mod["types_body"])

    # Detect external function names shared by >1 module (e.g. core.*) so they are
    # scoped inside each module's namespace and never collide at root level.
    op_counts: dict[str, int] = {}
    for mod in parsed_modules:
        for op in mod["ops"]:
            op_counts[op["name"]] = op_counts.get(op["name"], 0) + 1

    sdk_ops_out: dict[str, tuple[dict, ...]] = {}
    binders_out: dict[str, dict[str, tuple[str, ...]]] = {}
    all_namespaces: list[str] = []
    all_assumptions: list[str] = []

    for mod in parsed_modules:
        crate_ns = mod["crate_ns"]
        sdk_cls = mod["sdk_cls"]
        ops = mod["ops"]
        sdk_ops_out[crate_ns] = tuple(ops)
        binders_out[crate_ns] = _classify_ops(ops)
        all_namespaces.extend(mod["namespaces"])

        lines.append("section")
        for ns in mod["opens"]:
            lines.append(f"open {ns}")
        lines.append(f"class {sdk_cls} where")
        if ops:
            for op in ops:
                lines.append(f"  op{op['index']} {op['signature']}")
        else:
            lines.append("  _unit : Unit := ()")

        root_aliases: list[str] = []
        scoped_aliases: list[str] = []
        for op in ops:
            alias_sig = re.sub(r"(?<![\w.])Bool\b", "_root_.Bool", op["signature"])
            params = " ".join(op["params"])
            rhs = f"@{sdk_cls}.op{op['index']} s {params}".rstrip()
            line = f"abbrev {op['name']} [s : {sdk_cls}] {alias_sig} := {rhs}"
            if op_counts[op["name"]] > 1 and mod["namespaces"]:
                scoped_aliases.append(line)
            else:
                root_aliases.append(line)

        lines.extend(root_aliases)
        if scoped_aliases:
            target_ns = mod["namespaces"][0]
            lines.append(f"namespace {target_ns}")
            lines.extend(scoped_aliases)
            lines.append(f"end {target_ns}")

        lines.extend(_binder_helpers(sdk_cls, ops))
        lines.append(f"variable [{sdk_cls}]")
        op_names = {op["name"] for op in ops}
        if ops:
            funs_body, impl_assumptions = _rewrite_impl_defs(mod["funs_body"], sdk_cls, op_names)
            all_assumptions.extend(impl_assumptions)
        else:
            funs_body = mod["funs_body"]
        lines.append(funs_body)
        if mod["has_noncomputable"]:
            lines.append("end")
        lines.append("end")

    prelude = "\n".join(lines) + "\n"
    _assert_no_axioms(prelude)
    joined_ns = ",".join(crate_ns for crate_ns, _ in modules)
    return ElaboratedModule(
        crate_ns=joined_ns,
        modules=tuple(module_paths),
        sdk_classes=sdk_classes,
        sdk_ops=sdk_ops_out,
        external_types=tuple(external_types_out),
        namespaces=tuple(dict.fromkeys(all_namespaces)),
        prelude=prelude,
        prelude_sha256=_hash(prelude),
        digests=all_digests,
        binders=binders_out,
        assumptions=tuple(all_assumptions),
    )


def wrap_theorem(
    elab: ElaboratedModule,
    name: str,
    statement: str,
    proof_tactics: str,
    *,
    local: bool = True,
) -> str:
    """Wrap an elaborated module + theorem + ProofAudit checks into a verifiable Lean file."""
    require(isinstance(name, str) and IDENT.fullmatch(name) is not None, f"invalid theorem name {name!r}")
    require(isinstance(statement, str) and bool(statement.strip()), "empty theorem statement")
    require(isinstance(proof_tactics, str) and bool(proof_tactics.strip()), "empty proof tactics")
    require(
        not _FORBIDDEN_LEAN.search(statement) and not _FORBIDDEN_LEAN.search(proof_tactics),
        "forbidden Lean keyword or command in theorem or proof",
    )
    require(
        not re.search(r"(?m)^\s*(?:import|theorem|lemma|def|instance|set_option|namespace|end)\b", proof_tactics),
        "proof_tactics must contain only tactics",
    )
    tactics = proof_tactics.strip()
    if not re.match(r"^by\b", tactics):
        tactics = "by\n  " + tactics.replace("\n", "\n  ")
    audit_cmd = "#audit_local_soroban_theorem" if local else "#audit_soroban_theorem"
    parts = [
        "import SorobanLean.ProofAudit",
        elab.prelude.rstrip(),
        "",
        "set_option autoImplicit false",
        "",
        f"theorem {name} : ({statement}) := {tactics}",
        "",
        f"{audit_cmd} {name}",
        f"#emit_soroban_theorem_type {name}",
        "#assert_module_standard_axioms",
        "",
    ]
    source = "\n".join(parts)
    _assert_no_axioms(source)
    return source


def _lean_project_dir(library: Path, source_text: str) -> Path:
    if re.search(r"(?m)^\s*import\s+(?:Aeneas|Mathlib|SorobanLeanAeneas)\b", source_text):
        bridge = library / "aeneas-bridge"
        if (bridge / ".lake/packages/aeneas/backends/lean/.lake/build/lib/lean/Aeneas.olean").is_file():
            return bridge
        fee_split = library / "examples/fee-split/lean"
        if fee_split.is_dir():
            return fee_split
    return library


def verify_theorem(
    library: Path,
    out: Path,
    elab: ElaboratedModule,
    name: str,
    statement: str,
    proof_tactics: str,
    *,
    local: bool = True,
    timeout: int = 180,
) -> dict:
    """Elaborate and axiom-audit a wrapped theorem in a fresh Lean process (fail-closed)."""
    library = Path(library).resolve()
    out = Path(out).resolve()
    source_text = wrap_theorem(elab, name, statement, proof_tactics, local=local)
    cwd = _lean_project_dir(library, source_text)
    proof_audit = library / "SorobanLean/ProofAudit.lean"
    proof_audit_olean = library / ".lake/build/lib/lean/SorobanLean/ProofAudit.olean"
    require(proof_audit.is_file() and proof_audit_olean.is_file(), f"missing primed SorobanLean in {library}")

    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)

    out.mkdir(parents=True, exist_ok=True)
    command, env = lean_env.resolve(cwd, env)
    source_file = out / PROOF_FILE
    log_file = out / "lean.log"
    source_file.write_text(source_text)
    try:
        run([*command, "--root", out, source_file], cwd, log_file, env=env, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as error:
        raise CheckError(f"Lean verification failed for {name}. See {log_file}") from error

    log_text = log_file.read_text(errors="replace")
    require(
        "declarations audited; axioms used:" in log_text
        and not re.search(r"\berror:|declaration uses 'sorry'", log_text),
        f"missing or failed module axiom audit in {log_file}",
    )
    hashes = statement_hashes(log_file, [name])
    return dict(
        name=name,
        statement_sha256=hashes[name],
        prelude_sha256=elab.prelude_sha256,
        source_sha256=digest(source_file),
        axioms_ok=True,
        log=str(log_file),
        source=str(source_file),
        receipt_sha256=fingerprint(dict(name=name, statement_sha256=hashes[name], prelude_sha256=elab.prelude_sha256)),
    )
