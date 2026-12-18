"""Aeneas Funs name resolution and claim generation directly over extracted Lean functions.

This module implements Phase D of the LLBC-to-Lean verification pipeline (SPEC.md §6):
1. `FunsIndex`: parses `Funs.lean`, `Types.lean`, and `FunsExternal*.lean` to build an
   authoritative mapping from Charon LLBC paths (`@[rust_fun "..."]`, `@[rust_type "..."]`,
   and `/-- [<llbc_path>]: ... -/` docstrings) to exact Aeneas Lean names, parameters,
   fields, variants, and call closures. Aeneas naming rules are never reimplemented.
2. Term & guard translation: maps `SPEC.md` IR `Term`s and `Path` conditions directly to
   Lean expressions over extracted `Funs` binders and `read` outputs.
3. Claim generation & discharge: emits Lean claims directly over extracted `Funs`
   functions (both parameterized `read`/`write` guard claims with `rfl` tie-back and
   outcome/snapshot claims with path-guard hypotheses and per-helper frame/delta specs),
   discharged via `bind_eq_ok` chains, `draft_bridge`, `simp`/`omega`, and
   `SorobanLean.ProofAudit` (`#assert_module_standard_axioms`).
"""
from dataclasses import dataclass, field
import re
from pathlib import Path

from .execution import CheckError

_START = re.compile(
    r"^(/--|@\[|def\b|theorem\b|structure\b|inductive\b|instance\b|impl_def\b|opaque\b|axiom\b|abbrev\b|namespace\b|end\b|mutual\b)"
)
_IDENT = r"[A-Za-z_][\w']*(?:\.[A-Za-z_«][\w'»]*)*"
_DECL_HEAD = re.compile(
    r"^(def|theorem|structure|inductive|instance|impl_def|opaque|axiom|abbrev)\s*\n?\s*(" + _IDENT + r")",
    re.M,
)
_DOC_PATH = re.compile(r"/--\s*(?:Trait implementation:\s*)?\[([^\]]+)\]")
_ATTR_FUN = re.compile(r'@\[[^\]]*rust_fun\s+"([^"]+)"[^\]]*\]')
_ATTR_TYPE = re.compile(r'@\[[^\]]*rust_type\s+"([^"]+)"[^\]]*\]')
_SOURCE_SPAN = re.compile(r"Source:\s*'([^']+)',\s*lines\s*(\d+):(\d+)-(\d+):(\d+)")


class ResolutionError(CheckError):
    """Raised when an LLBC path or Aeneas Funs binding cannot be resolved unambiguously."""


@dataclass
class Decl:
    lean_name: str
    kind: str
    block: str
    namespace: str = ""
    llbc_path: str | None = None
    source_span: tuple[str, int, int, int, int] | None = None
    params: list[tuple[str, str]] = field(default_factory=list)
    return_ty: str | None = None
    fields: list[tuple[str, str]] = field(default_factory=list)
    variants: list[tuple[str, str]] = field(default_factory=list)


def parse_declarations(text: str) -> list[tuple[str, str, str]]:
    """Split Lean file text into top-level `(qualified_name, kind, block_text)` tuples."""
    blocks, current, head, doc = [], [], False, False
    for line in text.splitlines():
        if doc:
            current.append(line)
            doc = "-/" not in line
            continue
        if _START.match(line) and current and (head or line.startswith(("namespace ", "end "))):
            blocks.append(current)
            current, head = [], False
        current.append(line)
        if line.startswith("/--") and "-/" not in line[3:]:
            doc = True
        if re.match(r"(def|theorem|structure|inductive|instance|impl_def|opaque|axiom|abbrev|namespace|end)\b", line):
            head = True
    if current:
        blocks.append(current)
    result, namespace = [], []
    for block in blocks:
        first = next((b.strip() for b in block if b.strip()), "")
        ns = re.fullmatch(r"namespace (\S+)", first)
        if ns:
            namespace.append(ns[1])
            continue
        if re.fullmatch(r"end (\S+)", first):
            if namespace:
                namespace.pop()
            continue
        joined = "\n".join(block)
        m = _DECL_HEAD.search(joined)
        if m:
            result.append((".".join(namespace + [m[2]]), m[1], joined))
    return result


def _extract_llbc_path(block: str) -> str | None:
    for pattern in (_ATTR_FUN, _ATTR_TYPE, _DOC_PATH):
        m = pattern.search(block)
        if m:
            return m[1].strip()
    return None


def _extract_span(block: str) -> tuple[str, int, int, int, int] | None:
    m = _SOURCE_SPAN.search(block)
    if not m:
        return None
    return (m[1], int(m[2]), int(m[3]), int(m[4]), int(m[5]))


def _parse_params_and_ret(kind: str, block: str) -> tuple[list[tuple[str, str]], str | None]:
    if kind not in ("def", "opaque", "axiom", "abbrev"):
        return [], None
    head = block[block.index(kind):]
    sig = head.split(":=", 1)[0]
    m = re.match(r"(?:def|opaque|axiom|abbrev)\s*\n?\s*" + _IDENT, sig)
    if not m:
        return [], None
    rest = sig[m.end():]
    # Find the top-level `:` (outside parentheses/braces/brackets) separating binders from return type.
    depth, split_idx = 0, None
    for idx, ch in enumerate(rest):
        if ch in "({[":
            depth += 1
        elif ch in ")}]":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            split_idx = idx
            break
    if split_idx is None:
        return [], None
    binders_text = rest[:split_idx].strip()
    ret_text = " ".join(rest[split_idx + 1:].split())
    params = []
    # Extract explicit `(a b : Ty)` binder groups, preserving binder order.
    depth = 0
    buf = []
    for ch in binders_text:
        if ch == "(":
            if depth == 0:
                buf = []
            else:
                buf.append(ch)
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                group = "".join(buf)
                if ":" in group:
                    names_part, ty_part = group.split(":", 1)
                    ty_clean = " ".join(ty_part.split())
                    for name in names_part.split():
                        params.append((name, ty_clean))
            else:
                buf.append(ch)
        elif depth > 0:
            buf.append(ch)
    return params, ret_text


def _parse_fields(block: str) -> list[tuple[str, str]]:
    if "where" not in block:
        return []
    body = block.split("where", 1)[1]
    fields = []
    for line in body.splitlines():
        m = re.match(r"^\s+([A-Za-z_][\w']*)\s*:\s*(.+?)\s*$", line)
        if m:
            fields.append((m[1], m[2]))
    return fields


def _parse_variants(block: str) -> list[tuple[str, str]]:
    variants = []
    for line in block.splitlines():
        m = re.match(r"^\|\s*([A-Za-z_][\w']*)\s*:\s*(.+?)\s*$", line)
        if m:
            variants.append((m[1], m[2]))
    return variants


def funs_names(funs_lean_path: Path | str) -> dict[str, str]:
    """Read `{llbc_path: lean_name}` from a `Funs.lean` (or `FunsExternal.lean`) file (SPEC.md §6)."""
    text = Path(funs_lean_path).read_text()
    mapping = {}
    for lean_name, kind, block in parse_declarations(text):
        if kind in ("def", "opaque", "axiom", "abbrev"):
            llbc_path = _extract_llbc_path(block)
            if llbc_path:
                mapping[llbc_path] = lean_name
    return mapping


class FunsIndex:
    """Index of Aeneas `Funs.lean`, `Types.lean`, and external template declarations."""

    def __init__(self, funs_text: str = "", types_text: str = "", externals_text: str = ""):
        self.decls: dict[str, Decl] = {}
        self.by_llbc: dict[str, list[str]] = {}
        self.namespaces: list[str] = []
        self.aliases: dict[str, set[str]] = {}
        self._load(types_text)
        self._load(externals_text)
        self._load(funs_text)
        self._build_aliases()

    @classmethod
    def from_dir(cls, module_dir: Path | str) -> "FunsIndex":
        d = Path(module_dir)
        funs = (d / "Funs.lean").read_text() if (d / "Funs.lean").is_file() else ""
        types = (d / "Types.lean").read_text() if (d / "Types.lean").is_file() else ""
        ext_parts = []
        for name in ("TypesExternal.lean", "TypesExternal_Template.lean",
                     "FunsExternal.lean", "FunsExternal_Template.lean"):
            p = d / name
            if p.is_file():
                ext_parts.append(p.read_text())
        return cls(funs, types, "\n".join(ext_parts))

    @classmethod
    def from_directory(cls, module_dir: Path | str) -> "FunsIndex":
        return cls.from_dir(module_dir)

    def _load(self, text: str) -> None:
        if not text:
            return
        for ns in re.findall(r"^namespace (\S+)", text, re.M):
            if ns not in self.namespaces:
                self.namespaces.append(ns)
        for lean_name, kind, block in parse_declarations(text):
            llbc_path = _extract_llbc_path(block)
            span = _extract_span(block)
            params, ret_ty = _parse_params_and_ret(kind, block)
            fields = _parse_fields(block) if kind == "structure" else []
            variants = _parse_variants(block) if kind == "inductive" else []
            ns_match = ""
            for ns in sorted(self.namespaces, key=len, reverse=True):
                if lean_name.startswith(ns + "."):
                    ns_match = ns
                    break
            decl = Decl(
                lean_name=lean_name,
                kind=kind,
                block=block,
                namespace=ns_match,
                llbc_path=llbc_path,
                source_span=span,
                params=params,
                return_ty=ret_ty,
                fields=fields,
                variants=variants,
            )
            self.decls[lean_name] = decl
            if llbc_path:
                self.by_llbc.setdefault(llbc_path, [])
                if lean_name not in self.by_llbc[llbc_path]:
                    self.by_llbc[llbc_path].append(lean_name)

    def _build_aliases(self) -> None:
        namespaces = sorted(self.namespaces, key=len, reverse=True)
        for name in self.decls:
            self.aliases.setdefault(name, set()).add(name)
            for ns in namespaces:
                if name.startswith(ns + "."):
                    self.aliases.setdefault(name[len(ns) + 1:], set()).add(name)

    def resolve_fn(self, llbc_path: str) -> str:
        """Resolve a Charon LLBC function path to its exact Lean name, or raise ResolutionError."""
        hits = [n for n in self.by_llbc.get(llbc_path, []) if self.decls[n].kind in ("def", "opaque", "axiom", "abbrev")]
        if len(hits) == 1:
            return hits[0]
        if len(hits) > 1:
            raise ResolutionError(f"ambiguous LLBC function `{llbc_path}`: {hits}")
        # Fallback: match without leading crate name if unambiguous (e.g. `ops::supply::apply`)
        suffix = "::" + llbc_path.split("::", 1)[-1] if "::" in llbc_path else None
        if suffix:
            cand = [
                n for path, names in self.by_llbc.items() if path.endswith(suffix)
                for n in names if self.decls[n].kind in ("def", "opaque", "axiom", "abbrev")
            ]
            if len(cand) == 1:
                return cand[0]
        raise ResolutionError(f"LLBC function `{llbc_path}` not found in Funs.lean")

    def _qualify_type(self, ty: str, ns: str) -> str:
        if not ty or not ns:
            return ty

        def _repl(match):
            tok = match.group(0)
            if tok in self.decls:
                return tok
            cand = f"{ns}.{tok}"
            if cand in self.decls:
                return cand
            return tok

        return re.sub(_IDENT, _repl, ty)

    def resolve_endpoint(self, ep_name: str) -> dict | None:
        """Resolve an endpoint (`pkg::ep` or short name) to declaration metadata, or None."""
        try:
            lean_name = self.resolve_fn(ep_name)
        except ResolutionError:
            pkg_raw = ep_name.split("::", 1)[0] if "::" in ep_name else ""
            pkg_ns = pkg_raw.replace("-", "_")
            short = ep_name.split("::")[-1]
            matches = [
                d for d in self.decls.values()
                if d.kind in ("def", "opaque", "axiom", "abbrev")
                and (
                    (d.llbc_path and (d.llbc_path == ep_name or d.llbc_path.endswith("::" + short)))
                    or d.lean_name == short
                    or d.lean_name.endswith("." + short)
                )
            ]
            if len(matches) > 1 and pkg_ns:
                pkg_matches = [
                    d for d in matches
                    if d.lean_name.startswith(pkg_ns + ".")
                    or (d.llbc_path and d.llbc_path.startswith(pkg_raw + "::"))
                ]
                if pkg_matches:
                    matches = pkg_matches
            if len(matches) > 1:
                impl_matches = [
                    d for d in matches
                    if ".Insts." in d.lean_name or (d.llbc_path and "{impl " in d.llbc_path)
                ]
                if len(impl_matches) == 1:
                    matches = impl_matches
            if len(matches) != 1:
                return None
            lean_name = matches[0].lean_name
        decl = self.decls.get(lean_name)
        if decl is None:
            return None
        q_params = [(p, self._qualify_type(ty, decl.namespace)) for p, ty in decl.params]
        q_ret = self._qualify_type(decl.return_ty, decl.namespace) if decl.return_ty else None
        return {
            "name": decl.lean_name,
            "short_name": ep_name.split("::")[-1],
            "params": q_params,
            "return_ty": q_ret,
        }

    def resolve_type(self, llbc_path: str) -> str:
        """Resolve a Charon LLBC type path to its exact Lean structure/inductive name."""
        hits = [n for n in self.by_llbc.get(llbc_path, []) if self.decls[n].kind in ("structure", "inductive")]
        if len(hits) == 1:
            return hits[0]
        if len(hits) > 1:
            raise ResolutionError(f"ambiguous LLBC type `{llbc_path}`: {hits}")
        last = llbc_path.split("::")[-1].split("<")[0]
        cand = [
            n for path, names in self.by_llbc.items() if path.split("::")[-1].split("<")[0] == last
            for n in names if self.decls[n].kind in ("structure", "inductive")
        ]
        if len(cand) == 1:
            return cand[0]
        raise ResolutionError(f"LLBC type `{llbc_path}` binds to {len(cand)} Aeneas types")

    def resolve_ctor(self, adt_llbc_path: str, variant: str) -> str:
        lean_adt = self.resolve_type(adt_llbc_path)
        decl = self.decls[lean_adt]
        if any(v == variant for v, _ in decl.variants):
            return f"{lean_adt}.{variant}"
        raise ResolutionError(f"variant `{variant}` not found on `{lean_adt}`")

    def refs_in(self, lean_name: str) -> set[str]:
        """All indexed declarations referenced in `lean_name`'s body."""
        block = self.decls[lean_name].block
        body = block.partition(":=")[2] if ":=" in block else block
        found = set()
        for token in re.findall(r"(?<![\w.'])" + _IDENT, body):
            for target in self.aliases.get(token, ()):
                found.add(target)
        return found

    def call_closure(self, root: str) -> list[str]:
        """Topological order of local `def`s reachable from `root` (callees before callers)."""
        if root not in self.decls:
            raise ResolutionError(f"root `{root}` not found in Funs.lean")
        visited, order, active = set(), [], set()

        def visit(n: str) -> None:
            if n in active:
                raise ResolutionError(f"`{n}` is recursive")
            if n in visited:
                return
            decl = self.decls.get(n)
            if decl is None or decl.kind != "def":
                return
            if re.search(r"^\s*(partial_fixpoint|termination_by|decreasing_by)", decl.block, re.M):
                raise ResolutionError(f"`{n}` uses loop/fixpoint recursion")
            active.add(n)
            for ref in sorted(self.refs_in(n)):
                if ref != n and ref in self.decls and self.decls[ref].kind == "def":
                    visit(ref)
            active.remove(n)
            visited.add(n)
            order.append(n)

        visit(root)
        return order


_CMP_OPS = frozenset({"eq", "ne", "lt", "le", "gt", "ge", "and", "or", "not"})


def _const_to_lean(val, ty: str) -> str:
    low = str(ty or "").lower()
    if isinstance(val, bool):
        return "true" if val else "false"
    for suffix in ("i128", "u128", "i64", "u64", "i32", "u32"):
        if suffix in low:
            return f"({val}#{suffix})"
    return f"({val} : Int)"


def _infer_arg_is_bool(term: dict, index: FunsIndex | None) -> bool:
    if not isinstance(term, dict) or index is None:
        return False
    arg_name = term.get("arg") or term.get("name")
    if not arg_name:
        return False
    for decl in index.decls.values():
        for pname, pty in decl.params:
            if pname == arg_name and pty == "Bool":
                return True
    return False


def term_to_lean(term: dict, index: FunsIndex | None = None, read_vars: dict[str, str] | None = None) -> str:
    """Translate a `SPEC.md` or `llbc_effects` IR `Term` into a Lean expression over `Funs` binders."""
    if not isinstance(term, dict) or not term:
        raise ResolutionError(f"invalid term: {term!r}")
    kind = term.get("kind")
    # 1. Argument reference: PascalCase {"kind": "Arg", "name": ...} or lowercase {"arg": ...}
    if kind == "Arg" or "arg" in term:
        name = term["arg"] if "arg" in term else term["name"]
        path = term.get("path") or []
        return ".".join([name, *path])
    # 2. Constant: PascalCase {"kind": "Const", "value": ...} or lowercase {"const": ...}
    if kind == "Const" or "const" in term:
        val = term["const"] if "const" in term else term["value"]
        ty = str(term.get("ty", ""))
        return _const_to_lean(val, ty)
    # 3. Constructor: PascalCase {"kind": "Ctor", ...} or lowercase {"ctor": ..., "variant": ..., "fields": ...}
    if kind == "Ctor" or "ctor" in term:
        adt = term.get("adt") if kind == "Ctor" else term.get("ctor")
        variant = term.get("variant")
        raw_fields = term.get("fields", [])
        field_list = list(raw_fields.values()) if isinstance(raw_fields, dict) else list(raw_fields)
        fields = [term_to_lean(f, index, read_vars) for f in field_list]
        if adt == "tuple":
            return f"({', '.join(fields)})" if fields else "()"
        if variant:
            if index:
                try:
                    ctor = index.resolve_ctor(adt, variant)
                except ResolutionError:
                    short = str(adt).split("::")[-1].split("<")[0]
                    ctor = f"{short}.{variant}"
            else:
                short = str(adt).split("::")[-1].split("<")[0]
                ctor = f"{short}.{variant}" if "::" in str(adt) else f"{adt}.{variant}"
        else:
            if index:
                try:
                    ctor = index.resolve_type(adt) + ".mk"
                except ResolutionError:
                    ctor = str(adt).split("::")[-1].split("<")[0] + ".mk"
            else:
                ctor = str(adt).split("::")[-1].split("<")[0] + ".mk"
        return f"({ctor} {' '.join(fields)})" if fields else ctor
    # 4. Field projection: PascalCase {"kind": "Field", "term": ...} or lowercase {"field": ..., "of": ...}
    if kind == "Field" or ("field" in term and ("of" in term or "term" in term)):
        inner = term["of"] if "of" in term else term["term"]
        base = term_to_lean(inner, index, read_vars)
        return f"({base}).{term['field']}"
    # 5. Storage read: PascalCase {"kind": "Read", "effect_id": ...} or lowercase {"read": ...}
    if kind == "Read" or "read" in term:
        eid = term["read"] if "read" in term else term["effect_id"]
        if read_vars and eid in read_vars:
            return read_vars[eid]
        if read_vars and str(eid) in read_vars:
            return read_vars[str(eid)]
        return f"read_{eid}"
    # 6. Operator: PascalCase {"kind": "Op", ...} or lowercase {"op": ..., "args": ...}
    if kind == "Op" or ("op" in term and "args" in term):
        op = str(term["op"]).lower()
        args = [term_to_lean(a, index, read_vars) for a in term.get("args", [])]
        if op == "not" and len(args) == 1:
            return f"(! ({args[0]}))"
        if op == "neg" and len(args) == 1:
            return f"(- ({args[0]}))"
        if op == "cast" and len(args) == 1:
            return args[0]
        op_map = {"add": "+", "sub": "-", "mul": "*", "div": "/", "rem": "%",
                  "eq": "=", "ne": "≠", "lt": "<", "le": "≤", "gt": ">", "ge": "≥",
                  "and": "&&", "or": "||"}
        sym = op_map.get(op)
        if not sym or len(args) != 2:
            raise ResolutionError(f"unsupported Op `{op}`")
        return f"({args[0]} {sym} {args[1]})"
    # 7. Unwrap: PascalCase {"kind": "Unwrap", "term": ...} or lowercase {"unwrap": ...}
    if kind == "Unwrap" or "unwrap" in term:
        inner = term["unwrap"] if "unwrap" in term else term["term"]
        return term_to_lean(inner, index, read_vars)
    # 8. Discriminant / Call / Current contract (lowercase IR)
    if "discriminant" in term:
        return term_to_lean(term["discriminant"], index, read_vars)
    if "current_contract" in term:
        return "current_contract_address"
    if "call" in term:
        callee = str(term["call"])
        fn_name = callee.rsplit("::", 1)[-1]
        if index:
            try:
                fn_name = index.resolve_fn(callee)
            except ResolutionError:
                pass
        cargs = [term_to_lean(a, index, read_vars) for a in term.get("args", [])]
        return f"({fn_name} {' '.join(cargs)})" if cargs else fn_name
    raise ResolutionError(f"unsupported IR term kind `{kind or next(iter(term))}`")


def _literal_to_lean(val, *, is_bool: bool = False) -> str:
    if isinstance(val, bool):
        return "true" if val else "false"
    if is_bool and val in (0, 1):
        return "true" if val == 1 else "false"
    if isinstance(val, int):
        return str(val)
    if isinstance(val, str):
        return f".{val}"
    return str(val)


def path_guard_to_lean(cond: dict, index: FunsIndex | None = None, read_vars: dict[str, str] | None = None) -> str:
    """Translate a `SPEC.md` (`{term, holds}`) or `llbc_effects` (`{term, equals|not_in|in}`) condition into a Lean `Prop`."""
    if not isinstance(cond, dict) or "term" not in cond:
        raise ResolutionError(f"invalid path guard: {cond!r}")
    term = cond["term"]
    # Handle `not` wrapper cleanly for boolean conditions
    negated = False
    if isinstance(term, dict) and term.get("op") == "not" and len(term.get("args") or []) == 1:
        term = term["args"][0]
        negated = True
    expr = term_to_lean(term, index, read_vars)
    is_cmp = isinstance(term, dict) and str(term.get("op", "")).lower() in _CMP_OPS
    is_bool = is_cmp or _infer_arg_is_bool(term, index)

    if "holds" in cond:
        holds = bool(cond["holds"])
        if negated:
            holds = not holds
        return expr if holds else f"¬ ({expr})"
    if "equals" in cond:
        val = cond["equals"]
        if is_cmp and val in (0, 1, False, True):
            truthy = val in (1, True)
            if negated:
                truthy = not truthy
            return expr if truthy else f"¬ ({expr})"
        lit = _literal_to_lean(val, is_bool=is_bool)
        eq_expr = f"({expr} = {lit})"
        return f"¬ ({eq_expr})" if negated else eq_expr
    if "not_in" in cond:
        excluded = list(cond["not_in"] or [])
        if not excluded:
            return "True"
        if is_cmp and len(excluded) == 1 and excluded[0] in (0, 1, False, True):
            truthy = excluded[0] in (0, False)
            if negated:
                truthy = not truthy
            return expr if truthy else f"¬ ({expr})"
        clauses = [f"({expr} ≠ {_literal_to_lean(v, is_bool=is_bool)})" for v in excluded]
        joined = " ∧ ".join(clauses)
        return f"¬ ({joined})" if negated else joined
    if "in" in cond:
        included = list(cond["in"] or [])
        if not included:
            return "False"
        clauses = [f"({expr} = {_literal_to_lean(v, is_bool=is_bool)})" for v in included]
        joined = " ∨ ".join(clauses)
        return f"¬ ({joined})" if negated else joined
    raise ResolutionError(f"unsupported path guard format: {cond!r}")


def build_outcome_claim(
    name: str,
    root: str,
    index: FunsIndex,
    pre_expr: str,
    post_expr: str,
    rhs_expr: str,
    *,
    extra_binders: list[str] | None = None,
    hyps: list[tuple[str, str]] | None = None,
    helper_specs: list[str] | None = None,
    extra_tactics: list[str] | None = None,
) -> tuple[str, str]:
    """Generate a Lean `(statement, proof)` over an exact Aeneas `Funs` definition `root`.

    Used when an extracted function returns a snapshot/outcome (e.g. `PoolAeneas.ops.*`),
    or when stating a direct post-condition over `root args = ok r`.
    """
    decl = index.decls.get(root)
    if decl is None:
        raise ResolutionError(f"root `{root}` not in FunsIndex")
    binders = " ".join(f"({n} : {ty})" for n, ty in decl.params)
    args = " ".join(n for n, _ in decl.params)
    ret = decl.return_ty or "Result _"
    if not ret.startswith("Result "):
        raise ResolutionError(f"root `{root}` does not return a Result: {ret}")
    res_ty = ret[len("Result "):].strip()
    extras = " ".join(extra_binders or [])
    hyp_lines = [f"({hname} : {hprop})" for hname, hprop in (hyps or [])]
    hyp_lines.append(f"(h : _root_.{root} {args} = ok r)")
    all_binders = " ".join(x for x in [binders, extras, f"(r : {res_ty})", *hyp_lines] if x)
    statement = f"∀ {all_binders}, {post_expr} = {rhs_expr}"

    intro_names = [n for n, _ in decl.params] + [
        b.strip("()").split(":")[0].strip() for b in (extra_binders or [])
    ] + ["r"] + [hname for hname, _ in (hyps or [])] + ["h"]
    tactics = [f"  intro {' '.join(intro_names)}"]
    if helper_specs:
        tactics.extend(helper_specs)
    if extra_tactics:
        tactics.extend(extra_tactics)
    else:
        tactics.append("  simp only [*, Aeneas.Std.bind_ok] at h ⊢")
        tactics.append("  try omega")
    proof = "\n".join(tactics)
    return statement, proof


def elaborate_dir(
    module_dir: Path | str,
    *,
    crate_ns: str = "Contract",
    imports: tuple[str, ...] | list[str] = (),
    scan_report: dict | Path | None = None,
):
    """Elaborate an Aeneas module directory without axioms via `aeneas_module.elaborate_single`."""
    from . import aeneas_module
    return aeneas_module.elaborate_single(
        Path(module_dir),
        crate_ns=crate_ns,
        imports=tuple(imports),
        scan_report=scan_report,
    )


def verify_claims_on_module(
    claims: dict[str, tuple[str, str]],
    module_dir: Path | str,
    library: Path | str,
    out_dir: Path | str,
    *,
    crate_ns: str = "Contract",
    imports: tuple[str, ...] | list[str] = ("SorobanLeanAeneas.DraftBridge",),
    local: bool = True,
) -> dict[str, dict]:
    """Elaborate `module_dir` via `aeneas_module` (zero axioms) and verify each `(stmt, proof)`."""
    from . import aeneas_module
    elab = elaborate_dir(module_dir, crate_ns=crate_ns, imports=imports)
    lib_path = Path(library).resolve()
    out_root = Path(out_dir).resolve()
    results = {}
    for cid, (stmt, proof) in claims.items():
        claim_out = out_root / re.sub(r"[^A-Za-z0-9_.-]+", "_", cid)
        thm_name = re.sub(r"[^A-Za-z0-9_]", "_", f"srbl_claim_{cid}")
        try:
            receipt = aeneas_module.verify_theorem(
                lib_path, claim_out, elab, thm_name, stmt, proof, local=local
            )
            results[cid] = dict(ok=True, **receipt)
        except CheckError as error:
            results[cid] = dict(ok=False, error=str(error), name=thm_name)
    return results


def verify_claims_batch(
    claims: dict[str, tuple[str, str]],
    aeneas_bridge_dir: Path | str,
    *,
    imports: tuple[str, ...] = ("SorobanLeanAeneas.ResultLemmas", "SorobanLeanAeneas.Audit"),
    opens: tuple[str, ...] = ("Aeneas Aeneas.Std Result",),
) -> dict[str, tuple[bool, list[str], str]]:
    """Verify `{claim_id: (statement, proof)}` in a single batched Lean invocation.

    Falls back to per-claim Lean checking via `llbc_accounting.run_lean_batch` if
    any claim in the batch fails.
    """
    from . import llbc_accounting
    specs = {
        cid: (
            imports,
            tuple(m for m in imports if m != "SorobanLeanAeneas.Audit"),
            opens,
            "srbl_funs_claim",
            f"theorem srbl_funs_claim : {stmt} := by\n{proof}",
        )
        for cid, (stmt, proof) in claims.items()
    }
    return llbc_accounting.run_lean_batch(specs, aeneas_bridge_dir)
