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
            decl = Decl(
                lean_name=lean_name,
                kind=kind,
                block=block,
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


def term_to_lean(term: dict, index: FunsIndex | None = None, read_vars: dict[str, str] | None = None) -> str:
    """Translate a `SPEC.md` IR `Term` into a Lean expression over `Funs` binders."""
    if not isinstance(term, dict):
        raise ResolutionError(f"invalid term: {term!r}")
    kind = term.get("kind") or next(iter(term))
    if kind == "Arg":
        name = term["name"]
        path = term.get("path") or []
        return ".".join([name, *path])
    if kind == "Const":
        val = term["value"]
        ty = str(term.get("ty", ""))
        if isinstance(val, bool):
            return "true" if val else "false"
        if "i128" in ty.lower():
            return f"({val}#i128)"
        if "u128" in ty.lower():
            return f"({val}#u128)"
        if "u32" in ty.lower():
            return f"({val}#u32)"
        if "u64" in ty.lower():
            return f"({val}#u64)"
        return f"({val} : Int)"
    if kind == "Ctor":
        adt = term["adt"]
        variant = term["variant"]
        ctor = index.resolve_ctor(adt, variant) if index else f"{adt}.{variant}"
        fields = [term_to_lean(f, index, read_vars) for f in term.get("fields", [])]
        return f"({ctor} {' '.join(fields)})" if fields else ctor
    if kind == "Field":
        base = term_to_lean(term["term"], index, read_vars)
        return f"({base}).{term['field']}"
    if kind == "Read":
        eid = term["effect_id"]
        if read_vars and eid in read_vars:
            return read_vars[eid]
        return f"read_{eid}"
    if kind == "Op":
        op = term["op"]
        args = [term_to_lean(a, index, read_vars) for a in term.get("args", [])]
        op_map = {"add": "+", "sub": "-", "mul": "*", "div": "/", "eq": "=", "ne": "≠",
                  "lt": "<", "le": "≤", "gt": ">", "ge": "≥", "and": "&&", "or": "||"}
        sym = op_map.get(op)
        if not sym or len(args) != 2:
            raise ResolutionError(f"unsupported Op `{op}`")
        return f"({args[0]} {sym} {args[1]})"
    if kind == "Unwrap":
        return term_to_lean(term["term"], index, read_vars)
    raise ResolutionError(f"unsupported IR term kind `{kind}`")


def path_guard_to_lean(cond: dict, index: FunsIndex | None = None, read_vars: dict[str, str] | None = None) -> str:
    """Translate a `SPEC.md` `Path.conditions` entry `{term, holds}` into a Lean `Prop`."""
    expr = term_to_lean(cond["term"], index, read_vars)
    holds = cond.get("holds", True)
    return expr if holds else f"¬ ({expr})"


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
