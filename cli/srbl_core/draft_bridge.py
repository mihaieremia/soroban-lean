"""Bridge checked keyed-member drafts to the Aeneas extraction of their endpoint.

A keyed-member draft (`keyed_drafts`) is checked against SRBL's own straight-line
model of the member flow. This module states and checks the same fact about the
Aeneas extraction of the endpoint, built against the SDK shim:

1. Binding table. The draft's entry type, key family, member and deltas are
   resolved to Aeneas names: the entry structure in Types.lean, the endpoint's
   root definition, its arguments, and the storage read and write sites of the
   entry in the extracted call closure. Any binding that is missing or ambiguous
   stops the bridge with a named reason.
2. Obligation. The closure definitions that reach the entry read or write are
   copied with the read and the write as parameters. With `read` returning the
   prior entry `st`, a successful call stays successful when the write is
   guarded by `post.m = st.m + Σ ± delta`: so every write on that call satisfies
   the draft relation, for every `write`. Other externals stay `opaque`.
3. Discharge. `draft_bridge` (SorobanLeanAeneas.DraftBridge) walks the shared
   prefix of the two calls and closes the guard with the library delta lemmas.

The row earns `bridged_to_extraction` only when Lean checks the obligation. A row
that cannot be bridged keeps its status and gets `bridge.reason`.
"""
from pathlib import Path
import re
import subprocess

from . import aeneas_module
from .evidence import fingerprint
from .execution import CheckError, digest, require, write_json

STATUS = "bridged_to_extraction"
BRIDGE_OLEAN = ".lake/build/lib/lean/SorobanLeanAeneas/DraftBridge.olean"
ASSUMPTIONS = [
    "Trust the pinned Rust source, the SDK shim, and Charon and Aeneas extraction of the endpoint.",
    "Every external call except the entry read and write is an opaque function: the obligation holds "
    "for every behaviour of those calls.",
    "The entry read returns the prior entry for every key. The draft's own key analysis ties the read key "
    "to the write key.",
    "A guarded write that leaves a successful call successful means that every entry write on that call "
    "satisfies the draft relation.",
]

_STORAGE = {"persistent": "Persistent", "instance": "Instance", "temporary": "Temporary"}
_START = re.compile(r"^(/--|@\[|def\b|theorem\b|structure\b|inductive\b|instance\b|opaque\b|axiom\b|abbrev\b|namespace\b|end\b|mutual\b)")
_IDENT = r"[A-Za-z_][\w']*(?:\.[A-Za-z_«][\w'»]*)*"


class Unsupported(CheckError):
    pass


def _fail(reason):
    raise Unsupported(reason)


def declarations(text):
    """Top-level Aeneas declarations: [(qualified name, kind, text)] in file order."""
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
        if re.match(r"(def|theorem|structure|inductive|instance|opaque|axiom|abbrev|namespace|end)\b", line):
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
        m = re.search(r"^(def|theorem|structure|inductive|instance)\s*\n?\s*(" + _IDENT + r")", joined, re.M)
        if m:
            result.append((".".join(namespace + [m[2]]), m[1], joined))
    return result


def _body(block):
    """The text of a definition after its header."""
    return block.partition(":=")[2]


def _refs(text, names):
    """Names of `names` that occur as identifiers in `text`, written relative or qualified."""
    found = set()
    for token in re.findall(r"(?<![\w.'])" + _IDENT, text):
        for name in names.get(token, ()):
            found.add(name)
    return found


def _aliases(decls, namespaces):
    """Every spelling of a declaration name as it may appear in Funs.lean."""
    table = {}
    for name, _, _ in decls:
        table.setdefault(name, set()).add(name)
        for ns in namespaces:
            if name.startswith(ns + "."):
                table.setdefault(name[len(ns) + 1:], set()).add(name)
    return table


def _types(text, rust_name):
    """Lean names of Types.lean declarations whose Rust path ends in `rust_name`."""
    found = []
    for name, kind, block in declarations(text):
        path = re.search(r"\[([\w:]+)\]", block)
        if path and path[1].split("::")[-1] == rust_name and kind in ("structure", "inductive"):
            found.append(name)
    return found


def bind(predicate, root, funs, types, abi_inputs):
    """The binding table from draft terms to Aeneas names, or Unsupported with a reason."""
    scope = predicate["collection"]
    require(scope.get("kind") == "keyed_member", "not a keyed-member draft")
    storage = _STORAGE.get(scope.get("storage"))
    storage or _fail(f"storage `{scope.get('storage')}` has no shim read and write")
    entry_rust = (scope.get("entry_type") or "").split("::")[-1].split("<")[0]
    entries = _types(types, entry_rust)
    len(entries) == 1 or _fail(f"entry type `{entry_rust}` binds to {len(entries)} Aeneas types")
    family = re.fullmatch(r"(?:\w+::)*(\w+)::(\w+)(?:\(_\))?", scope.get("field") or "")
    family or _fail(f"key family `{scope.get('field')}` is not one enum variant")
    keys = [k for k in _types(types, family[1])
            if re.search(r"^\| " + re.escape(family[2]) + r"\b", dict((n, b) for n, _, b in declarations(types))[k], re.M)]
    len(keys) == 1 or _fail(f"key enum `{family[1]}` binds to {len(keys)} Aeneas types")
    member = scope.get("member") or ""
    re.fullmatch(r"[a-z_]\w*", member) or _fail(f"member `{member}` is not a field name")
    terms = predicate["relation"]["eq"][1]["add"][1]["sum"]
    deltas = []
    for term in terms:
        if "constant" in term:
            deltas.append((term["constant"], None))
            continue
        path = term["amount"]
        head = path.split(".")[0]
        head in abi_inputs or _fail(f"delta `{path}` is a computed local: no argument binds it")
        deltas.append((term["sign"], path))

    decls = declarations(funs)
    namespaces = sorted(set(re.findall(r"^namespace (\S+)", funs, re.M)) |
                        set(re.findall(r"^namespace (\S+)", types, re.M)), key=len, reverse=True)
    aliases = _aliases(decls, namespaces)
    by_name = {n: (k, b) for n, k, b in decls}
    root in by_name or _fail(f"endpoint root `{root}` is not an extracted definition")
    closure, pending = set(), [root]
    while pending:
        name = pending.pop()
        if name in closure:
            continue
        closure.add(name)
        pending.extend(_refs(by_name[name][1], aliases) - closure)
    entry = entries[0]
    short = {entry} | {entry[len(ns) + 1:] for ns in namespaces if entry.startswith(ns + ".")}
    get = re.compile(r"(" + _IDENT + r"\.storage\." + storage + r"\.get)\s+\(?(" +
                     "|".join(map(re.escape, sorted(short, key=len, reverse=True))) + r")\)?(?![\w.])")
    put = re.compile(r"(" + _IDENT + r"\.storage\." + storage + r"\.set)(?![\w.])")
    reads = {n: get.findall(by_name[n][1]) for n in closure if by_name[n][0] == "def"}
    writes = {n: put.findall(by_name[n][1]) for n in closure if by_name[n][0] == "def"}
    sum(map(len, reads.values())) >= 1 or _fail("no extracted read of the entry on the call path")
    count = sum(map(len, writes.values()))
    count == 1 or _fail(f"{count} {storage.lower()} writes on the call path, expected one entry write")
    externals = {s for sites in list(reads.values()) + list(writes.values()) for s in
                 (x[0] if isinstance(x, tuple) else x for x in sites)}
    prefixes = {e.split(".storage.")[0] for e in externals}
    len(prefixes) == 1 or _fail("entry reads and writes use different SDK paths")
    # Definitions that reach a site, directly or through another such definition.
    reaching = {n for n in closure if reads.get(n) or writes.get(n)}
    changed = True
    while changed:
        changed = False
        for n in closure - reaching:
            if by_name[n][0] == "def" and _refs(by_name[n][1], aliases) & reaching:
                reaching.add(n)
                changed = True
    for n in reaching:
        n in _refs(_body(by_name[n][1]), aliases) and _fail(f"`{n}` is recursive and reaches the entry")
        re.search(r"^\s*(partial_fixpoint|termination_by|decreasing_by)", by_name[n][1], re.M) and \
            _fail(f"`{n}` is a loop or recursion on the path to the entry")
    root in reaching or _fail("the endpoint root does not reach the entry")
    return dict(entry=entry, key=keys[0], member=member, storage=storage, sdk=prefixes.pop(),
                deltas=deltas, root=root, reaching=sorted(reaching), aliases=aliases, decls=by_name,
                get=get, put=put)


def _signature(block):
    """(binders text, explicit argument names, result type) of an Aeneas `def` returning `Result T`."""
    head = block[block.index("def"):]
    m = re.match(r"def\s*\n?\s*" + _IDENT + r"(.*?)\s*:\s*\n?\s*Result\s+(.+?)\s*\n?\s*:= ", head, re.S)
    m or _fail("the endpoint root does not return a Result")
    binders = m[1].strip()
    ("{" in binders or "[" in binders) and _fail("generic endpoint roots are not bridged")
    names = []
    for group in re.findall(r"\(([^():]+):", binders):
        names.extend(group.split())
    return binders, names, m[2].strip()


def _copy(name, block, table):
    """A parametrized copy: the entry read and write become `read` and `write`."""
    head, _, body = block.partition(":=")
    head = re.sub(r"^(def\s*\n?\s*)" + re.escape(_local(name, head)), lambda m: m[1] + "C." + name, head, 1, re.M)
    head = re.sub(r"(def\s+C\.\S+)", r"\1\n  (read : " + table["pers"] + " → " + table["key"] + " → Result (Option "
                  + table["entry"] + "))\n  (write : " + table["pers"] + " → " + table["key"] + " → " + table["entry"]
                  + " → Result Unit)", head, 1)
    body = table["get"].sub("read", body)
    body = table["put"].sub("write", body)
    for other in table["reaching"]:
        for alias in (a for a, ns in table["aliases"].items() if other in ns):
            body = re.sub(r"(?<![\w.'])" + re.escape(alias) + r"(?![\w'])",
                          "(C." + other + " read write)", body)
    head = re.sub(r"^/--[\s\S]*?-/\n", "", head)
    head = re.sub(r"^@\[[^\]]*\]\n", "", head, flags=re.M)
    return head + ":=" + body


def _local(name, head):
    m = re.search(r"def\s*\n?\s*(" + _IDENT + r")", head)
    return m[1]


def _inline(text):
    text = re.sub(r"^(module|public import .*|import .*|@\[expose\] public section)\n", "", text, flags=re.M)
    text = re.sub(r"@\[(rust_type|rust_fun)[^\]]*\]\s*\n(?=axiom)", "", text)
    text = re.sub(r"@\[(rust_type|rust_fun)\s*\n[^\]]*\]\s*\n(?=axiom)", "", text)
    return re.sub(r"^axiom ", "opaque ", text, flags=re.M)


def program(i, table, module):
    """The bridge Lean module and the obligation statement."""
    binders, names, result = _signature(table["decls"][table["root"]][1])
    path_guards = table.get("path_guards") or []
    pg_binders = "".join(f"    (h_pg{idx} : {pg})\n" for idx, pg in enumerate(path_guards))
    pg_intros = " ".join(f"h_pg{idx}" for idx in range(len(path_guards)))
    if table.get("kind") == "storage_frame":
        key_pred = table["key_pred"]
        guard = f"SorobanLeanAeneas.DraftBridge.key_guard (fun k : {table['key']} => {key_pred}) write"
        args = " ".join(names)
        statement = (f"∀ {binders}\n    (read : {table['pers']} → {table['key']} → Result (Option {table['entry']}))\n"
                     f"    (write : {table['pers']} → {table['key']} → {table['entry']} → Result Unit)\n"
                     f"    (r : {result}),\n"
                     + pg_binders
                     + f"    C.{table['root']} read write {args} = ok r →\n"
                     f"    C.{table['root']} read ({guard}) {args} = ok r")
        copies = "\n\n".join(_copy(n, table["decls"][n][1], table) for n in _order(table))
        header = ("import SorobanLean.ProofAudit\nimport SorobanLeanAeneas.DraftBridge\n\n"
                  "open Aeneas Aeneas.Std Result ControlFlow Error\n"
                  "set_option linter.unusedSimpArgs false\n\n"
                  + module + f"\n\nnamespace Bridge{i}\n\nopen {' '.join(table['opens'])}\n\n" + copies + "\n\n")
        unfold = ", ".join("C." + n for n in table["reaching"])
        intro_tail = f" {pg_intros}" if pg_intros else ""
        proof = ("  intro " + " ".join(names) + f" read write r{intro_tail} h\n"
                 f"  simp only [{unfold}, Aeneas.Std.bind_assoc_eq] at h ⊢\n"
                 "  draft_bridge")
        return header, statement, proof

    sign = lambda s: "+" if s > 0 else "-"
    total = " ".join(f"{sign(s)} ({abs(s)} : Int)" if p is None else f"{sign(s)} ({p}).val"
                     for s, p in table["deltas"])
    m = table["member"]
    guard = (f"SorobanLeanAeneas.DraftBridge.guard (fun v : {table['entry']} => "
             f"v.{m}.val = st.{m}.val {total}) write")
    args = " ".join(names)
    statement = (f"∀ {binders}\n    (read : {table['pers']} → {table['key']} → Result (Option {table['entry']}))\n"
                 f"    (write : {table['pers']} → {table['key']} → {table['entry']} → Result Unit)\n"
                 f"    (st : {table['entry']}) (r : {result}),\n"
                 + pg_binders
                 + f"    (∀ p k, read p k = ok (some st)) →\n"
                 f"    C.{table['root']} read write {args} = ok r →\n"
                 f"    C.{table['root']} read ({guard}) {args} = ok r")
    copies = "\n\n".join(_copy(n, table["decls"][n][1], table) for n in _order(table))
    header = ("import SorobanLean.ProofAudit\nimport SorobanLeanAeneas.DraftBridge\n\n"
              "open Aeneas Aeneas.Std Result ControlFlow Error\n"
              "set_option linter.unusedSimpArgs false\n\n"
              + module + f"\n\nnamespace Bridge{i}\n\nopen {' '.join(table['opens'])}\n\n" + copies + "\n\n")
    unfold = ", ".join("C." + n for n in table["reaching"])
    intro_tail = f" {pg_intros}" if pg_intros else ""
    proof = ("  intro " + " ".join(names) + f" read write st r{intro_tail} hread h\n"
             f"  simp only [{unfold}, hread, Aeneas.Std.bind_assoc_eq] at h ⊢\n"
             "  draft_bridge")
    return header, statement, proof


def _order(table):
    """Copies in dependency order: a copy follows every copy it calls."""
    done, order = set(), []

    def visit(n):
        if n in done:
            return
        done.add(n)
        for other in sorted(_refs(table["decls"][n][1], table["aliases"]) & set(table["reaching"])):
            if other != n:
                visit(other)
        order.append(n)
    for n in table["reaching"]:
        visit(n)
    return order


def extract(row, scan, folder, library, *, ir=None):
    """Extract the endpoint's package against the SDK shim; return (root, module dir, inputs, llbc)."""
    from . import arg_validation, funs_claims
    from .extraction import link_sources
    from .native_extract import native_origin
    from .project import bridge_paths, cargo_metadata, contract_targets, shim_cargo_file
    from .scan import scan_extract
    target, = row["entrypoints"]
    package, name = target.split("::")
    project = scan["packages"][package]
    ep, = [e for e in project["endpoints"] if e["name"] == name]
    existing_aeneas = project.get("aeneas_dir") or project.get("funs_dir")
    module = Path(existing_aeneas) if existing_aeneas and (Path(existing_aeneas) / "Funs.lean").is_file() else None
    if module is None:
        module = arg_validation._resolve_scan_module(scan, package, name)
    if module is not None and (module / "Funs.lean").is_file():
        lean_root = None
        ep_ir = (ir or {}).get("endpoints", {}).get(target)
        llbc_path = ((ep_ir or {}).get("root") or {}).get("llbc_path")
        idx = funs_claims.FunsIndex.from_directory(module)
        if llbc_path:
            try:
                lean_root = idx.resolve_fn(llbc_path)
            except funs_claims.ResolutionError:
                lean_root = None
        if lean_root is None:
            fn_info = idx.resolve_endpoint(target)
            if fn_info is not None:
                lean_root = fn_info.get("name")
        if lean_root is None:
            mod_str = str(module.resolve())
            for ev in ep.get("evidence") or []:
                art = ev.get("artifact")
                if art and str(Path(art).resolve().parent) == mod_str and len(ev.get("lean") or []) == 1:
                    lean_root = ev["lean"][0]
                    break
        if lean_root is None:
            try:
                lean_root, _ = native_origin(ep)
            except CheckError:
                lean_root = None
        if lean_root is not None:
            llbc_candidate = module.parent / "contract.llbc"
            if not llbc_candidate.is_file():
                wasm_p = (project.get("wasm") or {}).get("path")
                if isinstance(wasm_p, str):
                    alt = Path(wasm_p).resolve().parent / "native" / "contract.llbc"
                    if alt.is_file():
                        llbc_candidate = alt
            return lean_root, module, [a["name"] for a in ep["abi"]["inputs"]], llbc_candidate
    root, origin = native_origin(ep)
    workspace = Path(scan["workspace"])
    _, shim = bridge_paths(library)
    candidates = [(pkg, t) for pkg, t in contract_targets(cargo_metadata(workspace, workspace / "Cargo.toml"))
                  if pkg["name"] == package]
    len(candidates) == 1 or _fail("expected one contract crate for the package")
    pkg, crate = candidates[0]
    source = Path(crate["src_path"]).resolve()
    audit = folder / "shim"
    if not (audit / "extraction.json").is_file():
        audit.mkdir(parents=True, exist_ok=True)
        try:
            (audit / "Cargo.toml").write_text(shim_cargo_file(pkg, source, shim, audit))
        except CheckError as error:
            _fail(f"shim extraction: {error}")
        attempt, _ = scan_extract("shim", audit, audit, 300)
        write_json(audit / "extraction.json", attempt)
        attempt["status"] == "generated" or _fail("shim extraction failed")
    module = audit / "EndpointScan"
    lean_root = None
    ep_ir = (ir or {}).get("endpoints", {}).get(target)
    llbc_path = ((ep_ir or {}).get("root") or {}).get("llbc_path")
    if llbc_path:
        try:
            lean_root = funs_claims.FunsIndex.from_dir(module).resolve_fn(llbc_path)
        except funs_claims.ResolutionError:
            lean_root = None
    if lean_root is None:
        functions = link_sources(audit / "contract.llbc", module / "Funs.lean", full_span=True)
        matches = [f for f in functions if f["local"] and f["public"] and f["contract_method"]
                   and f["name"] == ep["name"] and f["span"] == origin["span"]]
        len(matches) == 1 and len(matches[0]["lean_candidates"]) == 1 or _fail("ambiguous endpoint root")
        lean_root, = matches[0]["lean_candidates"]
    lean_root.split(".")[1:] == root.split(".")[1:] or _fail("shim root differs from the native root")
    return lean_root, module, [a["name"] for a in ep["abi"]["inputs"]], audit / "contract.llbc"


def _batch_check(items, bridge, batch_dir, lean_ctx):
    """Check multiple Bridge{i} claims from the same module in one Lean batch."""
    from . import evidence
    from .map_drafts import signature_hashes, statement_hashes, theorem_commands

    batch_dir.mkdir(parents=True, exist_ok=True)
    preamble = (
        "import SorobanLean.ProofAudit\nimport SorobanLeanAeneas.DraftBridge\n\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n"
        "set_option linter.unusedSimpArgs false\n\n"
        + items[0]["module_text"] + "\n\n"
    )
    names = [it["theorem"] for it in items]
    sig_parts = [preamble]
    proof_parts = [preamble]
    for it in items:
        ns_body = it["ns_header"]
        sig_parts.append(ns_body + f"def claim : Prop :=\n  {it['statement']}\n\nend Bridge{it['i']}\n\n")
        proof_parts.append(ns_body + f"theorem claim : {it['statement']} := by\n{it['proof']}\n\nend Bridge{it['i']}\n\n")
    sig_src = "".join(sig_parts)
    sig_file = batch_dir / "BatchSignatures.lean"
    sig_file.write_text(sig_src)
    expected = signature_hashes(sig_file, names, bridge, batch_dir)

    proof_src = "".join(proof_parts) + theorem_commands(names, True) + "\n#assert_module_standard_axioms\n"
    cmd, env = lean_ctx
    for label in ("BatchProof", "BatchReplay"):
        path = batch_dir / f"{label}.lean"
        log = batch_dir / f"{label}.log"
        path.write_text(proof_src)
        proc = subprocess.run([*cmd, "--root", str(batch_dir), str(path)], cwd=bridge, env=env,
                              capture_output=True, text=True, timeout=240)
        log.write_text((proc.stdout or "") + "\n" + (proc.stderr or ""))
        require(proc.returncode == 0, f"batch {label} failed")
        require(statement_hashes(log, names) == expected and path.read_text() == proof_src
                and sig_file.read_text() == sig_src, "map draft batch changed")

    out = {}
    for it in items:
        it["lean_dir"].mkdir(parents=True, exist_ok=True)
        (it["lean_dir"] / "Signatures.lean").write_text(it["signature"])
        (it["lean_dir"] / "Proof.lean").write_text(it["body"])
        out[it["i"]] = (expected[it["theorem"]], evidence.digest(it["lean_dir"] / "Proof.lean"))
    return out


def _prepare(i, row, scan, out, library, *, ir=None, shim_cache=None):
    from . import funs_claims
    folder = out / "draft-bridge" / f"draft-{i}"
    target, = row["entrypoints"]
    package = target.split("::")[0]
    shim_folder = (shim_cache[package] if shim_cache is not None and package in shim_cache
                   else (out / "draft-bridge" / f"shim-{package}" if shim_cache is not None else folder))
    if shim_cache is not None:
        shim_cache[package] = shim_folder
    root, module, inputs, llbc_file = extract(row, scan, shim_folder, library, ir=ir)
    funs = (module / "Funs.lean").read_text()
    types = (module / "Types.lean").read_text()
    table = bind(row["predicate"], root, funs, types, inputs)
    table["pers"] = f"{table['sdk']}.storage.{table['storage']}"
    table["opens"] = sorted({n.split(".")[0] for n in (root, table["entry"], table["key"])})
    ep_ir = (ir or {}).get("endpoints", {}).get(target)
    conds = row.get("path_conditions")
    if conds is None and ep_ir and row.get("path_index") is not None:
        paths = ep_ir.get("paths") or []
        pidx = row["path_index"]
        if 0 <= pidx < len(paths):
            conds = paths[pidx].get("conditions")
    if conds:
        fidx = funs_claims.FunsIndex.from_dir(module)
        table["path_guards"] = [funs_claims.path_guard_to_lean(c, fidx) for c in conds]
    elab = aeneas_module.elaborate_single(
        module,
        crate_ns=package.replace("-", "_"),
        imports=("SorobanLean.ProofAudit", "SorobanLeanAeneas.DraftBridge"),
    )
    text = elab.prelude
    header, statement, proof = program(i, table, text)
    bridge = library / "aeneas-bridge"
    (bridge / BRIDGE_OLEAN).is_file() or _fail("the draft bridge library is not built: run `lake build "
                                               "SorobanLeanAeneas.DraftBridge` in aeneas-bridge")
    theorem = f"Bridge{i}.claim"
    signature = header + f"def claim : Prop :=\n  {statement}\n\nend Bridge{i}\n"
    body = header + f"theorem claim : {statement} := by\n{proof}\n\nend Bridge{i}\n"
    ns_marker = f"namespace Bridge{i}\n"
    ns_header = header[header.index(ns_marker):]
    return dict(
        i=i, row=row, folder=folder, llbc_file=llbc_file, lean_dir=folder / "lean", root=root, module=module,
        funs_sha256=digest(module / "Funs.lean"), module_text=text, ns_header=ns_header,
        table=table, statement=statement, proof=proof, theorem=theorem,
        signature=signature, body=body, bridge=bridge,
    )


def _finalize(prep, statement_sha256, proof_sha256):
    from . import diverging_calls
    table = prep["table"]
    binding = dict(root=prep["root"], entry=table["entry"], key=table["key"], member=table["member"],
                   storage=table["storage"], read=f"{table['pers']}.get", write=f"{table['pers']}.set",
                   deltas=[dict(sign=s, constant=True) if p is None else dict(sign=s, argument=p)
                           for s, p in table["deltas"]],
                   parametrized=table["reaching"])
    diverging_calls.bind(binding, prep["llbc_file"])
    return dict(status=STATUS, theorem=prep["theorem"], statement_sha256=statement_sha256,
                proof_sha256=proof_sha256, binding=binding, funs_sha256=prep["funs_sha256"],
                proof=str((prep["lean_dir"] / "Proof.lean").relative_to(prep["folder"].parents[1])))


def check(i, row, scan, out, library, *, ir=None):
    prep = _prepare(i, row, scan, out, library, ir=ir)
    from .map_drafts import _check
    statement_sha256, proof_sha256 = _check(prep["lean_dir"], prep["bridge"], prep["theorem"], prep["body"], prep["signature"])
    return _finalize(prep, statement_sha256, proof_sha256)


def discharge(rows, scan, out, library, *, ir=None):
    """Bridge each checked keyed-member draft to the extraction, or record why not."""
    from . import lean_env
    from .evidence import fingerprint
    drafts = [r for r in rows
              if r.get("status") in ("open", "ungrounded_shadow_blocked", "checked_under_model")
              and (r.get("predicate") or {}).get("operation") == "keyed_member_reconciliation"]
    prepared = []
    errors = {}
    shim_cache = {}
    for i, row in enumerate(drafts):
        try:
            prepared.append(_prepare(i, row, scan, out, library, ir=ir, shim_cache=shim_cache))
        except (CheckError, OSError, subprocess.TimeoutExpired, ValueError) as error:
            errors[i] = str(error) or type(error).__name__

    results = {}
    by_mod = {}
    for prep in prepared:
        by_mod.setdefault((str(prep["bridge"]), prep["funs_sha256"]), []).append(prep)
    for gidx, ((bridge_str, _), group) in enumerate(by_mod.items()):
        if len(group) > 1:
            bridge = Path(bridge_str)
            lean_ctx = lean_env.resolve(bridge)
            try:
                hashes = _batch_check(group, bridge, out / "draft-bridge" / f"batch-{gidx}", lean_ctx)
                for prep in group:
                    results[prep["i"]] = _finalize(prep, *hashes[prep["i"]])
                continue
            except (CheckError, OSError, subprocess.TimeoutExpired, ValueError):
                pass
        for prep in group:
            try:
                from .map_drafts import _check
                sh, ph = _check(prep["lean_dir"], prep["bridge"], prep["theorem"], prep["body"], prep["signature"])
                results[prep["i"]] = _finalize(prep, sh, ph)
            except (CheckError, OSError, subprocess.TimeoutExpired, ValueError) as error:
                errors[prep["i"]] = str(error) or type(error).__name__

    for i, row in enumerate(drafts):
        if i in errors:
            reason = errors[i]
            row["bridge"] = dict(status="not_bridged", reason=reason)
            row["diagnostics"] = list(dict.fromkeys(row.get("diagnostics", []) + [f"draft bridge: {reason}"]))
            row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
            continue
        result = results[i]
        report = dict(format="srbl-draft-bridge-v1", draft=row["id"], **result,
                      assumptions=ASSUMPTIONS)
        report["sha256"] = fingerprint(report)
        path = out / "draft-bridge" / f"draft-{i}" / "report.json"
        write_json(path, report)
        row["assumptions"] = list(dict.fromkeys(row["assumptions"] + ASSUMPTIONS))
        row["bridge"] = dict(status=STATUS, report=str(path.relative_to(out)), receipt=report["sha256"],
                             theorem=result["theorem"])
        row["theorem_types"] = dict(row.get("theorem_types", {}), **{result["theorem"]: result["statement_sha256"]})
        row["status"] = STATUS
        row["proof"] = STATUS
        row.setdefault("replay", "passed")
        row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
