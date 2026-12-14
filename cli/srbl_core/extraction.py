"""Wasm interfaces, Rust call inventories and generated Lean source links."""

import json
import re

from .execution import binaries, doctor, require, run, write_json
from .manifest import load, project_path


def inventory(wasm):
    raw = run(["stellar", "contract", "info", "interface", "--wasm", wasm, "--output", "json"], wasm.parent)
    return [e["function_v0"] for e in json.loads(raw) if "function_v0" in e]


def normalized(text):
    # Charon emits absolute source paths for SDK dependency declarations.
    return re.sub(r"(Source: ')[^'\n]*/aeneas-bridge/", r"\1<aeneas-bridge>/", text)


def extract_commands(m, out):
    charon, aeneas = binaries()
    llbc = out / "contract.llbc"
    return [
        ("charon", [charon, "cargo", "--preset=aeneas", "--dest-file", llbc]),
        ("aeneas", [aeneas, "-backend", "lean", "-use-lean-modules",
                    str(m["lean_modules"]).lower(), "-dest", out, "-subdir",
                    m["module"], "-split-files", llbc]),
    ]


_TY_KINDS = {"Adt", "Ref", "TypeVar", "Array", "Slice", "Scalar", "RawPtr", "FnPtr", "Never", "Str",
             "Literal", "TraitType", "DynTrait", "FnDef", "PtrMetadata", "Error"}


def _hash_consed(data):
    """Charon serializes each type or span once as {"Value": [id, x]}; later uses are {"Deduplicated": id}.

    Types and spans have separate id spaces, told apart by payload shape.
    """
    types, spans, pending = {}, {}, [data]
    while pending:
        node = pending.pop()
        if isinstance(node, dict):
            value = node.get("Value")
            if len(node) == 1 and isinstance(value, list) and len(value) == 2 and isinstance(value[0], int):
                payload = value[1]
                if isinstance(payload, dict) and len(payload) == 1 and next(iter(payload)) in _TY_KINDS:
                    types.setdefault(value[0], payload)
                elif isinstance(payload, dict) and isinstance(payload.get("data"), dict) and "beg" in payload["data"]:
                    spans.setdefault(value[0], payload)
            pending.extend(node.values())
        elif isinstance(node, list):
            pending.extend(node)
    return types, spans


def _ty(node, table):
    """Unwrap one Untagged / Value / Deduplicated type node."""
    for _ in range(8):
        if not isinstance(node, dict) or len(node) != 1:
            return node
        key, value = next(iter(node.items()))
        if key == "Untagged":
            node = value
        elif key == "Value" and isinstance(value, list) and len(value) == 2:
            node = value[1]
        elif key == "Deduplicated":
            node = table.get(value)
        else:
            return node
    return None


def item_path(parts, type_names, table, trait_selves=None):
    """`a::b::{Ty}::m` with an impl's self type rendered by name (inherent or trait impl), else `{impl}`."""
    out = []
    for part in parts:
        if "Ident" in part:
            out.append(part["Ident"][0])
        elif "Impl" in part:
            impl = part["Impl"]
            if isinstance(impl, dict) and "Trait" in impl:
                ty = _ty((trait_selves or {}).get(impl["Trait"]), table)
            else:
                ty = _ty((impl.get("Ty") or {}).get("skip_binder"), table) if isinstance(impl, dict) else None
            adt = ty.get("Adt") if isinstance(ty, dict) else None
            name = type_names.get(adt.get("id")) if isinstance(adt, dict) else None
            out.append("{" + name + "}" if name else "{impl}")
    return "::".join(out)


def _call_sites(body, decls, type_names, table, spans, trait_selves=None):
    """Each statically resolved call with its callee path and source lines."""
    sites, pending = [], [body]
    while pending:
        node = pending.pop()
        if isinstance(node, dict):
            kind = node.get("kind")
            call = kind["Call"].get("call") if isinstance(kind, dict) and isinstance(kind.get("Call"), dict) else None
            if isinstance(call, dict) and "span" in node:
                target = call.get("func", {}).get("Regular", {}).get("kind", {}).get("Fun")
                span = node["span"]
                if isinstance(span, dict) and "Deduplicated" in span:
                    span = spans.get(span["Deduplicated"], {})
                elif isinstance(span, dict) and "Value" in span:
                    span = span["Value"][1]
                span = span.get("Untagged", span) if isinstance(span, dict) else {}
                data = span.get("data", {}) if isinstance(span, dict) else {}
                beg, end = data.get("beg") or {}, data.get("end") or {}
                callee = decls.get(target)
                if callee is not None and beg.get("line") and end.get("line"):
                    sites.append(dict(line=beg["line"], end_line=end["line"],
                                      callee=item_path(callee["item_meta"]["name"], type_names, table,
                                                       trait_selves)))
            pending.extend(node.values())
        elif isinstance(node, list):
            pending.extend(node)
    return sorted(sites, key=lambda s: (s["line"], s["end_line"], s["callee"]))


def source_inventory(llbc, scan_metadata=False):
    """Summarize statically resolved direct calls in the pinned Charon format."""
    data = json.loads(llbc.read_text())["translated"]
    if scan_metadata:
        table, spans = _hash_consed(data)
        type_names = {t["def_id"]: "::".join(p["Ident"][0] for p in t["item_meta"]["name"] if "Ident" in p)
                      for t in filter(None, data.get("type_decls", []))}
        decls = {f["def_id"]: f for f in filter(None, data["fun_decls"])}
        # A trait impl's self type is the first type argument of the implemented trait.
        trait_selves = {impl["def_id"]: (impl["impl_trait"]["generics"]["types"] or [None])[0]
                        for impl in filter(None, data.get("trait_impls", []))}
    files = {f["id"]: f["name"].get("Local") for f in data["files"] if f}
    functions = {}
    simple_impls = scan_trait_impls(data) if scan_metadata else {}
    for fun in filter(None, data["fun_decls"]):
        meta = fun["item_meta"]
        names = [name["Ident"][0] for name in meta["name"] if "Ident" in name]
        if not names:
            continue
        span = meta["span"].get("Untagged", {}).get("data", {})
        functions[fun["def_id"]] = {
            "id": fun["def_id"], "name": names[-1], "path": "::".join(names),
            "file": files.get(span.get("file_id")), "line": span.get("beg", {}).get("line"),
            "local": meta["is_local"], "public": meta["attr_info"]["public"],
            "body_available": isinstance(fun["body"], dict) and "Structured" in fun["body"],
            "calls": [], "unresolved_calls": 0,
        }
        if scan_metadata:
            functions[fun["def_id"]]["span"] = {key: span.get(key) for key in ("beg", "end")}
            functions[fun["def_id"]]["qualified"] = item_path(meta["name"], type_names, table, trait_selves)
            functions[fun["def_id"]]["contract_method"] = (
                any("Impl" in part for part in meta["name"])
                and {"DocComment": "srbl:soroban-entrypoint"} in meta["attr_info"]["attributes"]
            )
            trait = next((simple_impls.get(part["Impl"].get("Trait")) for part in meta["name"]
                          if "Impl" in part and "Trait" in part["Impl"]), None)
            if trait:
                functions[fun["def_id"]]["selector"] = f"{{impl {trait} for _}}::{names[-1]}"
        if not functions[fun["def_id"]]["body_available"]:
            continue
        if scan_metadata and meta["is_local"]:
            functions[fun["def_id"]]["call_sites"] = _call_sites(fun["body"], decls, type_names, table, spans,
                                                                 trait_selves)
        pending = [fun["body"]]
        while pending:
            node = pending.pop()
            if isinstance(node, dict):
                if "Call" in node:
                    target = node["Call"]["call"]["func"].get("Regular", {}).get("kind", {}).get("Fun")
                    if isinstance(target, int):
                        functions[fun["def_id"]]["calls"].append(target)
                    else:
                        functions[fun["def_id"]]["unresolved_calls"] += 1
                pending.extend(node.values())
            elif isinstance(node, list):
                pending.extend(node)
        functions[fun["def_id"]]["calls"] = sorted(set(functions[fun["def_id"]]["calls"]))
    if scan_metadata:
        _references(data, functions)
    return list(functions.values())


def _closure_body(decl, depth):
    """A closure's call method nested directly under a function: `…::{impl}::call*`."""
    tail = decl["item_meta"]["name"][depth:]
    return (len(tail) == 2 and "Impl" in tail[0]
            and tail[1].get("Ident", [None])[0] in ("call", "call_mut", "call_once"))


def _references(data, functions):
    """Functions a body passes as values: fn items (`FnDef` types) and the closures it defines.

    A batch runner calls such a leg through an unresolved indirect call; these
    edges let the helper closure follow the leg's static body all the same.
    """
    decls = {f["def_id"]: f for f in filter(None, data["fun_decls"])}
    names = {ident: json.dumps(f["item_meta"]["name"]) for ident, f in decls.items()}
    for ident, fun in decls.items():
        row = functions.get(ident)
        if row is None or not row["local"] or not isinstance(fun["body"], dict):
            continue
        refs, pending = set(), [fun["body"]]
        while pending:
            node = pending.pop()
            if isinstance(node, dict):
                fndef = node.get("FnDef")
                if isinstance(fndef, dict):
                    target = (fndef.get("skip_binder") or {}).get("kind", {}).get("Fun")
                    if isinstance(target, int) and target in functions:
                        refs.add(target)
                pending.extend(node.values())
            elif isinstance(node, list):
                pending.extend(node)
        prefix = names[ident][:-1] + ","
        own = len(decls[ident]["item_meta"]["name"])
        # Closures defined in the body: nested items named under this function's path whose own
        # name is a closure body (`{impl}::call|call_mut|call_once`). Other nested items, such as
        # Charon's `{Builtin}` shims for key constructions, are not passed values.
        nested = {other for other, name in names.items() if other != ident and name.startswith(prefix)
                  and functions.get(other, {}).get("local") and _closure_body(decls[other], own)}
        refs.discard(ident)
        row["refs"] = sorted(refs)
        row["closures"] = sorted(nested)


def scan_trait_impls(data):
    traits = {}
    for trait in filter(None, data["trait_decls"]):
        parts = trait["item_meta"]["name"]
        if all("Ident" in part for part in parts):
            traits[trait["def_id"]] = "::".join(part["Ident"][0] for part in parts)
    return {impl["def_id"]: traits[impl["impl_trait"]["id"]]
            for impl in filter(None, data["trait_impls"])
            if impl["impl_trait"]["id"] in traits and len(impl["impl_trait"]["generics"]["types"]) == 1}


def lean_source_map(funs, *, full_span=False):
    """Read source spans from definitions emitted by the pinned Aeneas backend."""
    namespace = None
    span = None
    continued_def = False
    result = {}
    for line in funs.read_text().splitlines():
        ns = re.fullmatch(r"namespace ([\w.]+)", line)
        if ns:
            namespace = ns[1]
        source = re.match(r"    Source: '([^']+)', lines (\d+):", line)
        if source:
            span = (source[1], int(source[2]))
            if full_span:
                bounds = re.match(r"(\d+)-(\d+):(\d+)", line[source.end():])
                span = (*span, *map(int, bounds.groups())) if bounds else None
        if line == "def":
            continued_def = True
            continue
        definition = re.match(r"\s+([\w.]+)", line) if continued_def else re.match(r"def\s+([\w.]+)", line)
        if definition and span:
            name = definition[1]
            result.setdefault(span, []).append(f"{namespace}.{name}" if namespace else name)
        if continued_def or line.startswith("def"):
            span = None
        continued_def = False
    return result


def linked_inventory(directory, module, scan_metadata=False):
    return link_sources(directory / "contract.llbc", directory / module / "Funs.lean", scan_metadata)


def link_sources(llbc, lean_file, scan_metadata=False, *, full_span=False):
    functions = source_inventory(llbc, scan_metadata or full_span)
    spans = lean_source_map(lean_file, full_span=full_span)
    for fun in functions:
        key = (fun["file"], fun["line"])
        if full_span:
            span = fun["span"]
            begin, end = span["beg"] or {}, span["end"] or {}
            key = (*key, begin.get("col"), end.get("line"), end.get("col"))
        fun["lean_candidates"] = spans.get(key, [])
    return functions


def endpoint_sources(endpoints, functions):
    return {
        endpoint: [{"id": fun["id"], "lean": fun["lean_candidates"]}
                   for fun in functions if fun["local"] and fun["public"] and fun["name"] == endpoint]
        for endpoint in sorted(endpoints)
    }


def call_graph(functions, entries):
    by_id = {f["id"]: f for f in functions}
    pending = [entry["id"] for entry in entries]
    visited = set()
    while pending:
        fn = pending.pop()
        if fn in visited:
            continue
        visited.add(fn)
        if fn in by_id:
            pending.extend(by_id[fn]["calls"])
    reachable = [by_id[fn] for fn in sorted(visited & by_id.keys())]
    return {
        "source_candidates": entries,
        "reachable_static_functions": reachable,
        "body_unavailable": [f["id"] for f in reachable if not f.get("body_available", False)],
        "unresolved_calls": sum(f["unresolved_calls"] for f in reachable),
        "missing_function_ids": sorted(visited - by_id.keys()),
    }


def discovered_calls(endpoints, functions):
    """Follow statically resolved calls, retaining opaque and unresolved boundaries."""
    return {endpoint: call_graph(functions, entries)
            for endpoint, entries in endpoint_sources(endpoints, functions).items()}


def extract(manifest, output):
    root, m = load(manifest)
    audit = project_path(root, m["audit"])
    tools = doctor(project_path(root, m["lean"]))
    require(all(tools[name]["ok"] for name in ("charon", "aeneas")), "extraction toolchain check failed; run srbl doctor")
    output.mkdir(parents=True, exist_ok=False)
    for stage, argv in extract_commands(m, output):
        run(argv, audit.parent, output / f"{stage}.log")
    inventory_path = output / "rust-inventory.json"
    write_json(inventory_path, linked_inventory(output, m["module"]))
    return {"status": "extracted", "directory": str(output / m["module"]), "rust_inventory": str(inventory_path)}
