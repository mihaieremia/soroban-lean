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


def source_inventory(llbc, scan_metadata=False):
    """Summarize statically resolved direct calls in the pinned Charon format."""
    data = json.loads(llbc.read_text())["translated"]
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
    return list(functions.values())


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
