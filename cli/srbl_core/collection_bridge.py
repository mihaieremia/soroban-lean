"""Checked collection adapters for selected native Soroban SDK endpoints."""
from pathlib import Path
import sys

from . import diverging_calls
from .execution import digest, require, run, write_json
from .extraction import call_graph, link_sources
from .manifest import IDENT
from .project import bridge_paths, cargo_metadata, contract_targets, shim_cargo_file
from .scan import scan_extract


def extract_collection(workspace, package, ep, origin, folder, library):
    """Match the native source, replace only SDK dependency, and check each external."""
    from .source_replay import prepare

    bridge, shim = bridge_paths(library)
    candidates = [(pkg, target) for pkg, target in contract_targets(
        cargo_metadata(workspace, workspace / "Cargo.toml")) if pkg["name"] == package]
    require(len(candidates) == 1, "expected one collection crate")
    pkg, target = candidates[0]
    source = Path(target["src_path"]).resolve()
    native = Path(origin["file"])
    require(source in ((workspace / native).resolve(), (Path(pkg["manifest_path"]).parent / native).resolve()),
            "expected the native method in the library source")
    audit = folder / "collection"
    audit.mkdir(parents=True)
    (audit / "Cargo.toml").write_text(shim_cargo_file(pkg, source, shim, audit))
    attempt, _ = scan_extract("shim", audit, audit, 300)
    write_json(audit / "extraction.json", attempt)
    require(attempt["status"] == "generated", "collection shim extraction failed")
    module = audit / "EndpointScan"
    functions = link_sources(audit / "contract.llbc", module / "Funs.lean", full_span=True)
    matches = [f for f in functions if f["local"] and f["public"] and f["contract_method"]
               and f["name"] == ep["name"] and f["span"] == origin["span"] and f["file"]
               and (audit / f["file"]).resolve() == source]
    require(len(matches) == 1 and len(matches[0]["lean_candidates"]) == 1, "ambiguous collection method")
    root, = matches[0]["lean_candidates"]
    require(IDENT.fullmatch(root) and root.split(".")[1:] == origin["lean"][0].split(".")[1:],
            "collection root differs from native root")
    graph = call_graph(functions, matches)
    write_json(audit / "closure.json", graph)
    external = [f for f in graph["reachable_static_functions"] if not f["body_available"]]
    require(external and not graph["missing_function_ids"] and not graph["unresolved_calls"]
            and all(f["path"].startswith("soroban_sdk_aeneas_shim::") for f in external),
            "unsupported collection dependencies")
    lean = folder / "lean"
    lean.mkdir()
    prepare(lean, library)
    stage = bridge / "scripts/bind_collections.py"
    run([sys.executable, "-I", stage, module, lean], audit, folder / "bindings.log", timeout=60)
    write_json(lean / "rust-inventory.json", functions)
    sources = [stage, bridge / "SorobanCollectionExternals.lean", bridge / "SorobanCollectionModel.lean",
               *(bridge / "rust").glob("soroban-sdk-aeneas-*/src/*.rs")]
    adapter = dict(native=origin["lean"][0], kind="collection",
        inputs={str(p.relative_to(bridge)): digest(p) for p in sources},
        assumptions=["The shim and collection models preserve the selected SDK calls.",
                     "Handles and element decodings are valid. Lengths fit and resources suffice.",
                     "Map entries have unique keys in host order."])
    return root, diverging_calls.merge(adapter, audit / "contract.llbc")
