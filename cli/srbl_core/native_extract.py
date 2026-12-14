"""Isolate a native method while preserving the original dispatcher binding."""
import json
from pathlib import Path
import re

from . import diverging_calls, fn_item_eta, macro_keys
from .execution import digest, require, write_json
from .extraction import call_graph, link_sources
from .manifest import IDENT
from .scan import scan_extract
from .translation_review import review

MODULE = "EndpointScan"
ENV = "soroban_sdk.env.Env"


def _matches(functions, name, origin):
    return [f for f in functions if f["local"] and f["public"] and f["name"] == name
            and f["path"] == origin["rust"] and f["file"] == origin["file"] and f["span"] == origin["span"]]


def _original(name, origin):
    require(origin.get("artifact") and "llbc_id" in origin, "missing native scan evidence")
    funs = Path(origin["artifact"])
    diverging_calls.recorded(funs.parent.parent / "contract.llbc")
    functions = link_sources(funs.parent.parent / "contract.llbc", funs, full_span=True)
    matches = [f for f in _matches(functions, name, origin) if f["id"] == origin["llbc_id"]]
    require(len(matches) == 1 and len(matches[0]["lean_candidates"]) == 1
            and matches[0]["lean_candidates"][0] in origin["lean"],
            "ambiguous native method at dispatcher source span")
    return matches[0]


def native_origin(ep):
    origins = [e for e in ep["evidence"] if e["mode"] == "native" and e["origin"] == "crate"
               and len(e["dispatchers"]) == 1]
    require(len(origins) == 1, "need one native dispatcher and local method")
    origin = origins[0]
    if len(origin["lean"]) != 1:
        # Workspace scans link by line. Recover columns for methods sharing a line.
        origin = dict(origin, lean=_original(ep["name"], origin)["lean_candidates"])
    root, = origin["lean"]
    require(IDENT.fullmatch(root) and root.endswith("." + ep["name"]), "unexpected root")
    return root, origin


def _cargo_args(package, origin):
    args = ["--locked", "--package", package, "--lib"]
    compat = origin.get("compatibility")
    if compat:
        # Reproduce the scanner's exact extraction-only ethnum override.
        # Never pass arbitrary flags from scan metadata to Cargo.
        require(compat["package"] == "ethnum" and compat["version"] in ("1.5.0", "1.5.2")
                and compat["file"] == "src/error.rs", "unexpected extraction compatibility override")
        crate = Path(compat["path"])
        require(digest(crate / compat["file"]) == compat["patched_sha256"], "changed compatibility override")
        args.extend(["--config", "paths=" + json.dumps([str(crate)], ensure_ascii=False)])
    return args


def isolate(workspace, package, ep, lean):
    root, origin = native_origin(ep)
    module = lean / MODULE
    require(not lean.exists() or not any(lean.iterdir()), "need a fresh native extraction directory")

    selectors = []
    if origin.get("source_rewrite"):
        # The scan translated this method from an eta-expanded copy. Rebuild the
        # same copy from its record and extract there.
        copy = lean.with_name(lean.name + "-eta-workspace")
        require(not copy.exists(), "eta workspace copy already exists")
        fn_item_eta.rematerialize(workspace, origin["source_rewrite"], copy)
        workspace = copy

    cargo = _cargo_args(package, origin)
    if origin.get("macro_override"):
        # The scan translated this method with the patched SDK macros; rebuild
        # the same override and require identical digests.
        args, record = macro_keys.prepare(workspace, 300)
        require(macro_keys.summary(record) == origin["macro_override"], "macro override does not reproduce")
        cargo = [*cargo, *args]

    def extract(selector):
        selectors.append(selector)
        attempt, _ = scan_extract("native", workspace, lean, 300, cargo, start_from=selector)
        write_json(lean / "extraction.json", attempt)
        if attempt["status"] != "generated":
            return attempt, [], []
        functions = link_sources(lean / "contract.llbc", module / "Funs.lean", full_span=True)
        return attempt, functions, _matches(functions, ep["name"], origin)

    direct = root.replace(".", "::")
    attempt, functions, matches = extract(direct)
    if (len(matches) != 1 or matches[0]["lean_candidates"] != [root]) and origin.get("artifact"):
        # Aeneas names trait implementations differently from Charon. Only retry
        # with a selector recovered from the original dispatcher target.
        selector = _original(ep["name"], origin).get("selector")
        if selector and selector != direct:
            previous = lean.with_name(lean.name + "-direct")
            require(not previous.exists(), "direct extraction archive already exists")
            lean.rename(previous)
            attempt, functions, matches = extract(selector)
    require(attempt["status"] == "generated", "native method extraction blocked, inspect extraction.json")
    require(len(matches) == 1 and matches[0]["lean_candidates"] == [root],
            "scoped definition does not uniquely match the dispatcher source span")
    graph = call_graph(functions, matches)
    write_json(lean / "closure.json", graph)
    require(not any(graph[k] for k in ("body_unavailable", "unresolved_calls", "missing_function_ids")),
            "unresolved dependencies in method closure")
    require(not (module / "FunsExternal_Template.lean").exists(), "external function bindings required")
    types = module / "TypesExternal_Template.lean"
    if types.exists():
        require(re.findall(r"^axiom (.*)$", types.read_text(), re.M) == [ENV + " : Type"],
                "unsupported external types")
        (module / "TypesExternal.lean").write_text(f"import Aeneas\nabbrev {ENV} := Unit\n")
    # The isolated LLBC went through the same diverging-call rewrite; state it.
    result = dict(origin, translation_review=review(lean, origin, root, selectors))
    result.pop("llbc_rewrite", None)
    result["assumptions"] = [a for a in result.get("assumptions", []) if a != diverging_calls.ASSUMPTION]
    result = diverging_calls.merge(result, lean / "contract.llbc")
    if origin.get("source_rewrite"):
        result = fn_item_eta.merge(result, workspace)
    if origin.get("macro_override"):
        result = macro_keys.merge(result, origin["macro_override"]["path"])
    return root, result
