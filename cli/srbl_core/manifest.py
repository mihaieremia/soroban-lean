"""Project and suite manifest validation."""

import json
from pathlib import Path
import re

from .execution import require


MANIFEST = "srbl.json"
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
PATHS = ("contract", "audit", "lean", "proof", "wasm")


def shape(obj, fields, label):
    require(isinstance(obj, dict) and obj.keys() == set(fields),
            f"{label} must contain exactly: {', '.join(fields)}")


def string(value):
    return isinstance(value, str) and bool(value.strip())


def string_list(value):
    return isinstance(value, list) and all(map(string, value))


def project_path(root, value):
    require(string(value) and not Path(value).is_absolute(), "expected a relative project path")
    root = root.resolve()
    path = (root / value).resolve()
    require(path.is_relative_to(root), f"path escapes the project: {value}")
    return path


def proof_names(prop):
    if "preservation" in prop:
        return [prop["initialization"], *prop["preservation"].values()]
    return [prop["theorem"]]


def load(path):
    path = path.resolve()
    m = json.loads(path.read_text())
    fields = ("version", *PATHS, "module", "lean_modules", "wasm_test", "assumptions", "properties")
    optional = tuple(key for key in ("package", "wasm_trace", "statement_lock") if isinstance(m, dict) and key in m)
    shape(m, (*fields, *optional), "manifest")
    require(type(m["version"]) is int and m["version"] == 1, "unsupported manifest version")
    for key in PATHS:
        project_path(path.parent, m[key])
    if "statement_lock" in m:
        project_path(path.parent, m["statement_lock"])
    require(Path(m["audit"]).name == "Cargo.toml", "audit must name a Cargo.toml")
    if "package" in m:
        require(string(m["package"]) and re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_-]*", m["package"]),
                "invalid Cargo package name")
    require(isinstance(m.get("wasm_trace", False), bool), "wasm_trace must be a boolean")
    for key in ("module", "wasm_test"):
        require(string(m[key]) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_-]*", m[key]), f"invalid {key}")
    require("-" not in m["module"], "invalid Lean module name")
    require(isinstance(m["lean_modules"], bool), "lean_modules must be a boolean")
    require(string_list(m["assumptions"]) and m["assumptions"], "declare the verification assumptions")
    require(isinstance(m["properties"], list), "properties must be a list")
    ids = set()
    for p in m["properties"]:
        shape(p, ("id", "kind", "statement", "endpoints", "initialization", "preservation")
              if isinstance(p, dict) and p.get("kind") == "invariant"
              else ("id", "kind", "statement", "endpoints", "theorem"), "property")
        require(string(p["id"]) and p["id"] not in ids, "property ids must be unique and nonempty")
        ids.add(p["id"])
        require(p["kind"] in ("rule", "invariant"), f"invalid kind for {p['id']}")
        require(string(p["statement"]), f"missing statement for {p['id']}")
        require(string_list(p["endpoints"]) and p["endpoints"], f"missing endpoints for {p['id']}")
        require(len(set(p["endpoints"])) == len(p["endpoints"]), f"duplicate endpoints for {p['id']}")
        if p["kind"] == "invariant":
            require(isinstance(p["preservation"], dict) and p["preservation"].keys() == set(p["endpoints"]),
                    f"invariant {p['id']} needs a preservation theorem for each listed endpoint")
        require(all(string(name) and IDENT.fullmatch(name) for name in proof_names(p)),
                f"invalid theorem for {p['id']}")
    return path.parent, m


def suite_manifest(path, root):
    m = json.loads(path.read_text())
    fields = ("version", "lean", "contracts", "regressions", "properties", "assumptions")
    optional = tuple(key for key in ("standins", "extraction", "statement_lock", "compiled_replay", "composition")
                     if isinstance(m, dict) and key in m)
    shape(m, (*fields, *optional), "suite")
    if "composition" in m:
        require(isinstance(m["composition"], dict) and m["composition"], "expected composition obligations")
    require(type(m["version"]) is int and m["version"] == 1, "unsupported suite version")
    require(project_path(root, m["lean"]).is_dir(), "suite Lean workspace is missing")
    require(string_list(m["assumptions"]) and m["assumptions"], "declare the suite assumptions")
    if "statement_lock" in m:
        project_path(path.resolve().parent, m["statement_lock"])
    if "standins" in m:
        checker = project_path(root, m["standins"])
        require(checker.is_file() and checker.suffix == ".py", "standins must identify a local Python checker")
    if "extraction" in m:
        extraction = m["extraction"]
        base = ("driver", "generated")
        has_inventory = isinstance(extraction, dict) and ("inventories" in extraction or "roots" in extraction)
        shape(extraction, (*base, "inventories", "roots") if has_inventory else base, "suite extraction")
        driver = project_path(path.resolve().parent, extraction["driver"])
        require(driver.is_file() and driver.suffix == ".sh", "extraction driver must be a local shell script")
        generated = extraction["generated"]
        require(string_list(generated) and generated and len(set(generated)) == len(generated),
                "list distinct generated Lean files for the comparison")
        for value in generated:
            path_in_workspace = project_path(root, value)
            require(path_in_workspace.suffix == ".lean" and path_in_workspace.is_file(),
                    f"expected generated Lean file: {value}")
        if has_inventory:
            inventories = extraction["inventories"]
            require(isinstance(inventories, dict) and inventories, "extraction inventories must be a nonempty object")
            for name, spec in inventories.items():
                require(re.fullmatch(r"[a-z][a-z0-9_]*", name), "invalid extraction inventory name")
                shape(spec, ("llbc", "funs"), "extraction inventory")
                llbc = project_path(root, spec["llbc"])
                require(llbc.suffix == ".llbc" and spec["funs"] in generated,
                        "inventory needs an LLBC output and one of the checked Lean files")
            roots = extraction["roots"]
            require(isinstance(roots, dict) and roots, "extraction roots must be a nonempty object")
            for spec in roots.values():
                shape(spec, ("inventory", "rust"), "endpoint extraction root")
                require(string(spec["inventory"]) and spec["inventory"] in inventories and string(spec["rust"]),
                        "endpoint extraction root needs a known inventory and Rust name")

    def labels(mapping, kind):
        require(isinstance(mapping, dict) and mapping, f"suite needs at least one {kind}")
        require(all(re.fullmatch(r"[a-z][a-z0-9_]*", key) for key in mapping), f"invalid {kind} name")

    cargo_name = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_-]*")
    labels(m["contracts"], "contract")
    for item in m["contracts"].values():
        shape(item, ("package", "artifact"), "contract")
        require(string(item["package"]) and cargo_name.fullmatch(item["package"]), "invalid contract package")
        require(string(item["artifact"]) and re.fullmatch(r"[A-Za-z0-9_-]+\.wasm", item["artifact"]),
                "artifact must be a Wasm filename")
    if "compiled_replay" in m:
        compiled = m["compiled_replay"]
        shape(compiled, ("driver", "contract", "wasm_sha256", "talos_revision", "host_version", "protocol",
                         "decoder", "talos_cases", "production_host_cases"), "compiled replay")
        driver = project_path(path.resolve().parent, compiled["driver"])
        require(driver.is_file() and driver.suffix == ".sh", "compiled replay requires a local shell driver")
        require(string(compiled["contract"]) and compiled["contract"] in m["contracts"],
                "compiled replay must name a suite contract")
        for key, width in (("wasm_sha256", 64), ("talos_revision", 40)):
            require(string(compiled[key]) and re.fullmatch(rf"[a-f0-9]{{{width}}}", compiled[key]),
                    f"invalid compiled replay {key}")
        for key in ("protocol", "talos_cases", "production_host_cases"):
            require(type(compiled[key]) is int and compiled[key] > 0, f"invalid compiled replay {key}")
        require(string(compiled["host_version"]) and string(compiled["decoder"]),
                "compiled replay must pin the Rust host and decoder")
        require(compiled["production_host_cases"] <= compiled["talos_cases"],
                "production replay count must fit in the Talos comparison set")
    labels(m["regressions"], "regression")
    for item in m["regressions"].values():
        shape(item, ("package", "target", "case"), "regression")
        require(all(string(item[key]) and cargo_name.fullmatch(item[key]) for key in ("package", "target")),
                "invalid regression package or target")
        require(string(item["case"]) and re.fullmatch(r"[A-Za-z0-9_]+(?:::[A-Za-z0-9_]+)*", item["case"]),
                "invalid exact test case")
    labels(m["properties"], "property")
    for prop in m["properties"].values():
        shape(prop, ("statement", "endpoints", "proofs", "regressions"), "property")
        require(string(prop["statement"]), "missing property statement")
        require(string_list(prop["endpoints"]) and prop["endpoints"], "missing property endpoints")
        require(all(IDENT.fullmatch(ep) and ep.count(".") == 1 and ep.split(".")[0] in m["contracts"]
                    for ep in prop["endpoints"]), "expected qualified suite endpoints, e.g. pool.deposit")
        require(string_list(prop["regressions"]) and prop["regressions"] and
                set(prop["regressions"]) <= m["regressions"].keys(), "missing or unknown regression names")
        require(isinstance(prop["proofs"], list) and prop["proofs"], "missing property proof references")
        for proof in prop["proofs"]:
            shape(proof, ("module", "theorem"), "proof")
            require(all(string(proof[key]) and IDENT.fullmatch(proof[key]) for key in proof),
                    "invalid Lean module or theorem")
            source = project_path(root, f'{m["lean"]}/{proof["module"].replace(".", "/")}.lean')
            require(source.is_file(), f"Lean module must be a local source file: {source}")
    roots = m.get("extraction", {}).get("roots", {})
    mapped = {ep for prop in m["properties"].values() for ep in prop["endpoints"]}
    require(roots.keys() <= mapped, "extraction roots must name endpoints registered in the suite")
    return m
