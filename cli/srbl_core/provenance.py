"""Implementation identity for source claims. This is not a Wasm equivalence check."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from .execution import CheckError, binaries, digest, run, write_json
from .extraction import call_graph, extract_commands, inventory, link_sources, normalized, source_inventory
from .project import cargo_metadata, contract_targets
from .scan import scan_dispatchers, scan_dispatched_roots


def _hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def claim_obligations(provenance, endpoints, references):
    """Use references from the proposition, never from tactics or the body of a proof."""
    missing = list(provenance["obligations"])
    refs = set(references)
    for name in endpoints:
        entry = provenance["endpoints"].get(name)
        if entry is None:
            missing.append(f"{name}: missing endpoint")
            continue
        missing.extend(f"{name}: {reason}" for reason in entry["obligations"])
        if not entry["root"] or entry["root"] not in refs:
            missing.append(f"{name}: no direct generated root reference")
    return missing


def _location(fn):
    return {key: fn[key] for key in ("id", "path", "file", "span")}


def _entry(name, native, audit, abi):
    dispatch = scan_dispatchers(name, native)
    targets = scan_dispatched_roots(name, native)
    candidates = [f for f in audit if f["name"] == name and f["local"] and f["public"]]
    issues = []
    row = {"abi": abi, "root": None, "kind": "modeled", "obligations": issues,
           "dispatchers": list(map(_location, dispatch)), "original": list(map(_location, targets)),
           "audit": [{**_location(f), "symbols": f["lean_candidates"]} for f in candidates]}
    if not abi:
        issues.append("missing ABI entry")
    if len(dispatch) != 1:
        issues.append("missing or ambiguous SDK dispatcher")
    for mode, functions, roots in (("original", native, targets), ("audit", audit, candidates)):
        if len(roots) != 1:
            issues.append(f"{mode}: ambiguous root" if roots else f"{mode}: missing root")
        graph = call_graph(functions, roots)
        calls = graph["reachable_static_functions"]
        opaque = sorted({f["path"] for f in calls if not f["body_available"]})
        row[f"{mode}_calls"] = {"reachable": [f["id"] for f in calls], "opaque": opaque,
                                "unresolved": graph["unresolved_calls"], "missing": graph["missing_function_ids"]}
        issues.extend(f"{mode}: opaque dependency {path}" for path in opaque)
        if graph["missing_function_ids"] or graph["unresolved_calls"]:
            issues.append(f"{mode}: unresolved call")
    if len(candidates) != 1:
        return row
    fn = candidates[0]
    if not fn["body_available"] or len(fn["lean_candidates"]) != 1:
        issues.append("missing or ambiguous generated symbol")
        return row
    row["root"] = fn["lean_candidates"][0]
    row["kind"] = "adapted"
    if len(targets) == 1:
        original = targets[0]
        if (not original["file"] or original["file"] != fn["file"] or
                original["span"] != fn["span"] or not original["local"]):
            issues.append("stale or independent adapter root")
        elif not (fn["contract_method"] or scan_dispatched_roots(name, audit) == candidates):
            issues.append("unidentified audit entrypoint")
        else:
            # Matching spans identify the shared source. Conditional compilation
            # can still select other callees, even if the top-level span matches.
            def call_shape(functions, roots):
                calls = call_graph(functions, roots)["reachable_static_functions"]
                labels = {f["id"]: (f["name"], f["file"], f["span"]) if f["local"] else f["path"]
                          for f in calls}
                return sorted(((labels[f["id"]], sorted((labels.get(i) for i in f["calls"]), key=repr))
                               for f in calls), key=repr)

            if call_shape(native, targets) == call_shape(audit, candidates):
                row["kind"] = "original"
            else:
                issues.append("adapted call graph")
    return row


def _package(root, manifest, selector=None, *, audit=False):
    data = cargo_metadata(manifest.parent, manifest)
    if audit:
        targets = [(p, t) for p in data["packages"] if Path(p["manifest_path"]) == manifest
                   for t in p["targets"] if {"lib", "cdylib", "rlib"} & set(t["crate_types"])]
    else:
        targets = [(p, t) for p, t in contract_targets(data)
                   if (p["name"] == selector if selector else Path(p["manifest_path"]) == manifest)]
    if len(targets) != 1:
        raise ValueError("missing or ambiguous package target")
    p, t = targets[0]
    lock = Path(data["workspace_root"]) / "Cargo.lock"
    return {"name": p["name"], "version": p["version"], "crate": t["name"].replace("-", "_"),
            "source": os.path.relpath(t["src_path"], root), "features": p["features"],
            "manifest": os.path.relpath(p["manifest_path"], root), "sha256": digest(Path(p["manifest_path"])),
            "lock_sha256": digest(lock) if lock.is_file() else None,
            "overrides": [{"name": dep["name"], "rename": dep["rename"],
                           "manifest_sha256": digest(Path(dep["path"]) / "Cargo.toml")}
                          for dep in p["dependencies"] if dep.get("path") and dep["kind"] != "dev"]}


def _llbc(path, cwd, root, package, issues, funs=None):
    # Compare resolved source paths against the same physical checkout root.
    root = root.resolve()
    raw = json.loads(path.read_text())
    translated = raw["translated"]
    if translated["crate_name"] != package["crate"] or raw["has_errors"]:
        issues.append(f"{path.name}: inconsistent LLBC crate or extraction errors")
    if funs is None:
        functions = source_inventory(path, scan_metadata=True)
    else:
        functions = link_sources(path, funs, full_span=True)
    sources = {}
    for file in filter(None, translated["files"]):
        local = file["name"].get("Local")
        # Charon remaps Cargo registry paths but leaves the checkout prefix on
        # bridge imports. Keep the crate, relative path and source contents.
        if (local and file["crate_name"] != package["crate"]
                and Path(local).is_absolute() and "/aeneas-bridge/rust/" in local):
            file["name"]["Local"] = "<checkout>/aeneas-bridge/rust/" + local.rsplit("/aeneas-bridge/rust/", 1)[1]
        if not local or file["crate_name"] != package["crate"]:
            continue
        source = (cwd / local).resolve()
        name = os.path.relpath(source, root)
        sources[name] = digest(source) if source.is_file() else None
        if not sources[name] or source.read_text() != file["contents"]:
            issues.append(f"{path.name}: missing or stale source {name}")
    if package["source"] not in sources:
        issues.append(f"{path.name}: missing crate source")
    for fn in functions:
        if fn["local"] and fn["file"]:
            fn["file"] = os.path.relpath((cwd / fn["file"]).resolve(), root)
    # Destination paths vary on every extraction, even on an unchanged checkout.
    for key in ("dest_dir", "dest_file"):
        translated["options"].pop(key, None)
    package.update(sources=sources, llbc_fingerprint=_hash(raw),
                   targets=[t["key"] for t in translated["target_information"]])
    return functions


def write_provenance(output, root, m, report, tmp):
    """Retain raw extraction outputs and a repeatable, path-normalized source identity."""
    folder = output / "implementation"
    folder.mkdir(exist_ok=True)
    issues = []
    tools = report["tools"]
    artifact_hashes, files = {}, {}

    def archive(source, destination):
        if not source.is_file():
            issues.append(f"missing artifact {destination}")
            return
        saved = folder / destination
        saved.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, saved)
        artifact_hashes[f"implementation/{destination}"] = digest(saved)

    module = m["module"]
    archive(tmp / "contract.llbc", "contract.llbc")
    wasm = root / m["wasm"]
    archive(wasm, "contract.wasm")
    abi = {}
    if wasm.is_file():
        if digest(wasm) != report.get("wasm_sha256"):
            issues.append("changed Wasm artifact")
        else:
            abi = {item["name"]: item for item in inventory(wasm)}
    for filename in ("Types.lean", "Funs.lean"):
        if not (tmp / module / filename).is_file():
            issues.append(f"missing artifact {module}/{filename}")
    for generated in sorted((tmp / module).glob("*.lean")):
        name = generated.name
        archive(generated, f"{module}/{name}")
        sha = hashlib.sha256(normalized(generated.read_text()).encode()).hexdigest()
        files[name] = sha
        if name.endswith("_Template.lean"):
            binding = name.replace("_Template.lean", ".lean")
            source = root / m["lean"] / module / binding
            archive(source, f"{module}/{binding}")
            if source.is_file():
                files[binding] = digest(source)
        elif report["generated_sha256"].get(name) != sha:
            issues.append(f"stale or unchecked generated file {name}")

    flags = {stage: [str(x) for x in args[1:]]
             for stage, args in extract_commands(m, Path("<scratch>"))}
    flags["stellar"] = ["contract", "build", "--manifest-path", m["contract"]]
    if m.get("package"):
        flags["stellar"].extend(["--package", m["package"]])
    flags["stellar"].extend(["--optimize=false", "--out-dir", "<scratch>"])
    native, audit, packages = [], [], {}
    for mode in ("audit", "contract"):
        cargo = root / m[mode]
        try:
            package = _package(root, cargo, m.get("package"), audit=mode == "audit")
            packages[mode] = package
            if mode == "audit":
                audit = _llbc(tmp / "contract.llbc", cargo.parent, root, package, issues,
                              tmp / module / "Funs.lean")
            else:
                # The shim omits the generated SDK dispatcher. Read its direct
                # calls from the original Cargo build without changing the lock.
                llbc = tmp / "native.llbc"
                args = ["cargo", "--preset=aeneas", "--dest-file", llbc, "--",
                        "--locked", "--package", package["name"], "--lib"]
                flags["native-charon"] = [str(x).replace(str(tmp), "<scratch>") for x in args]
                run([binaries()[0], *args], cargo.parent, output / "native-charon.log", timeout=300)
                archive(llbc, "native.llbc")
                native = _llbc(llbc, cargo.parent, root, package, issues)
        except (CheckError, KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
            issues.append(f"{mode}: implementation unavailable ({type(error).__name__})")
    endpoints = {name: _entry(name, native, audit, abi.get(name)) for name in report["endpoints"]}
    # Never capture unrelated environment variables or arbitrary compiler arguments in clear text.
    env = {k: _hash(os.environ[k]) for k in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC",
           "RUSTUP_TOOLCHAIN", "CARGO_BUILD_TARGET", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER")
           if k in os.environ}
    result = {"format": "srbl-provenance-v1", "scope": "source span and direct dispatcher call",
              "package": packages.get("contract", {}).get("name"), "packages": packages,
              "tools": tools, "environment_hashes": env, "flags": flags, "module": module,
              "wasm_sha256": report.get("wasm_sha256"), "normalized_files": files,
              "endpoints": endpoints, "obligations": issues}
    result["fingerprint"] = _hash(result)
    result["artifacts"] = artifact_hashes
    write_json(output / "provenance.json", result)
    return result
