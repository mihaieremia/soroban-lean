"""Build and extract workspace endpoints, retaining partial results."""

import json
from pathlib import Path
import re
import shutil
import subprocess

from .execution import CheckError, commit_info, digest, doctor, require, run, write_json
from .extraction import call_graph, extract_commands, inventory, linked_inventory, source_inventory
from .manifest import load, project_path
from .project import bridge_paths, cargo_metadata, contract_targets, shim_cargo_file


def scan_stage(stage, argv, cwd, out, timeout):
    log = out / f"{stage}.log"
    try:
        run(argv, cwd, log, timeout=timeout)
    except (OSError, CheckError, subprocess.TimeoutExpired) as error:
        lines = log.read_text(errors="replace").splitlines() if log.exists() else []
        lines = [re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", line).strip() for line in lines]
        diagnostics = [line for line in lines
                       if line.startswith(("error", "ERROR", "Error", "[Error", "Unexpected result:"))]
        return {"status": "failed", "stage": stage, "log": str(log),
                "error": str(error), "diagnostics": diagnostics[:4] or lines[-4:]}
    return {"status": "passed", "stage": stage, "log": str(log)}


def scan_ethnum_error(attempt):
    last = attempt["stages"][-1]
    if last["stage"] != "charon" or last["status"] != "failed":
        return False
    log = Path(last["log"])
    if not log.is_file():
        return False
    output = log.read_text(errors="replace")
    return all(token in output for token in ("E0512", "TryFromIntError", "/src/error.rs", "ethnum-"))


def scan_ethnum_compatibility(root, out, timeout):
    """Repair the old Rust error constructor in an extraction-only Cargo override."""
    metadata = json.loads(run(["cargo", "metadata", "--locked", "--format-version", "1"],
                              root, timeout=timeout))
    candidates = [pkg for pkg in metadata["packages"] if pkg["name"] == "ethnum"]
    require(len(candidates) == 1, "expected exactly one resolved ethnum package")
    (package,) = candidates
    require(package["source"] == "registry+https://github.com/rust-lang/crates.io-index"
            and package["version"] in {"1.5.0", "1.5.2"}, "unsupported ethnum source or version")
    src = Path(package["manifest_path"]).parent
    file = Path("src/error.rs")
    original = (src / file).read_text()
    old = "pub const fn tfie() -> TryFromIntError {\n    unsafe { mem::transmute(()) }\n}"
    new = "pub fn tfie() -> TryFromIntError {\n    u8::try_from(-1i8).unwrap_err()\n}"
    require(original.count(old) == 1, "ethnum source does not match the known error constructor")
    crate = out / ("ethnum-" + package["version"])
    shutil.copytree(src, crate)
    (crate / file).write_text(original.replace(old, new))
    # Cargo path overrides keep the resolved package version, dependency graph, and lockfile.
    config = "paths=" + json.dumps([str(crate)], ensure_ascii=False)
    evidence = {"package": package["name"], "version": package["version"],
                "file": file.as_posix(), "original_sha256": digest(src / file),
                "patched_sha256": digest(crate / file), "path": str(crate)}
    return ("--config", config), evidence


def scan_extract(mode, cwd, out, timeout, cargo_args=(), settings=None, start_from=None, includes=(), opaque=()):
    out.mkdir(parents=True, exist_ok=True)
    settings = settings or {"module": "EndpointScan", "lean_modules": False}
    attempt = {"mode": mode, "stages": [], "flags": {}}
    for stage, argv in extract_commands(settings, out):
        if stage == "charon":
            for selector in (start_from,) if isinstance(start_from, str) else start_from or ():
                argv.extend(["--start-from", selector])
            for path in includes:
                argv.extend(["--include", path])
            for path in opaque:
                argv.extend(["--opaque", path])
            if cargo_args:
                argv.extend(["--", *cargo_args])
        else:
            # A scan only uses successful extraction artifacts. Skip partial output on error.
            argv.insert(1, "-abort-on-error")
        attempt["flags"][stage] = list(map(str, argv[1:]))
        result = scan_stage(stage, argv, cwd, out, timeout)
        attempt["stages"].append(result)
        if result["status"] == "failed":
            attempt["status"] = "failed"
            if stage == "aeneas" and mode == "native" and not start_from:
                try:
                    return attempt, source_inventory(out / "contract.llbc", scan_metadata=True)
                except (OSError, ValueError, KeyError) as error:
                    attempt["error"] = f"could not read Charon roots for per-endpoint retries: {error}"
            return attempt, []
    try:
        functions = linked_inventory(out, settings["module"], scan_metadata=True)
    except (OSError, ValueError, KeyError) as error:
        attempt.update(status="failed", error=f"could not link Lean to Charon source spans: {error}")
        return attempt, []
    inventory_path = out / "rust-inventory.json"
    write_json(inventory_path, functions)
    attempt["artifacts"] = {str(f.relative_to(out)): digest(f) for f in
                            [out / "contract.llbc", inventory_path, *sorted((out / settings["module"]).glob("*.lean"))]}
    attempt.update(status="generated", inventory=str(inventory_path),
                   lean=str(out / settings["module"] / "Funs.lean"))
    return attempt, functions


def scan_dispatchers(endpoint, functions):
    # Soroban SDK releases have used both a nested module and a flat prefix.
    pattern = re.compile(rf"(?:::__{re.escape(endpoint)}::invoke_raw|"
                         rf"::__\w+__{re.escape(endpoint)}__invoke_raw)$")
    return [fn for fn in functions if fn["local"] and pattern.search(fn["path"])]


def scan_endpoint(endpoint, functions, mode, root=None):
    same_name = [fn for fn in functions if fn["local"] and fn["name"] == endpoint]
    if mode == "native":
        if root is None:
            same_name = scan_dispatched_roots(endpoint, functions)
        else:
            # Scoped Charon IDs can change. Identify the original dispatcher target by its span.
            same_name = [fn for fn in same_name if all(fn[key] == root[key] for key in ("path", "file", "line"))]
    elif mode == "shim":
        same_name = [fn for fn in same_name if fn["contract_method"]]
    else:
        same_name = [fn for fn in same_name if fn["public"]]
    if len(same_name) != 1:
        return None, "no mapped Rust root" if not same_name else "ambiguous Rust roots"
    (fn,) = same_name
    if not fn["file"] or not fn["line"] or not fn["body_available"] or not fn["lean_candidates"]:
        return None, "mapped Rust root has no linked Lean definition for a translated body"
    graph = call_graph(functions, [fn])
    return {"rust": fn["path"], "file": fn["file"], "line": fn["line"],
            "span": fn.get("span"), "llbc_id": fn["id"],
            "dispatchers": [f["path"] for f in scan_dispatchers(endpoint, functions)],
            "origin": "crate" if fn["local"] else "dependency",
            "lean": fn["lean_candidates"], "opaque_functions": len(graph["body_unavailable"]),
            "opaque_callees": sorted({item["path"] for item in graph["reachable_static_functions"]
                                      if not item["body_available"]}),
            "unresolved_calls": graph["unresolved_calls"],
            "missing_function_ids": graph["missing_function_ids"]}, None


def scan_dispatched_roots(endpoint, functions):
    callees = {callee for fn in scan_dispatchers(endpoint, functions) for callee in fn["calls"]}
    return [fn for fn in functions if fn["name"] == endpoint and fn["id"] in callees]


def scan_workspace(args):
    root = args.workspace.resolve()
    contract = root / "Cargo.toml"
    metadata = cargo_metadata(root, contract)
    lockfile = Path(metadata["workspace_root"]) / "Cargo.lock"
    initial_lock = digest(lockfile) if lockfile.is_file() else None
    targets = contract_targets(metadata)
    names = {package["name"] for package, _ in targets}
    selected = set(args.package) or names
    require(selected and selected <= names, f"no cdylib target for: {', '.join(sorted(selected - names)) or root}")
    targets = [(pkg, target) for pkg, target in targets if pkg["name"] in selected]
    versions = doctor(root, only={"stellar", "charon", "aeneas"})
    require(all(tool["ok"] for tool in versions.values()),
            "scan requires Stellar CLI and the pinned Charon and Aeneas versions; run srbl doctor")
    shim = bridge_paths(args.soroban_lean)[1] if args.soroban_lean else None
    adapters = []
    for manifest_path in args.adapter:
        path = (root / manifest_path).resolve()
        adapter_root, manifest = load(path)
        require(manifest.get("package") in selected, f"adapter must name a scanned package: {path}")
        adapters.append((path, adapter_root, manifest))

    commit = commit_info(root)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    packages = {pkg["name"]: {"builds": [], "attempts": [], "endpoints": []} for pkg, _ in targets}
    pending = targets
    while pending:
        retry = []
        for pkg, target in pending:
            name = pkg["name"]
            report = packages[name]
            directory = out / name
            directory.mkdir(exist_ok=True)
            build = scan_stage(f"wasm-{len(report['builds']) + 1}", [
                "stellar", "contract", "build", "--manifest-path", contract, "--package", name,
                "--locked", "--optimize=false", "--out-dir", directory,
            ], root, directory, args.timeout)
            report["builds"].append(build)
            if build["status"] != "passed":
                retry.append((pkg, target))
                continue
            wasm = directory / (target["name"].replace("-", "_") + ".wasm")
            try:
                endpoints = inventory(wasm)
                report["wasm"] = {"path": str(wasm), "sha256": digest(wasm)}
            except (OSError, CheckError, ValueError) as error:
                report.update(status="interface_unavailable", error=str(error))
                continue
            report["status"] = "discovered"
            report["endpoints"] = [{"name": item["name"], "abi": item, "status": "adapter_required",
                                    "evidence": [], "diagnostics": []} for item in endpoints]
        if len(retry) == len(pending):
            for pkg, _ in retry:
                packages[pkg["name"]]["status"] = "build_failed"
            break
        pending = retry

    def apply(report, attempt, functions, endpoints=None, root_fn=None):
        report["attempts"].append(attempt)
        mode = attempt["mode"]
        for row in report["endpoints"]:
            if endpoints is not None and row["name"] not in endpoints:
                continue
            if attempt["status"] != "generated":
                stages = attempt.get("stages", [])
                failure = stages[-1] if stages and stages[-1]["status"] == "failed" else {}
                summary = failure.get("diagnostics") or [attempt.get("error") or failure.get("error")]
                row["diagnostics"].append({"mode": mode, "stage": failure.get("stage"),
                                           "reason": summary[0], "log": failure.get("log")})
                continue
            evidence, reason = scan_endpoint(row["name"], functions, mode, root_fn)
            if evidence:
                if "compatibility" in attempt:
                    evidence["compatibility"] = attempt["compatibility"]
                if attempt.get("opaque_entrypoints"):
                    evidence["opaque_entrypoints"] = attempt["opaque_entrypoints"]
                row["evidence"].append({"mode": mode, "artifact": attempt["lean"], **evidence})
                if row["status"] == "adapter_required" or mode != "adapter":
                    row["status"] = {"native": "translated", "shim": "translated_with_shim",
                                     "adapter": "translated_with_adapter"}[mode]
            else:
                row["diagnostics"].append({"mode": mode, "reason": reason})

    compatibility = {}
    for pkg, target in targets:
        name = pkg["name"]
        report = packages[name]
        if report["status"] != "discovered" or not report["endpoints"]:
            continue
        directory = out / name
        cargo_args = ["--locked", "--package", name, "--lib"]
        attempt, functions = scan_extract("native", root, directory / "native", args.timeout, cargo_args)
        apply(report, attempt, functions)
        if scan_ethnum_error(attempt):
            if not compatibility:
                try:
                    override, evidence = scan_ethnum_compatibility(root, out / "compatibility", args.timeout)
                    compatibility = {"args": override, "evidence": evidence}
                except (CheckError, OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
                    compatibility = {"error": str(error)}
            if "args" in compatibility:
                cargo_args.extend(compatibility["args"])
                attempt, functions = scan_extract("native", root, directory / "native-compatible", args.timeout,
                                                  cargo_args)
                attempt["compatibility"] = compatibility["evidence"]
                apply(report, attempt, functions)
            else:
                report["attempts"].append({"mode": "native", "status": "compatibility_unavailable",
                                           "error": compatibility["error"]})
        unresolved = [row["name"] for row in report["endpoints"] if row["status"] == "adapter_required"]
        roots_by_endpoint = {name: scan_dispatched_roots(name, functions) for name in unresolved}
        external = {name: roots[0]["path"] for name, roots in roots_by_endpoint.items()
                    if len(roots) == 1 and not roots[0]["local"]}
        body_roots = {name: roots[0] for name, roots in roots_by_endpoint.items()
                      if len(roots) == 1 and roots[0]["local"] and roots[0].get("selector")}
        if external:
            selectors = sorted({fn["path"] for endpoint in external for fn in scan_dispatchers(endpoint, functions)})
            dependencies, dep_functions = scan_extract("native", root, directory / "dependency-endpoints", args.timeout,
                                                       cargo_args, start_from=selectors, includes=sorted(set(external.values())))
            dependencies["included_roots"] = external
            if "compatibility" in attempt:
                dependencies["compatibility"] = attempt["compatibility"]
            apply(report, dependencies, dep_functions, endpoints=external)
        if (attempt["status"] == "failed" or external) and functions:
            for index, row in enumerate(report["endpoints"]):
                endpoint = row["name"]
                if row["status"] != "adapter_required" or (attempt["status"] != "failed" and endpoint not in external):
                    continue
                if endpoint in body_roots:
                    root_fn = body_roots[endpoint]
                    # Charon can reach sibling methods through the trait impl even when the
                    # endpoint never calls them. Keep those entrypoints explicit and opaque.
                    opaque = sorted({fn["selector"] for other, fn in body_roots.items() if other != endpoint})
                    body, body_functions = scan_extract("native", root, directory / f"body-{index + 1}",
                                                        args.timeout, cargo_args, start_from=root_fn["selector"],
                                                        opaque=opaque)
                    body.update(endpoint=endpoint, selector=root_fn["selector"], opaque_entrypoints=opaque)
                    if "compatibility" in attempt:
                        body["compatibility"] = attempt["compatibility"]
                    apply(report, body, body_functions, endpoints={endpoint}, root_fn=root_fn)
                    if row["status"] != "adapter_required":
                        continue
                dispatchers = scan_dispatchers(endpoint, functions)
                if len(dispatchers) != 1:
                    row["diagnostics"].append({"mode": "native", "reason": "no unique SDK dispatcher for isolated retry"})
                    continue
                include = (external[endpoint],) if endpoint in external else ()
                scoped, scoped_functions = scan_extract("native", root, directory / f"endpoint-{index + 1}",
                                                        args.timeout, cargo_args,
                                                        start_from=dispatchers[0]["path"], includes=include)
                scoped["endpoint"] = endpoint
                if "compatibility" in attempt:
                    scoped["compatibility"] = attempt["compatibility"]
                apply(report, scoped, scoped_functions, endpoints={endpoint})
        if shim and any(row["status"] == "adapter_required" for row in report["endpoints"]):
            scratch = directory / "shim"
            unresolved = {row["name"] for row in report["endpoints"] if row["status"] == "adapter_required"}
            try:
                manifest = shim_cargo_file(pkg, Path(target["src_path"]), shim, scratch)
            except CheckError as error:
                apply(report, {"mode": "shim", "status": "unavailable", "error": str(error)}, [], endpoints=unresolved)
            else:
                scratch.mkdir()
                (scratch / "Cargo.toml").write_text(manifest)
                apply(report, *scan_extract("shim", scratch, scratch, args.timeout), endpoints=unresolved)

    for index, (path, adapter_root, manifest) in enumerate(adapters):
        name = manifest["package"]
        report = packages[name]
        if report["status"] != "discovered":
            continue
        directory = out / name / f"adapter-{index + 1}"
        cargo = project_path(adapter_root, manifest["audit"])
        attempt, functions = scan_extract("adapter", cargo.parent, directory, args.timeout,
                                          settings=manifest)
        attempt["manifest"] = str(path)
        attempt["manifest_sha256"] = digest(path)
        attempt["audit_sha256"] = digest(cargo) if cargo.is_file() else None
        attempt["assumptions"] = manifest["assumptions"]
        apply(report, attempt, functions, endpoints={endpoint for prop in manifest["properties"]
                                                    for endpoint in prop["endpoints"]})

    counts = dict.fromkeys(("translated", "translated_with_shim", "translated_with_adapter", "adapter_required"), 0)
    for report in packages.values():
        for row in report["endpoints"]:
            counts[row["status"]] += 1
    path = out / "report.json"
    final_lock = digest(lockfile) if lockfile.is_file() else None
    status = "completed" if all(pkg["status"] == "discovered" for pkg in packages.values()) else "incomplete_inventory"
    if final_lock != initial_lock:
        status = "lockfile_changed"
    result = {"status": status, "workspace": str(root), "revision": commit,
              "lockfile": {"path": str(lockfile), "before_sha256": initial_lock, "after_sha256": final_lock},
              "counts": counts, "packages": packages, "report": str(path)}
    write_json(path, result)
    return result
