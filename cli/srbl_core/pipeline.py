"""Offline workspace inventory followed by scoped, package-specific checks."""
from argparse import Namespace
import json
from pathlib import Path
import re
import subprocess

from .demo import new_run, offline
from .evidence import fingerprint
from .execution import CheckError, digest, require, write_json
from .goals import PRIORITY, SCOPES, STATUS, load_goals, unique_object
from .host import report as host_report
from .manifest import load, project_path, shape, string, string_list
from .planning import start
from .qualification import qualify

PATHS = ("manifest", "goals", "signatures", "formal_spec", "artifact", "certificate")
ERRORS = (OSError, ValueError, CheckError, KeyError, TypeError, subprocess.TimeoutExpired)


def configure(sub):
    sub.add_argument("--workspace", type=Path, default=Path.cwd(), help="Cargo workspace or member directory")
    sub.add_argument("--expect", help="Require a matching aggregate pipeline SHA-256")
    sub.add_argument("--plan", type=Path, help="Local srbl-pipeline-v1 package bindings")
    sub.add_argument("--soroban-lean", type=Path, help="Soroban Lean checkout for optional SDK shim extraction")
    sub.add_argument("--offline", action="store_true", default=True, help="Use cached dependencies (default)")
    sub.add_argument("--out", type=Path, help="New directory for drafts, reports and proof runs")


def read(path):
    return json.loads(path.read_text(), object_pairs_hook=unique_object)


def bindings(path):
    if path is None:
        return {}
    plan = read(path)
    shape(plan, ("format", "packages"), "pipeline plan")
    require(plan["format"] == "srbl-pipeline-v1" and isinstance(plan["packages"], dict),
            "expected srbl-pipeline-v1 with packages indexed by Cargo name")
    return plan["packages"]


def options(path, entry):
    require(isinstance(entry, dict), "expected a package binding")
    if "bridge" in entry:
        shape(entry, ("manifest", "bridge"), "stateful package")
        fields = ("manifest", "bridge")
    else:
        require({"manifest", "goals"} <= entry.keys() <= {*PATHS, "require", "expect"},
                "expected manifest, goals and supported qualification options")
        fields = PATHS
        scopes = entry.get("require", [])
        require(string_list(scopes) and set(scopes) <= set(SCOPES), "invalid required evidence scopes")
        require("expect" not in entry or string(entry["expect"])
                and re.fullmatch("[0-9a-f]{64}", entry["expect"]), "expected a qualification SHA-256")
        require("certificate" not in entry or "artifact" in entry, "certificate requires artifact")
    result = {}
    for key in fields:
        require(key not in entry or string(entry[key]), f"expected a file path for {key}")
        result[key] = (path.parent / entry[key]).resolve() if key in entry else None
    return result


def same_subject(folder, name, manifest, cargo, sha, abi, lock):
    """Check that the proof covered the actual scanned member and every ABI type."""
    provenance = read(folder / "provenance.json")
    package = provenance["packages"]["contract"]
    return (provenance["package"] == package["name"] == name
            and (manifest.parent / package["manifest"]).resolve() == cargo
            and package["lock_sha256"] == lock and package["sha256"] == digest(cargo)
            and provenance["wasm_sha256"] == sha
            and {ep: row["abi"] for ep, row in provenance["endpoints"].items()} == abi)


def check_bridge(name, row, paths, abi, cargo, lock, out):
    from .stateful import stateful

    checks = row["stateful"] = []
    for attempt in ("first", "repeat"):
        folder = out / "stateful" / name / attempt
        result = stateful(Namespace(**paths, out=folder))
        checks.append(result)
        if result["exit_code"]:
            row["diagnostics"].extend(result["diagnostics"])
            return result["exit_code"]
        if (result["package"] != name or result["wasm_sha256"] != row["wasm_sha256"]
                or not set(result["endpoints"]) <= abi.keys()
                or any(digest(paths[k]) != pin for k, pin in row["inputs"].items())
                or result["sha256"] != checks[0]["sha256"]
                or not same_subject(folder / "verification", name, paths["manifest"], cargo,
                                    row["wasm_sha256"], abi, lock)):
            row["diagnostics"].append("stateful subject or receipt mismatch")
            return 4
    for ep in result["endpoints"]:
        row["endpoints"][ep]["status"] = "checked_under_adapter"
    for ep in sorted(abi.keys() - set(result["endpoints"])):
        row["diagnostics"].append(f"{ep}: missing stateful obligation")
    if row["diagnostics"]:
        return 3
    row["receipt"] = result["sha256"]
    return 0


def check_package(name, row, package, scan, entry, plan, out):
    if package["status"] != "discovered":
        row["diagnostics"].append(package.get("error", package["status"]))
        return 3
    endpoints = row["endpoints"]
    abi = {ep["name"]: ep["abi"] for ep in package["endpoints"]}
    require(len(abi) == len(package["endpoints"]), "duplicate ABI endpoint")
    wasm = package["wasm"]
    row["wasm_sha256"] = wasm["sha256"]
    host = row["host"] = host_report(Path(wasm["path"]))
    if host["wasm_sha256"] != wasm["sha256"]:
        row["diagnostics"].append("scanned Wasm changed")
        return 4
    if any(item["status"] != "model_reference" for item in host["imports"]):
        row["diagnostics"].append("unsupported host imports or signatures")
    if not endpoints:
        row["diagnostics"].append("empty ABI")
    if entry is None:
        row["diagnostics"].append("missing package binding")
        return 3
    paths = options(plan, entry)
    pins = {k: digest(v) for k, v in paths.items() if v}
    row["inputs"] = pins
    root, manifest = load(paths["manifest"])
    workspace = Path(scan["workspace"])
    cargo = (workspace / scan["members"][name]["contract"]).resolve()
    selected = project_path(root, manifest["contract"])
    require(manifest.get("package", name) == name and (selected == cargo or
            (manifest.get("package") == name and selected == workspace / "Cargo.toml")),
            "manifest must select the scanned Cargo package")
    if "bridge" in paths:
        return check_bridge(name, row, paths, abi, cargo, scan["lockfile"]["after_sha256"], out)

    goals = load_goals(paths["goals"], package=name, endpoints=abi)["goals"]
    scopes = entry.get("require", [])
    for ep, detail in endpoints.items():
        assigned = [goal for goal in goals if ep in goal["endpoints"]]
        detail["goals"] = [g["id"] for g in assigned]
        if not assigned:
            row["diagnostics"].append(f"{ep}: missing goal")
        elif not any({"extracted_source", "wasm_export"} & set(g["requires"] + scopes) for g in assigned):
            row["diagnostics"].append(f"{ep}: no source or export proof requested")
        else:
            detail["status"] = "open"
    folder = out / "qualify" / name
    result = row["qualification"] = qualify(Namespace(
        **paths, require=scopes, expect=entry.get("expect"), out=folder, offline=True))
    if result["exit_code"]:
        row["diagnostics"].extend(result["diagnostics"])
        return result["exit_code"]
    if any(digest(paths[k]) != pin for k, pin in pins.items()) or not all(
            same_subject(folder / attempt, name, paths["manifest"], cargo, wasm["sha256"], abi,
                         scan["lockfile"]["after_sha256"]) for attempt in ("first", "repeat")):
        row["diagnostics"].append("changed input or mismatch between scan and proof subjects")
        return 4
    if row["diagnostics"]:
        return 3
    row["receipt"] = result["sha256"]
    for detail in endpoints.values():
        detail["status"] = "qualified"
    return 0


def pipeline(args):
    offline()
    out = new_run(args.out)
    packages = {}
    diagnostics = []
    result = dict(format="srbl-pipeline-result-v1", directory=str(out), packages=packages,
                  diagnostics=diagnostics, correspondence="open")
    codes = set()
    try:
        require(args.expect is None or re.fullmatch("[0-9a-f]{64}", args.expect),
                "expected lowercase aggregate SHA-256")
        plan_sha = digest(args.plan) if args.plan else None
        entries = bindings(args.plan)
        intake = start(Namespace(workspace=args.workspace, soroban_lean=args.soroban_lean,
                                 out=out / "intake", goals=[], package=[], previous=None))
        scan = read(out / "intake/scan/report.json")
        result.update(workspace=scan["workspace"], revision=scan["revision"], members=scan["members"],
                      package_counts=scan["package_counts"], lockfile=scan["lockfile"], plan_sha256=plan_sha,
                      scan="intake/scan/report.json", drafts="intake/plan.json")
        extra = sorted(entries.keys() - scan["packages"].keys())
        if extra:
            diagnostics.append(f"unknown contract packages: {extra}")
            codes.add(2)
        for name, package in scan["packages"].items():
            endpoints = {ep["name"]: dict(abi=ep["abi"], translation=ep["status"], blockers=ep["blockers"],
                                          status="unassigned" if ep["evidence"] else "translation_unavailable")
                         for ep in package["endpoints"]}
            row = packages[name] = dict(inventory=package["status"], blockers=package["blockers"],
                                        endpoints=endpoints, diagnostics=[], draft=intake["packages"][name].get("draft"))
            try:
                require(name not in entries or entries[name] is not None, "null package binding")
                code = check_package(name, row, package, scan, entries.get(name), args.plan, out)
            except ERRORS as error:
                row["diagnostics"].append(str(error))
                code = 2
            success = "qualified_under_adapter" if "stateful" in row else "qualified"
            row.update(exit_code=code, status=STATUS[code] if code else success)
            codes.add(code)
        if scan["status"] != "completed" or not packages:
            codes.add(3)
            diagnostics.append(scan["status"])
        lock = scan["lockfile"]
        if (lock["before_sha256"] != lock["after_sha256"]
                or (lock["after_sha256"] and digest(Path(lock["path"])) != lock["after_sha256"])
                or (args.plan and digest(args.plan) != plan_sha)):
            diagnostics.append("plan or workspace lock changed")
            codes.add(4)
    except ERRORS as error:
        diagnostics.append(str(error))
        codes.add(2)
    endpoints = [entry for row in packages.values() for entry in row["endpoints"].values()]
    result["coverage"] = dict(known_endpoints=len(endpoints),
                              qualified_endpoints=sum(e["status"] == "qualified" for e in endpoints),
                              adapter_endpoints=sum(e["status"] == "checked_under_adapter" for e in endpoints),
                              unknown_packages=sum(p["inventory"] != "discovered" for p in packages.values()))
    code = next(c for c in PRIORITY if c in codes)
    success = "qualified_under_adapter" if result["coverage"]["adapter_endpoints"] else "qualified"
    result.update(exit_code=code, status=STATUS[code] if code else success)
    if not code:
        result["sha256"] = fingerprint(dict(
            format=result["format"], members=scan["members"], lock=lock["after_sha256"],
            packages={name: dict(receipt=row["receipt"], scope=row["status"], host=row["host"],
                                 abi={ep: data["abi"] for ep, data in row["endpoints"].items()})
                      for name, row in packages.items()}))
        if args.expect and result["sha256"] != args.expect:
            actual = result.pop("sha256")
            result.update(exit_code=4, status=STATUS[4])
            diagnostics.append(f"pipeline receipt mismatch: expected {args.expect}, got {actual}")
    write_json(out / "pipeline.json", result)
    return result
