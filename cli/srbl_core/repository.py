"""Discover one workspace and keep protocol inference separate from declared intent."""
import importlib.util
import os
from pathlib import Path
import re
import subprocess

from . import arg_validation, hybrid_models, parallelism
from .evidence import fingerprint
from .execution import CheckError, require


SCAN_TIMEOUT = 600


def _aeneas_bridge_dir(library):
    """Locate aeneas-bridge whether library points to soroban-lean root or SorobanLean/."""
    base = Path(library).resolve()
    for candidate in (base / "aeneas-bridge", base.parent / "aeneas-bridge"):
        if candidate.is_dir() and (candidate / "SorobanLeanAeneas.lean").is_file():
            return candidate
    for candidate in (base / "aeneas-bridge", base.parent / "aeneas-bridge"):
        if candidate.is_dir():
            return candidate
    return None


def configure(sub):
    sub.add_argument("--workspace", type=Path, help="Trusted repository or Cargo workspace (default cwd)")
    sub.add_argument("--soroban-lean", type=Path, help="Primed checkout (default SRBL_HOME or cwd)")
    sub.add_argument("--package", dest="repo_packages", action="append", default=[],
                     help="Select a Cargo contract package (repeatable, defaults to all)")
    sub.add_argument("--endpoint", action="append", default=[],
                     help="Select a contract endpoint (repeatable, defaults to all)")
    sub.add_argument("--changed", action="store_true",
                     help="Select only packages with uncommitted git changes")
    sub.add_argument("--no-cache", action="store_true",
                     help="Bypass the content-addressed scan artifact cache")
    sub.add_argument("--authorization", type=Path,
                     help="Explicit production source authorization manifest for Claude subscription routing")
    sub.add_argument("--design", type=Path, help="Design requirements with endpoint citations")
    sub.add_argument("--spec", type=Path, help="Source, storage or mixed specification")
    sub.add_argument("--attempts", type=int, default=2)
    sub.add_argument("--budget", type=int, default=600, help="Cumulative provider seconds")
    sub.add_argument("--timeout", type=int, default=120, help="Provider seconds per attempt")
    sub.add_argument("--scan-timeout", type=int, default=SCAN_TIMEOUT,
                     help=f"Seconds per scan stage: build, extraction and translation (default {SCAN_TIMEOUT})")
    sub.add_argument("--jobs", type=int, choices=range(1, 25), help=parallelism.HELP)
    sub.add_argument("--lazy-aeneas", action="store_true",
                     help="Skip per-endpoint Aeneas retries during scan; retry only endpoints with drafts/obligations")
    sub.set_defaults(stop_after=None, storage_manifest=[], expect=None, rules=None)


def discover(root):
    """Prune nested manifests, generated trees and links, and reject ambiguous roots."""
    root = root.resolve(strict=True)
    require(root.is_dir(), "expected a repository directory")
    candidates = []
    def fail(error):
        raise error
    for parent, dirs, names in os.walk(root, onerror=fail):
        base = Path(parent)
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d not in
                         {"target", "node_modules", "__pycache__"})
        if "Cargo.toml" in names:
            require(not (base / "Cargo.toml").is_symlink(), "linked Cargo manifest")
            candidates.append(base)
            dirs.clear()
    require(candidates, "no Cargo.toml found, specify --workspace")
    require(len(candidates) == 1, "multiple Cargo roots, specify --workspace explicitly: " +
            ", ".join(str(p.relative_to(root)) for p in candidates))
    workspace, = candidates
    require((workspace / "Cargo.lock").is_file(), "workspace needs a pre-existing Cargo.lock")
    return workspace


def index_sources(scan):
    """Resolve each ABI target once. Keep raw text in memory, separate from receipts."""
    from . import source_resolution, helper_closure
    resolved = source_resolution.resolve(scan)
    closures = helper_closure.resolve(scan)
    require(resolved.keys() == closures.keys(), "different source and helper inventories")
    return dict(resolved=resolved, closures=closures)


def _endpoint_index(scan, index):
    from . import source_resolution, helper_closure
    table = {}
    for package, project in scan["packages"].items():
        for ep in project["endpoints"]:
            target = package + "::" + ep["name"]
            location = source_resolution.receipt(index["resolved"][target])
            closure = helper_closure.receipt(index["closures"][target])
            row = dict(source=location, closure=closure, translation=ep.get("status", "unknown"),
                       abi_sha256=fingerprint(ep["abi"]))
            for field in ("codec_translation", "boundary_translation"):
                if ep.get(field, {}).get("status") == "conditional":
                    row[field] = ep[field]
            table[target] = row
    return table


def collect(scan, plan, models, library, out, *, index=None, router=None):
    """Protocol observations can earn model evidence, never user intent or source credit."""
    from . import protocol
    root = Path(scan["workspace"])
    sources = {pkg: (root / p["project"]["source"]).read_text()
               for pkg, p in scan["packages"].items()}
    inventory = sorted(pkg + "::" + ep["name"] for pkg, p in scan["packages"].items()
                       for ep in p["endpoints"])
    selected = set(plan.get("selected", []))
    selected.update(ep for row, _ in models for ep in row["entrypoints"])
    inferences = []
    observations = protocol.infer(scan, sources, sorted(selected))
    extra = {}
    if index is not None:
        from . import protocol_flows
        resolved, closures = index["resolved"], index["closures"]
        extra["endpoint_index"] = _endpoint_index(scan, index)
        # Keep the whole-crate model builders. Per-call observations should
        # use the resolved method, never a namesake from a different impl.
        observations = [r for r in observations if r.get("stateful") or
                        all(resolved[t]["status"] != "resolved" and
                            not resolved[t].get("file") for t in r["entrypoints"])]
        # Infer whole-contract invariants only when every selected package
        # method is bound. Never drop an unavailable transition from induction.
        from . import protocol_accounting
        for package, project in scan["packages"].items():
            methods = {package + "::" + ep["name"]: resolved[package + "::" + ep["name"]]
                       for ep in project["endpoints"]}
            if not methods or any(r["status"] != "resolved" for r in methods.values()):
                continue
            if all(r["file"] == project["project"]["source"] and not r["trait_impl"]
                   for r in methods.values()):
                continue
            observations = [r for r in observations if not
                            (r.get("stateful") and r["stateful"]["package"] == package)]
            text = "\n".join(r["source"].lstrip() for r in methods.values())
            for row in protocol_accounting.infer(scan, {package: text}, sorted(selected)):
                pins = {t: methods[t]["source_sha256"] for t in row["entrypoints"]}
                row["citation"] = ", ".join(f"{methods[t]['file']}#L{methods[t]['line']}" for t in pins)
                row["dependencies"]["module_sources"] = pins
                row["dependencies_sha256"] = fingerprint(row["dependencies"])
                row.pop("sha256", None)
                row["sha256"] = fingerprint(row)
                observations.append(row)
        observations.extend(protocol_flows.infer(scan, resolved, closures, sorted(selected)))
        from . import llbc_accounting, llbc_effects
        from .execution import write_json
        ir = llbc_effects.extract(scan)
        write_json(out / "effects-llbc.json", ir)
        drafts, extra["storage_inference"] = llbc_effects.analyze(
            scan, resolved, closures, sorted(selected), ir=ir)
        if any(p.get("lazy_aeneas") for p in scan.get("packages", {}).values()):
            from . import scan as scan_mod
            needed = ({ep for r in drafts for ep in r["entrypoints"]}
                      | {ep for r, _ in models for ep in r["entrypoints"]}
                      | set(selected))
            if needed:
                scan_mod.retry_endpoints(scan, needed)
        bridge = _aeneas_bridge_dir(library)
        lib_root = bridge.parent if bridge is not None and bridge.name == "aeneas-bridge" else (
            Path(library).resolve().parent if Path(library).resolve().name == "SorobanLean" else Path(library).resolve()
        )
        acct_rows = llbc_accounting.infer(
            ir.get("endpoints", {}),
            aeneas_bridge_dir=bridge,
            check_lean=bridge is not None,
            selected=sorted(selected),
            scan=scan,
            out_dir=out,
        )
        observations = [r for r in observations if r.get("kind") != "accounting"]
        observations.extend(acct_rows)
        extra["arg_validation"] = arg_validation.audit_package(
            None,
            ir.get("endpoints", {}),
            scan=scan,
            library=lib_root,
            out_dir=out / "arg-validation",
            cache=out / "replay-cache",
            check_lean=bridge is not None,
            replay_refutations=True,
        )
        if importlib.util.find_spec("srbl_core.cross_contract") is not None:
            from . import aeneas_module, cross_contract
            graph = cross_contract.discover_workspace_graph(scan, root)
            if importlib.util.find_spec("srbl_core.cross_contract_proofs") is not None:
                from . import cross_contract_proofs
                edges = graph.get("edges", [])
                needed_pkgs = sorted({
                    pkg for edge in edges
                    for pkg in (edge.get("caller_pkg"), edge.get("callee_pkg"))
                    if pkg
                })
                elab_map = {}
                for pkg_name in needed_pkgs:
                    mod_dir = arg_validation._resolve_scan_module(scan, pkg_name)
                    crate_ns = pkg_name.replace("-", "_")
                    if bridge is not None and (root / "Cargo.toml").is_file():
                        try:
                            ext_res = cross_contract.extract_contract_crate(
                                pkg_name,
                                root,
                                lib_root,
                                out / "cross-contract" / "extract" / pkg_name,
                                use_heavy=True,
                            )
                            mod_dir = Path(ext_res["module_dir"])
                            crate_ns = ext_res["crate_ns"]
                        except (CheckError, OSError, subprocess.TimeoutExpired):
                            pass
                    if mod_dir is not None and (Path(mod_dir) / "Funs.lean").is_file():
                        try:
                            elab_map[pkg_name] = aeneas_module.elaborate_single(
                                Path(mod_dir), crate_ns=crate_ns
                            )
                        except (CheckError, OSError):
                            pass
                verified_edges = []
                for edge in edges:
                    try:
                        verified_edges.append(cross_contract_proofs.verify_edge(
                            edge,
                            elab_map.get(edge.get("caller_pkg")),
                            elab_map.get(edge.get("callee_pkg")),
                            lib_root,
                            out_dir=out / "cross-contract" / re.sub(r"[^A-Za-z0-9_.-]", "_", str(edge.get("id", "edge"))),
                            workspace=root,
                            run_replay=True,
                        ))
                    except (CheckError, OSError, subprocess.TimeoutExpired, ValueError) as err:
                        verified_edges.append({
                            "edge_id": edge.get("id"),
                            "caller_pkg": edge.get("caller_pkg"),
                            "caller_ep": edge.get("caller_ep"),
                            "callee_kind": edge.get("callee_kind"),
                            "callee_pkg": edge.get("callee_pkg"),
                            "callee_ep": edge.get("callee_ep"),
                            "status": "open_verify_failed",
                            "axioms_ok": False,
                            "reason": str(err)[:400],
                        })
                graph = dict(graph, verified_edges=verified_edges)
            extra["cross_contract"] = graph
        from . import map_drafts
        map_drafts.discharge(drafts, resolved, out, library, closures, scan, router=router)
        from . import keyed_drafts
        keyed_drafts.discharge(drafts, out, library)
        from . import draft_bridge
        draft_bridge.discharge(drafts, scan, out, library, ir=ir)
        observations.extend(drafts)
    for ordinal, row in enumerate(observations):
        require(row["source"] == "inferred" and row["intent"] == "inferred" and
                row["locked"] is False and row["entrypoints"] and set(row["entrypoints"]) <= selected,
                "protocol inference outside selected scope or attributed to user")
        proposal = row.get("stateful")
        if proposal:
            require(proposal["id"] == row["id"], "model does not match inference")
            hybrid_models.split(dict(format=hybrid_models.FORMAT, stateful=[proposal]), scan)
            check, _ = hybrid_models.verify(proposal, scan, library, out / "stateful" / f"inferred-{ordinal}",
                                            inferred=True)
            row = dict(row, proposal_sha256=row.get("sha256"), checks=[check],
                       assumptions=list(dict.fromkeys(row["assumptions"] + check["assumptions"])),
                       model_report=check["model_report"])
            if check["entrypoints"] and set(check["entrypoints"]) == set(row["entrypoints"]):
                row.update(status=check["status"], proof=check["proof"], replay=check["replay"])
            row.pop("sha256", None)
            row["sha256"] = fingerprint(row)
        inferences.append(row)
    from . import sdk_versions, slot_drafts
    slot_drafts.discharge(inferences, out, library)
    sdk_rows = sdk_versions.summary(scan)
    if sdk_rows:
        affected_sdk = {name: sel for name, sel in sdk_rows.items() if sel["semantics"] != "modeled"}
        for row in extra.get("arg_validation") or []:
            names = sorted({target.split("::")[0] for target in row.get("entrypoints", [])})
            row["sdk_semantics"] = [
                {"package": name, "sdk": sdk_rows[name]["sdk"], "semantics": sdk_rows[name]["semantics"]}
                for name in names if name in sdk_rows
            ]
            for name in names:
                sel = affected_sdk.get(name)
                if sel and sel.get("assumption") and sel["assumption"] not in row.setdefault("assumptions", []):
                    row["assumptions"].append(sel["assumption"])
            row.pop("sha256", None)
            row["sha256"] = fingerprint(row)
        cc_graph = extra.get("cross_contract")
        if isinstance(cc_graph, dict):
            for edge in cc_graph.get("verified_edges") or []:
                names = sorted({p for p in (edge.get("caller_pkg"), edge.get("callee_pkg")) if p})
                edge["sdk_semantics"] = [
                    {"package": name, "sdk": sdk_rows[name]["sdk"], "semantics": sdk_rows[name]["semantics"]}
                    for name in names if name in sdk_rows
                ]
                for name in names:
                    sel = affected_sdk.get(name)
                    if sel and sel.get("assumption") and sel["assumption"] not in edge.setdefault("assumptions", []):
                        edge["assumptions"].append(sel["assumption"])
    return dict(inventory=inventory, selected=sorted(selected), inferences=inferences, **extra)
