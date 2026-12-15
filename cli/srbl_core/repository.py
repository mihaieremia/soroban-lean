"""Discover one workspace and keep protocol inference separate from declared intent."""
import os
from pathlib import Path

from . import hybrid_models, parallelism
from .evidence import fingerprint
from .execution import require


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
    sub.add_argument("--effects", choices=("text", "llbc"), default="text",
                     help="Effect source: the source-text reader (default) or the LLBC extractor, "
                          "which also writes effects-llbc.json and a differential against the text reader")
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


def collect(scan, plan, models, library, out, *, index=None, router=None, effects="text"):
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
        from . import protocol_flows, state_candidates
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
        if effects == "llbc":
            from . import llbc_accounting, llbc_effects
            from .execution import write_json
            ir = llbc_effects.extract(scan)
            write_json(out / "effects-llbc.json", ir)
            extra["llbc_effects"] = llbc_effects.differential(ir, scan, resolved, closures, sorted(selected))
            drafts, extra["storage_inference"] = llbc_effects.analyze(
                scan, resolved, closures, sorted(selected), ir=ir)
            bridge = _aeneas_bridge_dir(library)
            acct_rows = llbc_accounting.infer(
                ir.get("endpoints", {}),
                aeneas_bridge_dir=bridge,
                check_lean=bridge is not None,
                selected=sorted(selected),
                scan=scan,
            )
            observations = [r for r in observations if r.get("kind") != "accounting"]
            observations.extend(acct_rows)
            if any(p.get("lazy_aeneas") for p in scan.get("packages", {}).values()):
                from . import scan as scan_mod
                needed = ({ep for r in drafts for ep in r["entrypoints"]}
                          | {ep for r in acct_rows for ep in r["entrypoints"]}
                          | {ep for r, _ in models for ep in r["entrypoints"]})
                if needed:
                    scan_mod.retry_endpoints(scan, needed)
        else:
            drafts, extra["storage_inference"] = state_candidates.analyze(scan, resolved, closures, sorted(selected))
        from . import map_drafts
        map_drafts.discharge(drafts, resolved, out, library, closures, scan, router=router)
        from . import keyed_drafts
        keyed_drafts.discharge(drafts, out, library)
        from . import draft_bridge
        draft_bridge.discharge(drafts, scan, out, library, ir=ir if effects == "llbc" else None)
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
    from . import slot_drafts
    slot_drafts.discharge(inferences, out, library)
    return dict(inventory=inventory, selected=sorted(selected), inferences=inferences, **extra)
