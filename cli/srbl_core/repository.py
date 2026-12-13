"""Discover one workspace and keep protocol inference separate from declared intent."""
import os
from pathlib import Path

from . import hybrid_models
from .evidence import fingerprint
from .execution import require


def configure(sub):
    sub.add_argument("--workspace", type=Path, help="Trusted repository or Cargo workspace (default cwd)")
    sub.add_argument("--soroban-lean", type=Path, help="Primed checkout (default SRBL_HOME or cwd)")
    sub.add_argument("--package", dest="repo_packages", action="append", default=[],
                     help="Select a Cargo contract package (repeatable, defaults to all)")
    sub.add_argument("--design", type=Path, help="Design requirements with endpoint citations")
    sub.add_argument("--spec", type=Path, help="Source, storage or mixed specification")
    sub.add_argument("--attempts", type=int, default=2)
    sub.add_argument("--budget", type=int, default=600, help="Cumulative provider seconds")
    sub.add_argument("--timeout", type=int, default=120, help="Provider seconds per attempt")
    sub.add_argument("--jobs", type=int, choices=range(1, 25), default=1)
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


def collect(scan, plan, models, library, out):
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
    for index, row in enumerate(protocol.infer(scan, sources, sorted(selected))):
        require(row["source"] == "inferred" and row["intent"] == "inferred" and
                row["locked"] is False and row["entrypoints"] and set(row["entrypoints"]) <= selected,
                "protocol inference outside selected scope or attributed to user")
        proposal = row.get("stateful")
        if proposal:
            require(proposal["id"] == row["id"], "model does not match inference")
            hybrid_models.split(dict(format=hybrid_models.FORMAT, stateful=[proposal]), scan)
            check, _ = hybrid_models.verify(proposal, scan, library, out / "stateful" / f"inferred-{index}",
                                            inferred=True)
            row = dict(row, proposal_sha256=row.get("sha256"), checks=[check],
                       assumptions=list(dict.fromkeys(row["assumptions"] + check["assumptions"])),
                       model_report=check["model_report"])
            if check["entrypoints"] and set(check["entrypoints"]) == set(row["entrypoints"]):
                row.update(status=check["status"], proof=check["proof"], replay=check["replay"])
            row.pop("sha256", None)
            row["sha256"] = fingerprint(row)
        inferences.append(row)
    return dict(inventory=inventory, selected=sorted(selected), inferences=inferences)
