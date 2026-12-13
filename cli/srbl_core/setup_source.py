"""Prepare inferred source verification without modifying Cargo or existing proofs."""
import json
from pathlib import Path
import shlex
import subprocess
import tempfile

from .demo import offline
from .execution import CheckError, doctor, require, run
from .project import bridge_paths, cargo_metadata, contract_targets, create_files, resolve_project
from .source_replay import prepare


def readiness(root, library, packages):
    """Probe the same tool versions and local dependencies used by verify --auto."""
    diagnostics = []
    tools = doctor(library if library.is_dir() else root)
    for name, tool in tools.items():
        if not tool["ok"]:
            diagnostics.append(f"Check {name} with srbl doctor and docs/tutorials/quickstart.md")
    try:
        bridge_paths(library)
        with tempfile.TemporaryDirectory(prefix="srbl-setup-") as work:
            prepare(Path(work), library)
    except (OSError, ValueError, KeyError, TypeError, CheckError) as error:
        diagnostics.append(f"Prepare the Lean checkout and cached dependencies. {error}")
    try:
        target = run(["rustc", "--print", "target-libdir", "--target", "wasm32v1-none"], root, timeout=15)
        require(any(Path(target.strip()).glob("libcore-*.rlib")), "target core library absent")
    except (OSError, subprocess.TimeoutExpired, CheckError) as error:
        diagnostics.append(f"Install the wasm32v1-none target for the selected Rust toolchain. {error}")
    if not (root / "Cargo.lock").is_file():
        diagnostics.append(f"Prepare the workspace lockfile at {root / 'Cargo.lock'}")
    else:
        for name in packages:
            try:
                resolve_project(root, name, {"feature_flags": []}, timeout=30)
            except (OSError, subprocess.TimeoutExpired, CheckError) as error:
                diagnostics.append(f"Check locked dependencies and Cargo cache for {name}. {error}")
    return tools, diagnostics


def setup(workspace: Path, library: Path, out: Path) -> dict:
    """Write an editable starter and a readiness snapshot, preserving all prior inputs."""
    offline()
    result = dict(format="srbl-setup-v1", status="error", exit_code=2)
    try:
        workspace, library = workspace.resolve(), library.resolve()
        require(not out.is_symlink(), "choose a setup directory without a symlink")
        out = out.resolve()
        metadata = cargo_metadata(workspace, workspace / "Cargo.toml")
        root = Path(metadata["workspace_root"])
        packages = sorted({pkg["name"] for pkg, _ in contract_targets(metadata)})
        require(packages, f"no cdylib contract targets in {root}")
        spec = dict(format="srbl-spec-v1", entrypoints=[f"{name}::*" for name in packages],
                    infer=True, properties=[])
        tools, diagnostics = readiness(root, library, packages)
        path = out / "spec.json"
        command = ["srbl", "verify", "--auto", "--workspace", str(root), "--soroban-lean", str(library),
                   "--spec", str(path), "--json"]
        report = dict(result, status="incomplete" if diagnostics else "ready",
                      exit_code=3 if diagnostics else 0, workspace=str(root), packages=packages,
                      spec=str(path), tools=tools, diagnostics=diagnostics, next_command=shlex.join(command))
        create_files({path: json.dumps(spec, indent=2) + "\n",
                      out / "setup.json": json.dumps(report, indent=2) + "\n"})
        return report
    except (OSError, ValueError, KeyError, TypeError, CheckError, subprocess.TimeoutExpired) as error:
        return dict(result, diagnostics=[str(error)])
