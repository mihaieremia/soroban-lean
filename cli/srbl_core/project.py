"""Cargo project selection and srbl workspace setup."""

import json
import os
from pathlib import Path
import re

from .execution import require, run
from .manifest import PATHS, project_path


def bridge_paths(library):
    bridge = library.resolve() / "aeneas-bridge"
    shim = bridge / "rust/soroban-sdk-aeneas-shim"
    require((shim / "Cargo.toml").is_file() and (bridge.parent / "SorobanLean/ProofAudit.lean").is_file(),
            "--soroban-lean must point to a Soroban Lean checkout")
    return bridge, shim


def cargo_metadata(root, contract):
    return json.loads(run(["cargo", "metadata", "--no-deps", "--format-version", "1",
                           "--manifest-path", contract], root))


def contract_targets(metadata):
    members = set(metadata["workspace_members"])
    return [(package, target) for package in metadata["packages"] if package["id"] in members
            for target in package["targets"] if "cdylib" in target["crate_types"]]


def feature_selection(args, names):
    """Split package/feature before Stellar silently skips unknown features."""
    requested = {name: set() for name in names}
    for token in (getattr(args, "features", "") or "").replace(",", " ").split():
        package, _, feature = token.rpartition("/")
        if "/" in token:
            require(package in names and feature, f"expected selected package/feature, got {token}")
        for name in ([package] if package else names):
            requested[name].add(feature)
    all_features = getattr(args, "all_features", False)
    no_default = getattr(args, "no_default_features", False)
    require(not (all_features and (any(requested.values()) or no_default)),
            "--all-features conflicts with --features and --no-default-features")
    flags = ["--all-features"] if all_features else ["--no-default-features"] if no_default else []
    return {name: flags + (["--features", ",".join(sorted(values))] if values else [])
            for name, values in requested.items()}


def project_paths(metadata, package, target, flags):
    root = Path(metadata["workspace_root"])
    target_dir = Path(metadata["target_directory"])
    wasm = target_dir / "wasm32v1-none/release" / (target["name"].replace("-", "_") + ".wasm")
    return {
        "contract": Path(package["manifest_path"]).relative_to(root).as_posix(),
        "source": os.path.relpath(target["src_path"], root),
        "wasm": wasm.relative_to(root).as_posix() if wasm.is_relative_to(root) else None,
        "target_directory": str(target_dir),
        "feature_flags": flags, "available_features": sorted(package["features"]),
        "build_scripts": [os.path.relpath(t["src_path"], root) for t in package["targets"]
                          if "custom-build" in t["kind"]],
        "features": None, "dependencies": None, "sdk": None,
    }


def resolve_project(root, name, project, timeout, env=None):
    """Resolve the selected Wasm build, excluding tests and sibling packages.

    Cargo metadata's workspace graph unifies features from unrelated packages.
    Use tree with depth prefixes instead and keep the original version/source.
    """
    flags = project["feature_flags"]
    if "--features" in flags:
        missing = set(flags[-1].split(",")) - set(project["available_features"])
        require(not missing, f"unknown features for {name}: {', '.join(sorted(missing))}")
    tree = run(["cargo", "tree", "--locked", "--package", name, "--target", "wasm32v1-none",
                "--edges", "normal,build", "--depth", "1", "--prefix", "depth", "--format", "{p}\t{f}",
                "--color", "never", *flags], root, timeout=timeout, env=env)
    deps = []
    for line in tree.splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r"([01])(\S+) v(\S+)(.*?)\t(.*)", line)
        require(match, f"unexpected cargo tree output for {name}: {line}")
        depth, package, version, location, active = match.groups()
        features = active.removesuffix(" (*)").split(",") if active else []
        if depth == "0":
            require(package == name, f"unexpected cargo tree root: {package}")
            project["features"] = features
        else:
            deps.append(dict(name=package, version=version, location=location.strip(), features=features))
    require(project["features"] is not None, f"missing cargo tree root for {name}")
    project["dependencies"] = deps
    project["sdk"] = sorted({d["version"] for d in deps if d["name"] == "soroban-sdk"})


def shim_cargo_file(package, source, shim, directory):
    deps = [dep for dep in package["dependencies"] if dep["kind"] not in ("dev", "build")]
    require(len(deps) == 1 and deps[0]["name"] == "soroban-sdk" and deps[0]["target"] is None
            and not deps[0]["optional"] and not deps[0]["features"],
            "automatic shim setup requires a single unconditional soroban-sdk dependency without extra features")
    require(not any(dep["kind"] == "build" for dep in package["dependencies"])
            and not any("custom-build" in t["kind"] for t in package["targets"]),
            "automatic shim setup does not model build scripts")

    def relative(path):
        return json.dumps(os.path.relpath(path, directory), ensure_ascii=False)

    sdk_key = deps[0]["rename"] or "soroban-sdk"
    return (
        '[package]\n' + f'name = {json.dumps(package["name"] + "-srbl-audit")}\n'
        'version = "0.1.0"\npublish = false\n'
        + f'edition = {json.dumps(package["edition"])}\n'
        + '[lib]\n' + f'path = {relative(source)}\n'
        + '[dependencies]\n'
        + f'{json.dumps(sdk_key)} = {{ package = "soroban-sdk-aeneas-shim", path = {relative(shim)} }}\n'
        + '[workspace]\n'
    )


def scaffold(args, root, manifest):
    bridge, shim = bridge_paths(args.soroban_lean)
    contract, audit, lean, proof, _ = (project_path(root, manifest[k]) for k in PATHS)
    require(audit.parent != contract.parent and audit.name == "Cargo.toml",
            "the audit Cargo.toml must be in a separate directory")
    metadata = cargo_metadata(root, contract)
    candidates = [c for c in contract_targets(metadata) if not args.package or c[0]["name"] == args.package]
    local = [c for c in candidates if Path(c[0]["manifest_path"]).resolve() == contract]
    if not args.package and local:
        candidates = local
    require(len(candidates) == 1, "select exactly one cdylib contract with --contract and --package")
    package, target = candidates[0]
    source = Path(target["src_path"]).resolve()
    require(source.is_relative_to(root) and source.is_file(), "the contract source must be inside the project")
    target_dir = Path(metadata["target_directory"]).resolve()
    if args.wasm is None:
        wasm = target_dir / "wasm32v1-none/release" / f"{target['name'].replace('-', '_')}.wasm"
        require(wasm.is_relative_to(root), "Cargo target directory is outside this project; set --wasm")
        manifest["wasm"] = wasm.relative_to(root).as_posix()
    manifest["package"] = package["name"]
    # The bridge imports legacy Lean modules. Generate in the same mode.
    manifest["lean_modules"] = False
    module = manifest["module"]
    def relative(path, base):
        return json.dumps(os.path.relpath(path, base), ensure_ascii=False)

    cargo_file = shim_cargo_file(package, source, shim, audit.parent)
    lake_file = (
        f'name = "{module}Audit"\ndefaultTargets = ["{module}"]\n'
        '[[require]]\nname = "soroban_lean_aeneas"\n'
        + f'path = {relative(bridge, lean)}\n'
        + f'[[lean_lib]]\nname = "{module}"\n'
    )
    files = {
        audit: cargo_file,
        lean / "lakefile.toml": lake_file,
        lean / "lean-toolchain": (bridge / "lean-toolchain").read_text(),
        lean / f"{module}.lean": f"import {module}.Funs\n",
        proof: f"import {module}\nimport SorobanLean.ProofAudit\n",
    }
    require(len(files) == 5, "scaffold paths overlap")
    missing = []
    if "wasm-regression" not in package["features"]:
        missing.append("Declare the wasm-regression feature in the contract package.")
    if not any(t["name"] == args.wasm_test and "test" in t["kind"] for t in package["targets"]):
        missing.append(f"Add the {args.wasm_test} integration test for the compiled Wasm.")
    return files, missing


def init(args):
    path = args.manifest.resolve()
    root = path.parent
    require(root.is_dir(), f"manifest directory does not exist: {root}")
    require(not path.exists(), f"manifest already exists: {path}")
    manifest = {
        "version": 1, "contract": args.contract or ("Cargo.toml" if args.soroban_lean else "contract/Cargo.toml"),
        "audit": args.audit, "lean": args.lean, "proof": args.proof or f"{args.lean}/Proof.lean",
        "wasm": args.wasm or "contract/target/wasm32v1-none/release/contract.wasm",
        "module": args.module, "lean_modules": not args.legacy_lean,
        "wasm_test": args.wasm_test, "assumptions": [
            "Review the correspondence between the production SDK and each extraction model.",
            "The extracted Rust proof relies on Charon/Aeneas and the declared Lean host models.",
            "Wasm regressions exercise selected calls.",
        ], "properties": [],
    }
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", manifest["module"]), "invalid Lean module name")
    for key in PATHS:
        project_path(root, manifest[key])
    if args.package:
        require(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_-]*", args.package), "invalid Cargo package name")
        manifest["package"] = args.package
    files, missing = scaffold(args, root, manifest) if args.soroban_lean else ({}, [])
    require(path not in files, "manifest path overlaps a scaffold file")
    files[path] = json.dumps(manifest, indent=2) + "\n"
    create_files(files)
    return {"manifest": str(path), "created": [str(file) for file in files], "setup_required": missing}


def create_files(files):
    """Check all destinations before creating any project file."""
    conflicts = [str(file) for file in files if file.exists() or file.is_symlink()]
    require(not conflicts, f"scaffold would overwrite: {', '.join(conflicts)}")
    for file, contents in files.items():
        file.parent.mkdir(parents=True, exist_ok=True)
        with file.open("x") as stream:
            stream.write(contents)
