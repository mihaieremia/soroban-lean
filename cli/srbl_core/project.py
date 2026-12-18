"""Cargo project selection and srbl workspace setup."""

import json
import os
from pathlib import Path
import re
import tomllib

from . import sdk_versions
from .execution import require, run
from .manifest import PATHS, project_path

WASM_TARGETS = ("wasm32-unknown-unknown", "wasm32v1-none")
_MOCK_DIRS = frozenset({"mocks", "mock", "test-suites"})
_CONTRACT_IMPORT_RE = re.compile(
    r'(contractimport\s*!\s*[(\[{]\s*(?:[^)\]}]*?\b)?file\s*=\s*)"((?:[^"\\]|\\.)*)"'
)
_OZ_CRATES = {
    "stellar-access",
    "stellar-contract-utils",
    "stellar-tokens",
    "stellar-governance",
}


def _cargo_env(env=None):
    merged = dict(os.environ if env is None else env)
    merged["RUSTC_WRAPPER"] = ""
    return merged


def bridge_paths(library):
    bridge = library.resolve() / "aeneas-bridge"
    shim = bridge / "rust/soroban-sdk-aeneas-shim"
    require(
        (shim / "Cargo.toml").is_file() and (bridge.parent / "SorobanLean/ProofAudit.lean").is_file(),
        "--soroban-lean must point to a Soroban Lean checkout",
    )
    return bridge, shim


def cargo_metadata(root, contract):
    return json.loads(
        run(
            ["cargo", "metadata", "--no-deps", "--format-version", "1", "--manifest-path", contract],
            root,
            env=_cargo_env(),
        )
    )


def contract_targets(metadata):
    members = set(metadata["workspace_members"])
    return [
        (package, target)
        for package in metadata["packages"]
        if package["id"] in members
        for target in package["targets"]
        if "cdylib" in target["crate_types"]
    ]


def is_test_mock_package(metadata, package):
    """Return True for test-mock cdylib crates under mocks/ or forcing dependency `testutils`."""
    root = Path(metadata.get("workspace_root", ".")).resolve()
    manifest = package.get("manifest_path")
    if manifest:
        try:
            rel_parts = Path(manifest).resolve().relative_to(root).parts[:-1]
            if any(part in _MOCK_DIRS for part in rel_parts):
                return True
        except ValueError:
            pass
    for dep in package.get("dependencies", ()):
        if dep.get("kind") in (None, "normal") and not dep.get("optional"):
            if "testutils" in (dep.get("features") or ()):
                return True
    return False


def _rewrite_contract_imports_tree(src_root, dest_src, manifest_dir):
    for folder, _, names in os.walk(dest_src):
        for name in names:
            if not name.endswith(".rs"):
                continue
            copied = Path(folder) / name
            text = copied.read_text(errors="replace")
            if "contractimport" not in text:
                continue
            orig = src_root / copied.relative_to(dest_src)

            def replace(match):
                raw = match.group(2)
                if os.path.isabs(raw):
                    return match.group(0)
                cand = Path(os.path.normpath(manifest_dir / raw))
                if not cand.exists():
                    alt = Path(os.path.normpath(orig.parent / raw))
                    if alt.exists():
                        cand = alt
                return f"{match.group(1)}{json.dumps(str(cand), ensure_ascii=False)}"

            updated = _CONTRACT_IMPORT_RE.sub(replace, text)
            if updated != text:
                copied.write_text(updated)


def _rewrite_shim_deps(manifest_path, shim, directory, timeout=120):
    """Redirect transitive `soroban-sdk`-using crates into `directory/_deps` using the shim."""
    import shutil

    full_meta = json.loads(
        run(
            ["cargo", "metadata", "--locked", "--offline", "--format-version", "1", "--manifest-path", str(manifest_path)],
            Path(manifest_path).parent,
            timeout=timeout,
            env=_cargo_env(),
        )
    )
    pkgs = {p["id"]: p for p in full_meta.get("packages", ())}
    nodes = {n["id"]: n for n in full_meta.get("resolve", {}).get("nodes", ())}
    root_id = full_meta.get("resolve", {}).get("root")
    if not root_id or root_id not in nodes:
        return {}
    rust_root = Path(shim).resolve().parent
    bridge_pkgs = {"soroban-sdk", "stellar-macros", "soroban-fixed-point-math"} | _OZ_CRATES
    memo = {}

    def uses_bridge(pkg_id, seen):
        if pkg_id in memo:
            return memo[pkg_id]
        if pkg_id in seen:
            return False
        pkg = pkgs.get(pkg_id)
        if not pkg:
            return False
        if pkg["name"] in bridge_pkgs:
            memo[pkg_id] = True
            return True
        if Path(pkg["manifest_path"]).resolve().is_relative_to(rust_root):
            memo[pkg_id] = False
            return False
        node = nodes.get(pkg_id, {})
        next_seen = seen | {pkg_id}
        res = any(uses_bridge(dep_id, next_seen) for dep_id in node.get("dependencies", ()))
        memo[pkg_id] = res
        return res

    # Collect transitive normal dependencies of root that depend on soroban-sdk / OZ / stellar-macros.
    rewrite_ids = []
    visited = {root_id}
    stack = list(nodes[root_id].get("dependencies", ()))
    while stack:
        pid = stack.pop()
        if pid in visited:
            continue
        visited.add(pid)
        pkg = pkgs.get(pid)
        if not pkg or pkg["name"] in bridge_pkgs:
            continue
        if Path(pkg["manifest_path"]).resolve().is_relative_to(rust_root):
            continue
        if not uses_bridge(pid, set()):
            continue
        # Only rewrite normal dependencies (skip build/proc-macro-only crates unless normal).
        if any(t.get("kind") == ["proc-macro"] for t in pkg.get("targets", ())):
            continue
        rewrite_ids.append(pid)
        for dep_id in nodes.get(pid, {}).get("dependencies", ()):
            stack.append(dep_id)

    if not rewrite_ids:
        return {}

    deps_dir = Path(directory).resolve() / "_deps"
    deps_dir.mkdir(parents=True, exist_ok=True)
    by_name = {}
    for pid in rewrite_ids:
        pkg = pkgs[pid]
        by_name[pkg["name"]] = deps_dir / pkg["name"]

    for pid in rewrite_ids:
        pkg = pkgs[pid]
        orig_dir = Path(pkg["manifest_path"]).resolve().parent
        dest_dir = by_name[pkg["name"]]
        if dest_dir.exists():
            shutil.rmtree(dest_dir)
        shutil.copytree(orig_dir, dest_dir, ignore=shutil.ignore_patterns("target", ".git"))
        _rewrite_contract_imports_tree(orig_dir, dest_dir, orig_dir)
        lib_target = next((t for t in pkg.get("targets", ()) if "lib" in t.get("kind", ()) or "rlib" in t.get("kind", ()) or "cdylib" in t.get("kind", ())), None)
        lib_rel = os.path.relpath(lib_target["src_path"], orig_dir) if lib_target else "src/lib.rs"
        lib_name = (lib_target["name"] if lib_target else pkg["name"]).replace("-", "_")
        cargo_text = shim_cargo_file(
            pkg,
            dest_dir / lib_rel,
            shim,
            dest_dir,
            dep_overrides=by_name,
            lib_name=lib_name,
            package_name=pkg["name"],
            package_version=pkg.get("version", "0.1.0"),
            include_workspace=False,
        )
        (dest_dir / "Cargo.toml").write_text(cargo_text)

    return by_name


def prepare_shim_sources(package, source, directory, *, shim=None, timeout=120):
    """Prepare shim crate sources and transitive soroban-sdk dependency overrides inside `directory`."""
    import shutil

    src_file = Path(source).resolve()
    src_root = src_file.parent
    manifest_path = package.get("manifest_path")
    manifest_dir = Path(manifest_path).resolve().parent if manifest_path else src_root.parent
    has_import = False
    for folder, dirs, names in os.walk(src_root):
        dirs[:] = [d for d in dirs if d not in ("target", ".git")]
        for name in names:
            if name.endswith(".rs") and "contractimport" in (Path(folder) / name).read_text(errors="replace"):
                has_import = True
                break
        if has_import:
            break

    dest_src_file = src_file
    if has_import:
        dest_src = Path(directory).resolve() / "src"
        if dest_src.exists():
            shutil.rmtree(dest_src)
        shutil.copytree(src_root, dest_src, ignore=shutil.ignore_patterns("target", ".git"))
        _rewrite_contract_imports_tree(src_root, dest_src, manifest_dir)
        dest_src_file = dest_src / src_file.relative_to(src_root)

    dep_overrides = {}
    if shim is not None and manifest_path and Path(manifest_path).is_file():
        dep_overrides = _rewrite_shim_deps(manifest_path, shim, directory, timeout=timeout)

    return dest_src_file, dep_overrides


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
    require(
        not (all_features and (any(requested.values()) or no_default)),
        "--all-features conflicts with --features and --no-default-features",
    )
    flags = ["--all-features"] if all_features else ["--no-default-features"] if no_default else []
    return {
        name: flags + (["--features", ",".join(sorted(values))] if values else [])
        for name, values in requested.items()
    }


def _parse_major_sdk(value):
    if value is None:
        return None
    if isinstance(value, int):
        return value
    if isinstance(value, (list, tuple)):
        for item in value:
            major = _parse_major_sdk(item)
            if major is not None:
                return major
        return None
    match = re.search(r"(\d+)", str(value))
    return int(match.group(1)) if match else None


def _cargo_config_target(directory):
    for parent in (directory, *directory.parents):
        cfg = parent / ".cargo/config.toml"
        if cfg.is_file():
            try:
                data = tomllib.loads(cfg.read_text())
            except (OSError, ValueError):
                continue
            target = (data.get("build") or {}).get("target")
            if isinstance(target, str) and target in WASM_TARGETS:
                return target
    return None


def detect_wasm_target(metadata, sdk_version=None, *, package=None):
    """Select wasm32-unknown-unknown (SDK <= 22) vs wasm32v1-none (SDK >= 23), honoring .cargo/config.toml."""
    root = Path(metadata.get("workspace_root", ".")) if isinstance(metadata, dict) else Path(".")
    pkg_dir = Path(package["manifest_path"]).parent if isinstance(package, dict) and package.get("manifest_path") else root
    explicit = _cargo_config_target(pkg_dir) or _cargo_config_target(root)
    if explicit:
        return explicit

    major = _parse_major_sdk(sdk_version)
    if major is None and isinstance(metadata, dict):
        lockfile = root / "Cargo.lock"
        if lockfile.is_file() and isinstance(package, dict) and package.get("name"):
            try:
                det = sdk_versions.detect(lockfile, package["name"])
                major = _parse_major_sdk(det.get("sdk"))
            except OSError:
                major = None
        if major is None and lockfile.is_file():
            try:
                pkgs = [p["version"] for p in sdk_versions.parse_lock(lockfile.read_text()) if p["name"] == "soroban-sdk"]
                if len(set(pkgs)) == 1:
                    major = _parse_major_sdk(pkgs[0])
            except OSError:
                major = None
        if major is None and isinstance(package, dict):
            for dep in package.get("dependencies", []):
                if dep.get("name") == "soroban-sdk":
                    major = _parse_major_sdk(dep.get("req"))
                    if major is not None:
                        break
    if major is not None:
        return "wasm32-unknown-unknown" if major <= 22 else "wasm32v1-none"
    return "wasm32v1-none"


def _wasm_artifact(target_dir, triple, crate_ident):
    release = target_dir / triple / "release" / f"{crate_ident}.wasm"
    optimized = target_dir / triple / "optimized" / f"{crate_ident}.wasm"
    if optimized.is_file() and not release.is_file():
        return optimized
    return release


def project_paths(metadata, package, target, flags):
    root = Path(metadata["workspace_root"])
    target_dir = Path(metadata["target_directory"])
    triple = detect_wasm_target(metadata, package=package)
    wasm = _wasm_artifact(target_dir, triple, target["name"].replace("-", "_"))
    return {
        "contract": Path(package["manifest_path"]).relative_to(root).as_posix(),
        "source": os.path.relpath(target["src_path"], root),
        "target": triple,
        "wasm": wasm.relative_to(root).as_posix() if wasm.is_relative_to(root) else None,
        "target_directory": str(target_dir),
        "feature_flags": flags,
        "available_features": sorted(package["features"]),
        "build_scripts": [
            os.path.relpath(t["src_path"], root)
            for t in package["targets"]
            if "custom-build" in t["kind"]
        ],
        "features": None,
        "dependencies": None,
        "sdk": None,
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
    triple = project.get("target") or "wasm32v1-none"
    tree = run(
        [
            "cargo",
            "tree",
            "--locked",
            "--offline",
            "--package",
            name,
            "--target",
            triple,
            "--edges",
            "normal,build",
            "--depth",
            "1",
            "--prefix",
            "depth",
            "--format",
            "{p}\t{f}",
            "--color",
            "never",
            *flags,
        ],
        root,
        timeout=timeout,
        env=_cargo_env(env),
    )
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
    if project["sdk"]:
        detected = detect_wasm_target(dict(workspace_root=str(root)), project["sdk"])
        project["target"] = detected


def _active_optional_deps(package, active_features):
    enabled = set()
    pkg_features = package.get("features") or {}
    stack = list(active_features or ())
    if not stack and "default" in pkg_features:
        stack.append("default")
    seen = set()
    while stack:
        feat = stack.pop()
        if feat in seen:
            continue
        seen.add(feat)
        for item in pkg_features.get(feat, ()):
            dep_name = item.split("/", 1)[0].removeprefix("dep:")
            enabled.add(dep_name)
            if item in pkg_features:
                stack.append(item)
    return enabled


def shim_cargo_file(
    package,
    source,
    shim,
    directory,
    *,
    active_features=(),
    extra_deps=None,
    dep_overrides=None,
    lib_name=None,
    package_name=None,
    package_version="0.1.0",
    include_workspace=True,
):
    deps = [
        dep
        for dep in package["dependencies"]
        if dep["kind"] not in ("dev", "build") and dep.get("target") is None
    ]
    enabled_opt = _active_optional_deps(package, active_features)
    active_deps = []
    for dep in deps:
        dep_name = dep["name"]
        dep_key = dep.get("rename") or dep_name
        if dep_name.startswith("cvlr") and dep_key not in enabled_opt and dep_name not in enabled_opt:
            continue
        if dep.get("optional") and dep_key not in enabled_opt and dep_name not in enabled_opt:
            continue
        active_deps.append(dep)

    require(
        any(dep["name"] == "soroban-sdk" for dep in active_deps),
        "automatic shim setup requires a soroban-sdk dependency",
    )
    require(
        not any(dep["kind"] == "build" for dep in package["dependencies"])
        and not any("custom-build" in t["kind"] for t in package["targets"]),
        "automatic shim setup does not model build scripts",
    )

    shim = Path(shim).resolve()
    rust_root = shim.parent

    def relative(path):
        return json.dumps(os.path.relpath(path, directory), ensure_ascii=False)

    dep_lines = []
    saw_oz = False
    saw_macros = False
    seen_keys = set()
    for dep in active_deps:
        name = dep["name"]
        key = dep.get("rename") or name
        if key in seen_keys:
            continue
        seen_keys.add(key)
        if name == "soroban-sdk":
            dep_lines.append(f'{json.dumps(key)} = {{ package = "soroban-sdk-aeneas-shim", path = {relative(shim)} }}')
        elif name == "stellar-macros":
            saw_macros = True
            dep_lines.append(
                f'{json.dumps(key)} = {{ package = "stellar-macros-aeneas-shim", path = {relative(rust_root / "stellar-macros-aeneas-shim")} }}'
            )
        elif name in _OZ_CRATES:
            saw_oz = True
            dep_lines.append(
                f'{json.dumps(key)} = {{ package = "stellar-oz-aeneas-shim", path = {relative(rust_root / "stellar-oz-aeneas-shim")} }}'
            )
        elif dep_overrides and name in dep_overrides:
            parts = [f"path = {relative(dep_overrides[name])}"]
            if dep.get("rename"):
                parts.insert(0, f'package = {json.dumps(name)}')
            if dep.get("features"):
                parts.append(f'features = {json.dumps(dep["features"])}')
            if dep.get("uses_default_features") is False:
                parts.append("default-features = false")
            dep_lines.append(f'{json.dumps(key)} = {{ {", ".join(parts)} }}')
        elif name == "soroban-fixed-point-math" and (rust_root / "fixed-point-math-1.3.0").is_dir():
            dep_lines.append(
                f'{json.dumps(key)} = {{ package = "soroban-fixed-point-math", path = {relative(rust_root / "fixed-point-math-1.3.0")} }}'
            )
        elif dep.get("path"):
            parts = [f"path = {relative(dep['path'])}"]
            if dep.get("rename"):
                parts.insert(0, f'package = {json.dumps(name)}')
            if dep.get("features"):
                parts.append(f'features = {json.dumps(dep["features"])}')
            if dep.get("uses_default_features") is False:
                parts.append("default-features = false")
            dep_lines.append(f'{json.dumps(key)} = {{ {", ".join(parts)} }}')
        else:
            parts = [f'version = {json.dumps(dep.get("req") or "*")}']
            if dep.get("rename"):
                parts.insert(0, f'package = {json.dumps(name)}')
            if dep.get("features"):
                parts.append(f'features = {json.dumps(dep["features"])}')
            if dep.get("uses_default_features") is False:
                parts.append("default-features = false")
            dep_lines.append(f'{json.dumps(key)} = {{ {", ".join(parts)} }}')

    if saw_macros and not saw_oz and "stellar-oz-aeneas-shim" not in seen_keys:
        dep_lines.append(
            f'"stellar-oz-aeneas-shim" = {{ path = {relative(rust_root / "stellar-oz-aeneas-shim")} }}'
        )
    elif saw_macros and "stellar-oz-aeneas-shim" not in seen_keys:
        dep_lines.append(
            f'"stellar-oz-aeneas-shim" = {{ path = {relative(rust_root / "stellar-oz-aeneas-shim")} }}'
        )

    for key, spec in (extra_deps or {}).items():
        if key not in seen_keys:
            dep_lines.append(f"{json.dumps(key)} = {spec}")

    lib_section = f"[lib]\npath = {relative(source)}\n"
    if lib_name:
        lib_section = f"[lib]\nname = {json.dumps(lib_name)}\npath = {relative(source)}\n"
    return (
        "[package]\n"
        + f'name = {json.dumps(package_name or (package["name"] + "-srbl-audit"))}\n'
        + f'version = {json.dumps(package_version)}\npublish = false\n'
        + f'edition = {json.dumps(package["edition"])}\n'
        + lib_section
        + "[dependencies]\n"
        + "\n".join(dep_lines)
        + ("\n[workspace]\n" if include_workspace else "\n")
    )


def scaffold(args, root, manifest):
    bridge, shim = bridge_paths(args.soroban_lean)
    contract, audit, lean, proof, _ = (project_path(root, manifest[k]) for k in PATHS)
    require(
        audit.parent != contract.parent and audit.name == "Cargo.toml",
        "the audit Cargo.toml must be in a separate directory",
    )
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
        triple = detect_wasm_target(metadata, package=package)
        wasm = _wasm_artifact(target_dir, triple, target["name"].replace("-", "_"))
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
        + f"path = {relative(bridge, lean)}\n"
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
        "version": 1,
        "contract": args.contract or ("Cargo.toml" if args.soroban_lean else "contract/Cargo.toml"),
        "audit": args.audit,
        "lean": args.lean,
        "proof": args.proof or f"{args.lean}/Proof.lean",
        "wasm": args.wasm or "contract/target/wasm32v1-none/release/contract.wasm",
        "module": args.module,
        "lean_modules": not args.legacy_lean,
        "wasm_test": args.wasm_test,
        "assumptions": [
            "Review the correspondence between the production SDK and each extraction model.",
            "The extracted Rust proof relies on Charon/Aeneas and the declared Lean host models.",
            "Wasm regressions exercise selected calls.",
        ],
        "properties": [],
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
