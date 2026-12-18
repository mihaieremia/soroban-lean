"""Content-addressed scan artifact cache and changed-package discovery."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from .evidence import digest
from .execution import write_json

CACHE_FORMAT = "srbl-scan-cache-v2"


def cache_dir():
    env = os.environ.get("SRBL_SCAN_CACHE_DIR")
    return Path(env).expanduser() if env else Path.home() / ".cache" / "srbl" / "scan"


def enabled(args=None):
    if os.environ.get("SRBL_NO_CACHE") == "1":
        return False
    return not getattr(args, "no_cache", False)


def _tree_digests(root, directory):
    out = []
    if not directory.is_dir():
        return out
    for path in sorted(directory.rglob("*")):
        if not path.is_file():
            continue
        if any(part in ("target", ".git", ".srbl") for part in path.parts):
            continue
        if path.suffix in (".rs", ".toml") or path.name == "build.rs":
            try:
                rel = path.relative_to(root).as_posix()
            except ValueError:
                rel = str(path)
            out.append((rel, digest(path)))
    return out


def _member_dep_dirs(metadata, pkg):
    members = set(metadata.get("workspace_members", []))
    by_name = {p["name"]: p for p in metadata.get("packages", []) if p.get("id") in members}
    seen, stack, dirs = {pkg["name"]}, [pkg], []
    while stack:
        cur = stack.pop()
        for dep in cur.get("dependencies", ()):
            if dep.get("kind") in (None, "normal") and dep["name"] in by_name and dep["name"] not in seen:
                seen.add(dep["name"])
                p = by_name[dep["name"]]
                dirs.append(Path(p["manifest_path"]).resolve().parent)
                stack.append(p)
    return dirs


def package_key(root, metadata, pkg, *, flags, toolchain, versions, initial_lock,
                shim=None, strict_preflight=False, endpoints=(), contract_imports=(),
                lazy_aeneas=False):
    """Deterministic content-addressed key for one contract package's scan artifacts."""
    root = Path(root).resolve()
    pkg_dir = Path(pkg["manifest_path"]).resolve().parent
    crate_dirs = [pkg_dir, *[d for d in _member_dep_dirs(metadata, pkg) if d != pkg_dir]]

    source_files = []
    for d in crate_dirs:
        source_files.extend(_tree_digests(root, d))
    root_toml = root / "Cargo.toml"
    core_dir = Path(__file__).resolve().parent
    scanner_modules = (
        "scan.py",
        "project.py",
        "macro_keys.py",
        "source_resolution.py",
        "contract_imports.py",
        "diverging_calls.py",
        "fn_item_eta.py",
        "llbc_lower.py",
        "extraction.py",
        "sdk_versions.py",
        "sdk_lines.json",
    )
    scanner_files = {
        name: digest(core_dir / name)
        for name in scanner_modules
        if (core_dir / name).is_file()
    }
    shim_digests = {}
    if shim:
        shim_path = Path(shim).resolve()
        rust_root = shim_path if (shim_path / "soroban-sdk-aeneas-shim").is_dir() else shim_path.parent
        for sub in (
            "soroban-sdk-aeneas-shim",
            "soroban-sdk-aeneas-macros",
            "stellar-macros-aeneas-shim",
            "stellar-oz-aeneas-shim",
            "fixed-point-math-1.3.0",
            "soroban-host-trait",
        ):
            subdir = rust_root / sub
            if not subdir.is_dir():
                continue
            for p in sorted(subdir.rglob("*")):
                if not p.is_file() or "target" in p.relative_to(subdir).parts:
                    continue
                if p.suffix == ".rs" or p.name == "Cargo.toml":
                    shim_digests[p.relative_to(rust_root).as_posix()] = digest(p)
    payload = {
        "format": CACHE_FORMAT,
        "package": pkg["name"],
        "flags": sorted(flags),
        "strict_preflight": bool(strict_preflight),
        "lazy_aeneas": bool(lazy_aeneas),
        "endpoints": sorted(endpoints),
        "toolchain": toolchain,
        "versions": {k: (v.get("version") or v.get("path")) for k, v in sorted(versions.items())},
        "lockfile": initial_lock,
        "root_toml": digest(root_toml) if root_toml.is_file() else None,
        "shim": str(shim) if shim else None,
        "scanner": scanner_files,
        "shim_sources": shim_digests,
        "contract_imports": [(r.get("path"), r.get("sha256")) for r in contract_imports],
        "sources": source_files,
    }
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def _rewrite_paths(value, old_prefix, new_prefix):
    if isinstance(value, str):
        if value == old_prefix or value.startswith(old_prefix + "/"):
            return new_prefix + value[len(old_prefix):]
        return value
    if isinstance(value, list):
        return [_rewrite_paths(v, old_prefix, new_prefix) for v in value]
    if isinstance(value, dict):
        return {k: _rewrite_paths(v, old_prefix, new_prefix) for k, v in value.items()}
    return value


def restore(key, dest, *, root_cache=None):
    """Restore cached package directory and report dict, rewriting artifact paths to dest."""
    base = (root_cache or cache_dir()) / key
    meta_path = base / "meta.json"
    report_path = base / "report.json"
    artifacts = base / "artifacts"
    if not (meta_path.is_file() and report_path.is_file() and artifacts.is_dir()):
        return None
    try:
        meta = json.loads(meta_path.read_text())
        report = json.loads(report_path.read_text())
    except (OSError, json.JSONDecodeError):
        return None
    orig_dir = meta.get("orig_dir")
    if not isinstance(orig_dir, str) or report.get("status") != "discovered":
        return None
    manifest = meta.get("manifest")
    if manifest is not None:
        if not isinstance(manifest, dict):
            return None
        actual = {
            p.relative_to(artifacts).as_posix(): digest(p)
            for p in sorted(artifacts.rglob("*"))
            if p.is_file()
        }
        if actual != manifest:
            return None
    dest = Path(dest)
    if dest.exists():
        shutil.rmtree(dest)
    try:
        shutil.copytree(artifacts, dest)
    except OSError:
        return None
    restored = _rewrite_paths(report, orig_dir, str(dest))
    restored["cache"] = {"hit": True, "key": key}
    return restored


def store(key, directory, report, *, root_cache=None):
    """Persist a discovered package's directory and report atomically into the cache."""
    if report.get("status") != "discovered":
        return False
    base = root_cache or cache_dir()
    target = base / key
    if (target / "report.json").is_file() and (target / "artifacts").is_dir():
        return True
    base.mkdir(parents=True, exist_ok=True)
    tmp = Path(tempfile.mkdtemp(prefix=f"{key[:12]}.", dir=base))
    try:
        shutil.copytree(directory, tmp / "artifacts")
        manifest = {
            p.relative_to(tmp / "artifacts").as_posix(): digest(p)
            for p in sorted((tmp / "artifacts").rglob("*"))
            if p.is_file()
        }
        to_save = dict(report)
        to_save.pop("cache", None)
        write_json(tmp / "report.json", to_save)
        write_json(tmp / "meta.json", {"format": CACHE_FORMAT, "orig_dir": str(directory), "manifest": manifest})
        if target.exists():
            shutil.rmtree(tmp, ignore_errors=True)
            return True
        try:
            os.replace(tmp, target)
        except OSError:
            shutil.rmtree(tmp, ignore_errors=True)
            return (target / "report.json").is_file() and (target / "artifacts").is_dir()
        return True
    except OSError:
        shutil.rmtree(tmp, ignore_errors=True)
        return False


def changed_packages(root, metadata, targets):
    """Return contract package names affected by uncommitted git changes, or None if unavailable."""
    root = Path(root)
    try:
        proc = subprocess.run(["git", "-C", str(root), "status", "--porcelain"],
                              capture_output=True, text=True, timeout=15)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0:
        return None
    changed = []
    for line in proc.stdout.splitlines():
        if not line.strip():
            continue
        entry = line[3:].strip()
        if " -> " in entry:
            entry = entry.split(" -> ", 1)[1]
        changed.append((root / entry).resolve())
    if not changed:
        return set()
    if any(p in ((root / "Cargo.toml").resolve(), (root / "Cargo.lock").resolve()) for p in changed):
        return {pkg["name"] for pkg, _ in targets}
    affected = set()
    for pkg, _ in targets:
        dirs = [Path(pkg["manifest_path"]).resolve().parent, *_member_dep_dirs(metadata, pkg)]
        if any(any(p == d or p.is_relative_to(d) for d in dirs) for p in changed):
            affected.add(pkg["name"])
    return affected
