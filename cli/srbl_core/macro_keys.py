"""Emit the SDK's generated field-name tables as local arrays, in an extraction-only override.

`#[contracttype]` structs (and, in soroban-sdk 23+, `#[contractevent]`) expand
to `const KEYS: [&'static str; N] = ["field", ...]`, used only as `&KEYS` in
the host map calls. The pinned Aeneas rejects any global whose type contains a
lifetime ("Unimplemented", interp/InterpStatements.ml:616), while the same
literals as a local array translate natively.

`prepare` copies the locked crates.io soroban-sdk-macros source and changes
exactly those generated items to `let KEYS: [&str; N] = [...]`, the same
values across any SDK 20.x+ release. Cargo's path override keeps the resolved
version and lockfile. The record beside the copy pins the original and patched
digest of every edited file; `recorded` verifies it, and every evidence row
from such an attempt states ASSUMPTION. User-written constants are never touched.
"""
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from .evidence import fingerprint
from .execution import CheckError, digest, require, run

ASSUMPTION = (
    "Extraction used a locked soroban-sdk-macros copy whose generated #[contracttype] or "
    "#[contractevent] field-name table is a local array instead of a const; the field-name "
    "literals are identical and the macro digests are pinned. The extracted source therefore "
    "differs from the code compiled to the deployed Wasm in exactly this item, so compiled-"
    "execution correspondence for this row also rests on that const/local equivalence."
)
RECORD = "srbl-macro-keys.json"
PACKAGE = "soroban-sdk-macros"
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"

_KEYS_RE = re.compile(r"const KEYS: \[&'static str; ([^\]\n]+)\]")
_SEMVER_RE = re.compile(r"^(\d+)\.(\d+)\.(\d+)(?:[-+].*)?$")


def _major_version(version):
    if not isinstance(version, str):
        return None
    match = _SEMVER_RE.fullmatch(version)
    return int(match.group(1)) if match else None


def _targets_for(src, version):
    major = _major_version(version)
    require(major is not None and major >= 20, f"unsupported {PACKAGE} source or version {version}")
    targets = [("src/derive_struct.rs", 2)]
    event_file = Path(src) / "src/derive_event.rs"
    if event_file.is_file() and _KEYS_RE.search(event_file.read_text()):
        targets.append(("src/derive_event.rs", 1))
    return targets


def _rewrite_keys(text):
    return _KEYS_RE.subn(r"#[allow(non_snake_case)] let KEYS: [&str; \1]", text)


def cache_root():
    """Extraction-only location: never the workspace, never the Cargo home or registry."""
    base = os.environ.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    return Path(base) / "srbl" / "macro-keys"


def _tree(crate):
    """Digest every file of the patched crate except the record itself."""
    files = sorted(p for p in Path(crate).rglob("*") if p.is_file() and p.name != RECORD)
    return fingerprint({str(p.relative_to(crate)): digest(p) for p in files})


def prepare(root, timeout, cache=None):
    """Return (cargo args, record) for a patched macro copy in the extraction cache, or raise CheckError."""
    metadata = json.loads(
        run(["cargo", "metadata", "--locked", "--format-version", "1"], root, timeout=timeout)
    )
    packages = metadata.get("packages") if isinstance(metadata, dict) else None
    require(
        isinstance(packages, list) and all(isinstance(p, dict) for p in packages),
        "unexpected cargo metadata",
    )
    candidates = [pkg for pkg in packages if pkg.get("name") == PACKAGE]
    require(len(candidates) == 1, f"expected exactly one resolved {PACKAGE}")
    (package,) = candidates
    version = package.get("version")
    major = _major_version(version)
    require(
        package.get("source") == REGISTRY
        and major is not None
        and major >= 20
        and isinstance(package.get("manifest_path"), str),
        f"unsupported {PACKAGE} source or version {version}",
    )
    src = Path(package["manifest_path"]).parent
    targets = _targets_for(src, version)
    cache = Path(cache or cache_root()).resolve()
    cargo_home = Path(os.environ.get("CARGO_HOME") or Path.home() / ".cargo").resolve()
    workspace = Path(root).resolve()
    require(
        not cache.is_relative_to(workspace)
        and not cache.is_relative_to(cargo_home)
        and not workspace.is_relative_to(cache),
        "macro override cache must be outside the workspace and Cargo home",
    )
    cache.mkdir(parents=True, exist_ok=True)
    build = Path(tempfile.mkdtemp(prefix=f"{PACKAGE}-{version}-", dir=cache))
    crate = build / "crate"
    shutil.copytree(src, crate)
    files = []
    for rel, expected_count in targets:
        target_path = crate / rel
        require(target_path.is_file(), f"missing {rel} in {PACKAGE} {version}")
        text = target_path.read_text()
        patched, count = _rewrite_keys(text)
        require(
            count == expected_count,
            f"{PACKAGE} {version} {rel} does not match the known table (found {count}, expected {expected_count})",
        )
        target_path.write_text(patched)
        files.append(
            dict(
                file=rel,
                original_sha256=digest(src / rel),
                patched_sha256=digest(target_path),
                replaced=count,
            )
        )
    tree = _tree(crate)
    # Content-addressed: the same patch of the same release is reused, after verification.
    final = cache / f"{version}-{tree[:16]}"
    record = dict(
        name="macro_keys",
        assumption=ASSUMPTION,
        package=PACKAGE,
        version=version,
        source=str(src),
        files=files,
        tree_sha256=tree,
        path=str(final),
    )
    if final.exists():
        shutil.rmtree(build, ignore_errors=True)
        cached = recorded(final, allow_missing_source=True)
        require(
            cached is not None
            and {k: v for k, v in cached.items() if k != "source"}
            == {k: v for k, v in record.items() if k != "source"}
            and all(digest(src / row["file"]) == row["original_sha256"] for row in record["files"]),
            "cached macro override differs from a fresh patch",
        )
    else:
        (crate / RECORD).write_text(json.dumps(record, indent=1, sort_keys=True))
        try:
            crate.rename(final)
        except OSError:
            shutil.rmtree(build, ignore_errors=True)
            cached = recorded(final, allow_missing_source=True)
            require(
                cached is not None
                and {k: v for k, v in cached.items() if k != "source"}
                == {k: v for k, v in record.items() if k != "source"}
                and all(digest(src / row["file"]) == row["original_sha256"] for row in record["files"]),
                "cached macro override differs from a fresh patch",
            )
        else:
            shutil.rmtree(build, ignore_errors=True)
    return ("--config", "paths=" + json.dumps([str(final)], ensure_ascii=False)), record


def recorded(crate, *, allow_missing_source=False):
    """Verify a patched macro copy against its record and the registry source; None if absent."""
    path = Path(crate) / RECORD
    if not path.exists():
        return None
    try:
        record = json.loads(path.read_text())
    except ValueError as error:
        raise CheckError(f"unreadable macro override record {path}: {error}") from error
    version = record.get("version")
    major = _major_version(version)
    require(
        record.get("name") == "macro_keys"
        and record.get("assumption") == ASSUMPTION
        and major is not None
        and major >= 20
        and isinstance(record.get("source"), str),
        "unexpected macro override record",
    )
    source_dir = Path(record["source"])
    source_exists = source_dir.is_dir()
    if not source_exists and not allow_missing_source:
        raise CheckError(f"missing macro override source directory: {source_dir}")
    if source_exists:
        expected = {rel for rel, _ in _targets_for(source_dir, version)}
    else:
        expected = {"src/derive_struct.rs"}
        if (Path(crate) / "src/derive_event.rs").is_file() and any(
            f.get("file") == "src/derive_event.rs" for f in record.get("files", ())
        ):
            expected.add("src/derive_event.rs")
    require({f["file"] for f in record["files"]} == expected, "macro override record lists other files")
    for row in record["files"]:
        patched_file = Path(crate) / row["file"]
        require(patched_file.is_file() and digest(patched_file) == row["patched_sha256"],
                f"macro override differs from its record: {row['file']}")
        if source_exists:
            orig_file = source_dir / row["file"]
            require(orig_file.is_file() and digest(orig_file) == row["original_sha256"],
                    f"macro override differs from its record: {row['file']}")
    require(
        _tree(crate) == record.get("tree_sha256") and Path(record.get("path", "")) == Path(crate),
        "macro override crate differs from its recorded tree digest",
    )
    return record


def summary(record):
    return {k: record[k] for k in ("name", "package", "version", "files", "tree_sha256", "path")}


def merge(target, crate):
    """State the override on evidence derived from an attempt that used it."""
    record = recorded(crate)
    if record is not None:
        assumptions = target.setdefault("assumptions", [])
        if ASSUMPTION not in assumptions:
            assumptions.append(ASSUMPTION)
        target["macro_override"] = summary(record)
    return target
