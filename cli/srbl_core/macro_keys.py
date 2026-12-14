"""Emit the SDK's generated field-name tables as local arrays, in an extraction-only override.

`#[contracttype]` structs (and, in soroban-sdk 23+, `#[contractevent]`) expand
to `const KEYS: [&'static str; N] = ["field", ...]`, used only as `&KEYS` in
the host map calls. The pinned Aeneas rejects any global whose type contains a
lifetime ("Unimplemented", interp/InterpStatements.ml:616), while the same
literals as a local array translate natively.

`prepare` copies the locked crates.io soroban-sdk-macros source and changes
exactly those generated items to `let KEYS: [&str; N] = [...]`, the same
values. It refuses unknown versions or unexpected match counts. Cargo's path
override keeps the resolved version and lockfile, as for the ethnum
compatibility override. The record beside the copy pins the original and
patched digest of every edited file; `recorded` verifies it, and every
evidence row from such an attempt states ASSUMPTION. User-written constants
are never touched.
"""
import json
import os
from pathlib import Path
import shutil
import tempfile

from .evidence import fingerprint
from .execution import CheckError, digest, require, run

ASSUMPTION = ("Extraction used a locked soroban-sdk-macros copy whose generated #[contracttype] or "
              "#[contractevent] field-name table is a local array instead of a const; the field-name "
              "literals are identical and the macro digests are pinned. The extracted source therefore "
              "differs from the code compiled to the deployed Wasm in exactly this item, so compiled-"
              "execution correspondence for this row also rests on that const/local equivalence.")
RECORD = "srbl-macro-keys.json"
PACKAGE = "soroban-sdk-macros"
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
# Generated item, expected count per file, for every macro release whose source was read.
_STRUCT = ("src/derive_struct.rs", "const KEYS: [&'static str; #field_count_usize]", 2)
_EVENT = ("src/derive_event.rs", "const KEYS: [&'static str; #data_params_count]", 1)
VERSIONS = {"20.5.0": (_STRUCT,), "22.0.7": (_STRUCT,), "28.0.0": (_STRUCT, _EVENT)}


def _replacement(item):
    return "#[allow(non_snake_case)] let KEYS: [&str; " + item.split("; ", 1)[1]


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
    metadata = json.loads(run(["cargo", "metadata", "--locked", "--format-version", "1"], root, timeout=timeout))
    packages = metadata.get("packages") if isinstance(metadata, dict) else None
    require(isinstance(packages, list) and all(isinstance(p, dict) for p in packages), "unexpected cargo metadata")
    candidates = [pkg for pkg in packages if pkg.get("name") == PACKAGE]
    require(len(candidates) == 1, f"expected exactly one resolved {PACKAGE}")
    package, = candidates
    require(package.get("source") == REGISTRY and package.get("version") in VERSIONS
            and isinstance(package.get("manifest_path"), str),
            f"unsupported {PACKAGE} source or version {package.get('version')}")
    src = Path(package["manifest_path"]).parent
    cache = Path(cache or cache_root()).resolve()
    cargo_home = Path(os.environ.get("CARGO_HOME") or Path.home() / ".cargo").resolve()
    workspace = Path(root).resolve()
    require(not cache.is_relative_to(workspace) and not cache.is_relative_to(cargo_home)
            and not workspace.is_relative_to(cache), "macro override cache must be outside the workspace and Cargo home")
    cache.mkdir(parents=True, exist_ok=True)
    build = Path(tempfile.mkdtemp(prefix=f"{PACKAGE}-{package['version']}-", dir=cache))
    crate = build / "crate"
    shutil.copytree(src, crate)
    files = []
    for rel, item, count in VERSIONS[package["version"]]:
        text = (crate / rel).read_text()
        require(text.count(item) == count, f"{PACKAGE} {package['version']} {rel} does not match the known table")
        (crate / rel).write_text(text.replace(item, _replacement(item)))
        files.append(dict(file=rel, original_sha256=digest(src / rel), patched_sha256=digest(crate / rel),
                          replaced=count))
    tree = _tree(crate)
    # Content-addressed: the same patch of the same release is reused, after verification.
    final = cache / f"{package['version']}-{tree[:16]}"
    record = dict(name="macro_keys", assumption=ASSUMPTION, package=PACKAGE, version=package["version"],
                  source=str(src), files=files, tree_sha256=tree, path=str(final))
    if final.exists():
        shutil.rmtree(build)
        require(recorded(final) == record, "cached macro override differs from a fresh patch")
    else:
        (crate / RECORD).write_text(json.dumps(record, indent=1, sort_keys=True))
        crate.rename(final)
        build.rmdir()
    return ("--config", "paths=" + json.dumps([str(final)], ensure_ascii=False)), record


def recorded(crate):
    """Verify a patched macro copy against its record and the registry source; None if absent."""
    path = Path(crate) / RECORD
    if not path.exists():
        return None
    try:
        record = json.loads(path.read_text())
    except ValueError as error:
        raise CheckError(f"unreadable macro override record {path}: {error}") from error
    require(record.get("name") == "macro_keys" and record.get("assumption") == ASSUMPTION
            and record.get("version") in VERSIONS, "unexpected macro override record")
    expected = {rel for rel, _, _ in VERSIONS[record["version"]]}
    require({f["file"] for f in record["files"]} == expected, "macro override record lists other files")
    for row in record["files"]:
        require(digest(Path(crate) / row["file"]) == row["patched_sha256"]
                and digest(Path(record["source"]) / row["file"]) == row["original_sha256"],
                f"macro override differs from its record: {row['file']}")
    require(_tree(crate) == record.get("tree_sha256") and Path(record.get("path", "")) == Path(crate),
            "macro override crate differs from its recorded tree digest")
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
