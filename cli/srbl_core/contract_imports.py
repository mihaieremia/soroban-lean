"""Build `contractimport!` Wasm inputs before the contracts that read them.

`contractimport!(file = "...")` reads a Wasm file, relative to the importing
crate's manifest directory, while the importer compiles. A path into the
workspace target directory that names a workspace cdylib is rebuilt here, for
exactly that triple and profile, before the importer. An existing artifact is
never trusted. A committed file inside the workspace is hashed, not rebuilt.
Anything else keeps a precise disposition. If the importer then fails to
build, the scan names the import instead of a generic compiler error.
"""
import json
import os
from pathlib import Path
import tomllib

from .execution import digest, require, run
from .infer import _Unsupported, _spans

TRIPLES = ("wasm32-unknown-unknown", "wasm32v1-none")


def literals(text):
    """Yield (line, path) for every `contractimport!(file = "...")` outside comments."""
    spans = list(_spans(text))
    tokens = [t for t, _, _ in spans]
    for i, token in enumerate(tokens):
        if token != "contractimport" or tokens[i+1:i+3] != ["!", "("]:
            continue
        if tokens[i+3:i+6] != ["file", "=", "<literal>"]:
            yield text.count("\n", 0, spans[i][1]) + 1, None
            continue
        raw = text[spans[i+5][1]:spans[i+5][2]]
        try:
            value = json.loads(raw) if raw.startswith('"') else None
        except ValueError:
            value = None
        yield text.count("\n", 0, spans[i][1]) + 1, value if isinstance(value, str) else None


def package_imports(package, target):
    """Return every literal import in the cdylib's source tree, with its location."""
    source = Path(target["src_path"]).parent
    manifest_dir = Path(package["manifest_path"]).parent
    found = []
    for folder, dirs, names in os.walk(source):
        dirs[:] = sorted(d for d in dirs if d != "target")
        for name in sorted(names):
            if not name.endswith(".rs"):
                continue
            path = Path(folder) / name
            text = path.read_text(errors="replace")
            if "contractimport" not in text:
                continue
            try:
                rows = list(literals(text))
            except _Unsupported:
                rows = [(None, None)]
            for line, literal in rows:
                found.append(dict(file=os.path.relpath(path, manifest_dir), line=line, literal=literal,
                                  path=None if literal is None else os.path.normpath(manifest_dir / literal)))
    return found


def _profiles(root):
    try:
        table = tomllib.loads((root / "Cargo.toml").read_text()).get("profile", {})
    except (OSError, ValueError):
        return {"release", "debug"}
    return {"release", "debug"} | set(table)


def classify(row, root, target_dir, members, profiles):
    """Return the disposition of one import without reading or building anything."""
    if row["path"] is None:
        return dict(kind="unsupported_literal",
                    detail="contractimport! without a literal `file = \"...\"` path")
    root = Path(root)
    target_dir = Path(target_dir)
    path = Path(row["path"])
    if path.is_relative_to(target_dir):
        parts = path.relative_to(target_dir).parts
        if len(parts) == 3 and parts[2].endswith(".wasm") and parts[2][:-5] in members:
            triple, profile, name = parts
            member = members[name[:-5]]
            if triple not in TRIPLES:
                return dict(kind="unsupported_target", member=member,
                            detail=f"{triple} is not a Soroban Wasm target ({', '.join(TRIPLES)})")
            if profile not in profiles:
                return dict(kind="not_a_cargo_output", member=member,
                            detail=f"{profile} is not a Cargo profile; this file comes from a "
                                   "post-processing step that the scan does not reproduce")
            return dict(kind="workspace_member", member=member, triple=triple, profile=profile)
        return dict(kind="unknown_target_artifact",
                    detail="the path is in the Cargo target directory but names no workspace cdylib")
    if not path.is_relative_to(root):
        return dict(kind="outside_workspace", detail=f"{path} is outside the workspace {root}")
    if path.is_symlink() or not path.is_file():
        return dict(kind="missing_file" if not path.exists() else "not_a_regular_file",
                    detail=f"{path.relative_to(root)} is not a committed regular file in the workspace")
    return dict(kind="workspace_file")


def build_command(row, root):
    profile = ["--release"] if row["profile"] == "release" else \
        [] if row["profile"] == "debug" else ["--profile", row["profile"]]
    return ["cargo", "build", "--locked", "--lib", "--manifest-path", root / "Cargo.toml",
            "--package", row["member"], "--target", row["triple"], *profile]


def toolchain(root):
    """Return the rustc that Cargo uses in `root`, honouring rust-toolchain files and RUSTUP_TOOLCHAIN."""
    env = dict(os.environ, RUSTC_WRAPPER="")
    fields = dict(line.split(": ", 1) for line in run(["rustc", "-vV"], root, env=env).splitlines()[1:] if ": " in line)
    require(fields.get("release") and fields.get("commit-hash"), "rustc -vV did not report release and commit-hash")
    return {k: fields[k] for k in ("release", "commit-hash", "host", "LLVM version") if k in fields}


def prepare(metadata, package, target, build, built, compiler=toolchain):
    """Build workspace-member imports depth first; return evidence rows and failures.

    `build(stage, argv)` runs one command and returns a scan stage record.
    `built` caches member builds across importers in one scan. Import cycles
    and failures stay visible. An existing file the scan cannot reproduce is
    hashed and marked `unreproduced`; whether the importer reads it is unknown.
    Each rebuilt pin records the compiler, target and profile that produced it.
    """
    root = Path(metadata["workspace_root"])
    target_dir = Path(metadata["target_directory"])
    members = {}
    owners = {}
    for pkg in metadata["packages"]:
        if pkg["id"] not in metadata["workspace_members"]:
            continue
        for t in pkg["targets"]:
            if "cdylib" in t["crate_types"]:
                members[t["name"].replace("-", "_")] = pkg["name"]
                owners[pkg["name"]] = (pkg, t)
    profiles = _profiles(root)
    rows, failures = [], []

    def visit(pkg, tgt, chain):
        for row in package_imports(pkg, tgt):
            row = dict(importer=pkg["name"], **row)
            row.update(classify(row, root, target_dir, members, profiles))
            rows.append(row)
            if row["kind"] == "workspace_member":
                member = row["member"]
                key = (member, row["triple"], row["profile"])
                if member in chain:
                    row["kind"] = "import_cycle"
                    row["detail"] = " -> ".join(chain + (member,))
                    failures.append(row)
                    continue
                if key not in built:
                    visit(*owners[member], chain + (member,))
                    rustc = compiler(root)
                    built[key] = dict(build(f"import-{member}-{row['triple']}-{row['profile']}",
                                            build_command(row, root)),
                                      toolchain=dict(rustc=rustc, target=row["triple"], profile=row["profile"]))
                row["build"] = built[key]
                if built[key]["status"] != "passed":
                    failures.append(row)
                    continue
            if row["kind"] in ("workspace_member", "workspace_file"):
                path = Path(row["path"])
                if path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root):
                    row["sha256"] = digest(path)
                else:
                    row["kind"] = "missing_output"
                    row["detail"] = f"{path} was not produced at the referenced path"
                    failures.append(row)
            elif row["path"] is not None and Path(row["path"]).is_file():
                row["sha256"] = digest(Path(row["path"]))
                row["origin"] = "unreproduced"

    visit(package, target, (package["name"],))
    return rows, failures


def recheck(rows, root, compiler=toolchain):
    """Fail if a pinned import, or the compiler that rebuilt it, changed since its pin."""
    current = None
    for row in rows:
        if "sha256" in row:
            require(Path(row["path"]).is_file() and digest(Path(row["path"])) == row["sha256"],
                    f"contractimport input changed during the scan: {row['path']}")
        pinned = row.get("build", {}).get("toolchain")
        if pinned:
            current = current or compiler(root)
            require(current == pinned["rustc"],
                    f"contractimport pin {row['path']} is stale: rebuilt with rustc {pinned['rustc']['release']} "
                    f"({pinned['rustc']['commit-hash'][:12]}), now {current['release']} "
                    f"({current['commit-hash'][:12]})")


def explain(rows):
    """Name the imports that can explain a failed importer build."""
    return [f"{r['importer']} {r['file']}:{r['line']} {r['literal']!r}: {r['kind']}"
            + (f" ({r['detail']})" if r.get("detail") else "")
            for r in rows if "sha256" not in r]


def workspace_cdylibs(metadata):
    """Map normalized cdylib stem -> {package, target, manifest_path, crate_dir} for workspace members."""
    members = set(metadata.get("workspace_members") or ())
    out = {}
    for pkg in metadata.get("packages") or ():
        if pkg.get("id") not in members:
            continue
        for t in pkg.get("targets") or ():
            if "cdylib" in (t.get("crate_types") or ()):
                stem = t["name"].replace("-", "_")
                out[stem] = {
                    "package": pkg["name"],
                    "target": t["name"],
                    "manifest_path": pkg["manifest_path"],
                    "crate_dir": str(Path(pkg["manifest_path"]).parent),
                }
    return out


def link_imports(metadata, *, rows=None, packages=None):
    """Link `contractimport!(file = "...")` artifacts back to workspace Cargo members or opaque Wasm.

    Does not build anything; attaches `callee_kind` (`workspace_contract` vs `external_opaque_wasm`),
    `callee_pkg` (workspace Cargo package name or None), and `wasm_stem`.
    """
    root = Path(metadata["workspace_root"])
    target_dir = Path(metadata["target_directory"])
    cdylibs = workspace_cdylibs(metadata)
    members = {stem: info["package"] for stem, info in cdylibs.items()}
    profiles = _profiles(root)

    if rows is None:
        selected = set(packages) if packages is not None else None
        workspace_ids = set(metadata.get("workspace_members") or ())
        raw_rows = []
        for pkg in metadata.get("packages") or ():
            if pkg.get("id") not in workspace_ids:
                continue
            if selected is not None and pkg["name"] not in selected:
                continue
            for t in pkg.get("targets") or ():
                if "cdylib" not in (t.get("crate_types") or ()):
                    continue
                for item in package_imports(pkg, t):
                    row = dict(importer=pkg["name"], **item)
                    row.update(classify(row, root, target_dir, members, profiles))
                    raw_rows.append(row)
    else:
        raw_rows = [dict(r) for r in rows]

    linked = []
    for row in raw_rows:
        if "kind" not in row:
            row.update(classify(row, root, target_dir, members, profiles))
        path_val = row.get("path")
        stem = Path(path_val).stem if isinstance(path_val, str) and path_val.endswith(".wasm") else None
        member = row.get("member")
        if member is None and stem and row.get("kind") in ("workspace_member", "not_a_cargo_output", "unsupported_target"):
            member = members.get(stem)
        if member and row.get("kind") in ("workspace_member", "not_a_cargo_output"):
            row["callee_kind"] = "workspace_contract"
            row["callee_pkg"] = member
        else:
            row["callee_kind"] = "external_opaque_wasm"
            row["callee_pkg"] = None
        row["wasm_stem"] = stem
        linked.append(row)
    return linked


