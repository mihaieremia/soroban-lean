"""Offline compiler evidence for a trusted, locked Soroban workspace.

rustc's expanded text has no semantics-preserving pretty-printer guarantee.
Retain it alongside the type-checked compiler MIR and index implementations
without inferring macro origin, trait identity or correspondence from names.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from .execution import CheckError, digest, require, write_json
from .infer import _CLOSE, _Unsupported, _spans
from .project import contract_targets


def fingerprint(record):
    return hashlib.sha256(json.dumps(record, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def implementations(expanded):
    """Index impl items, retaining exact offsets even inside modules and const blocks."""
    try:
        spans = list(_spans(expanded))
    except _Unsupported as exc:
        raise CheckError("cannot tokenize rustc expansion") from exc
    tokens = [s[0] for s in spans]
    stack, ends = [], {}
    for i, t in enumerate(tokens):
        if t in _CLOSE:
            stack.append(i)
        elif t in _CLOSE.values():
            require(stack and _CLOSE[tokens[stack[-1]]] == t, "unbalanced rustc expansion")
            ends[stack.pop()] = i
    require(not stack, "incomplete rustc expansion")
    result, modules, skip = [], [], -1
    for i, t in enumerate(tokens):
        if i <= skip:
            continue
        # rustc retains macro_rules definitions in expanded text. Their token
        # trees (and attribute arguments) are not compiled implementations.
        if t == "macro_rules" and tokens[i+1:i+2] == ["!"] and i+3 in ends:
            skip = ends[i+3]
            continue
        if t == "#" and i+1 in ends:
            skip = ends[i+1]
            continue
        while modules and modules[-1][1] < i:
            modules.pop()
        if t == "mod" and tokens[i+2:i+3] == ["{"]:
            modules.append((tokens[i+1], ends[i+2]))
        if t != "impl" or i and tokens[i-1] not in (";", "}", "{", "]", "unsafe", "default"):
            continue
        j, angle, trait, path = i+1, 0, None, None
        while j < len(tokens):
            tok = tokens[j]
            if not angle and tok in ("{", ";"):
                break
            if tok == "for" and not angle:
                trait = path
            if not angle and tok not in ("<", "::", "for"):
                path = tok
            angle += (tok == "<") - (tok == ">")
            j = ends.get(j, j) + 1
        require(j in ends and tokens[j] == "{", "unresolved implementation header")
        start, stop = spans[i][1], spans[ends[j]][2]
        methods, associated = [], {}
        k = j+1
        while k < ends[j]:
            if tokens[k] == "fn":
                methods.append(tokens[k+1])
            if tokens[k] == "type" and tokens[k+2:k+3] == ["="]:
                semi = tokens.index(";", k+3, ends[j])
                associated[tokens[k+1]] = expanded[spans[k+3][1]:spans[semi][1]].strip()
            k = ends.get(k, k) + 1
        result.append(dict(module="::".join(name for name, _ in modules),
                           header=expanded[start:spans[j][1]].rstrip(), trait=trait,
                           start=start, end=stop, line=expanded.count("\n", 0, start)+1,
                           sha256=hashlib.sha256(expanded[start:stop].encode()).hexdigest(),
                           methods=methods, associated_types=associated, correspondence="open"))
    return result


def typed_conversions(mir):
    """Preserve concrete compiler signatures and visible trait calls as L0 evidence.

    Optimized MIR may inline, merge or eliminate calls. It cannot certify the
    completeness of reachable implementations or the expanded text translation.
    """
    pattern = (r"^fn <impl at (.+?):(\d+):(\d+): (\d+):(\d+)>::"
               r"(try_from_val|from_val|try_into_val|into_val)\(([^\n]*)\) -> (.+?) \{$")
    rows = []
    for match in re.finditer(pattern, mir, re.M):
        filename, lo, col, hi, end_col, name, args, result = match.groups()
        stop = mir.find("\n}", match.end())
        require(stop >= 0, "missing typed conversion body")
        body = mir[match.start():stop+2]
        calls = sorted(set(re.findall(
            r"<[^\n;]*? as (?:TryIntoVal|IntoVal|TryFromVal|FromVal)<[^\n;]*?>>::(?:try_)?(?:from|into)_val\b",
            body)))
        rows.append(dict(file=filename, start=[int(lo), int(col)], end=[int(hi), int(end_col)],
                         method=name, arguments=args, result=result, calls=calls,
                         sha256=hashlib.sha256(body.encode()).hexdigest(), correspondence="open"))
    return rows


def _dependencies(metadata, graph, primary):
    """Pin path dependencies and the selected SDK family in addition to Cargo.lock."""
    selected = set(re.findall(r"^\d+(\S+) v(\S+)", graph, re.M))
    files = set()
    for package in metadata["packages"]:
        name = package["name"]
        if package["id"] == primary or (name, package["version"]) not in selected:
            continue
        if package["source"] is not None and not name.startswith("soroban-"):
            continue
        manifest = Path(package["manifest_path"])
        files.add(manifest)
        files.update((manifest.parent / "src").rglob("*.rs"))
        files.update(Path(t["src_path"]) for t in package["targets"] if not
                     {"bench", "test", "example"} & set(t["kind"]))
    return files


def _inputs(root, manifests, sources):
    """Use compiler dep-info for out-of-tree modules, includes and generated inputs."""
    paths = {root / "Cargo.toml", root / "Cargo.lock", *manifests, *sources}
    return {os.path.relpath(p, root): digest(p) for p in sorted(paths)}


def _tracked(root, depinfo):
    # Rustc emits a separate phony make rule for each tracked path.
    return {(root / line[:-1].replace("\\ ", " ")).resolve() for line in depinfo.read_text().splitlines()
            if line.endswith(":") and not line.startswith("#")}


def _graph(tree, package):
    lines = tree.splitlines()
    require(lines and lines[0].startswith(f"0{package} v") and "\t" in lines[0], "unexpected cargo tree")
    features = sorted(filter(None, lines[0].partition("\t")[2].split(",")))
    sdks = sorted(set(re.findall(r"^\d+soroban-sdk v(\S+)", tree, re.M)))
    return features, sdks[0] if len(sdks) == 1 else None


def capture(workspace: Path, package: str, out: Path, *, target="wasm32v1-none", features=(),
            default_features=True, all_features=False, timeout=600, target_dir=None):
    """Capture a cdylib package in one selected target/feature configuration."""
    root, out = workspace.resolve(), out.resolve()
    require(target in {"native", "wasm32v1-none"}, "unsupported expansion target")
    require((root / "Cargo.lock").is_file(), "macro resolution requires a locked Cargo workspace")
    require(not isinstance(features, str) and all(isinstance(s, str) and re.fullmatch(r"[\w.+/-]+", s)
                                                  for s in features), "expected a feature list")
    require(not all_features or default_features and not features, "conflicting Cargo feature selection")
    require(not out.exists() or out.is_dir() and not any(out.iterdir()), "fresh expansion directory required")
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="1", RUSTUP_AUTO_INSTALL="0")
    env.pop("RUSTC_BOOTSTRAP", None)

    def invoke(args, *, bootstrap=None, log=None):
        config = dict(env, RUSTC_BOOTSTRAP=bootstrap) if bootstrap else env
        result = subprocess.run(args, cwd=root, env=config, timeout=timeout, capture_output=True)
        if log:
            (out / log).write_bytes(result.stderr)
        if result.returncode:
            raise CheckError(f"{args[0]} failed during macro capture: " +
                             result.stderr.decode(errors="replace")[-1200:])
        return result.stdout.decode()

    metadata = json.loads(invoke(["cargo", "metadata", "--frozen", "--no-deps", "--format-version", "1"]))
    matches = [(p, t) for p, t in contract_targets(metadata) if p["name"] == package]
    require(len(matches) == 1 and root == Path(metadata["workspace_root"]), "select one workspace cdylib")
    p, lib = matches[0]
    crate = lib["name"].replace("-", "_")
    compiler = invoke([env.get("RUSTC", "rustc"), "-Vv"]).strip()
    triple = target
    stellar = None
    if target == "native":
        triple = next(line[6:] for line in compiler.splitlines() if line.startswith("host: "))
    else:
        # Metadata only. Stellar CLI must separately build and shake the deployable Wasm.
        stellar = invoke(["stellar", "--version"]).strip()
        require(stellar.startswith("stellar "), "unknown Stellar CLI")
        env["STELLAR_CLI_VERSION"] = stellar.split()[1]
        version = re.match(r"(\d+)\.(\d+)\.", env["STELLAR_CLI_VERSION"])
        if version and tuple(map(int, version.groups())) >= (25, 2):
            env["SOROBAN_SDK_BUILD_SYSTEM_SUPPORTS_SPEC_SHAKING_V2"] = "1"
    flags = ["--frozen", "--target", triple, "--package", package]
    if all_features:
        flags.append("--all-features")
    if not default_features:
        flags.append("--no-default-features")
    if features:
        flags.extend(["--features", ",".join(sorted(set(features)))])
    graph = invoke(["cargo", "tree", *flags, "--edges", "normal,build", "--prefix", "depth",
                    "--format", "{p}\t{f}", "--color", "never"])
    active, sdk = _graph(graph, package)
    meta_flags = ["--all-features"] if all_features else []
    if not default_features:
        meta_flags.append("--no-default-features")
    if features:
        meta_flags.extend(["--features", ",".join(f"{package}/{f}" if "/" not in f else f
                                                 for f in sorted(set(features)))])
    resolved = json.loads(invoke(["cargo", "metadata", "--frozen", "--format-version", "1",
                                  "--filter-platform", triple, *meta_flags]))
    manifests = _dependencies(resolved, graph, p["id"]) | {Path(p["manifest_path"])}
    manifests.update(Path(t["src_path"]) for t in p["targets"] if "custom-build" in t["kind"])
    principal = Path(lib["src_path"])
    initial = _inputs(root, manifests, [principal])
    rustc = ["cargo", "rustc", *flags, "--release", "--lib", "--"]
    with tempfile.TemporaryDirectory(prefix="srbl-macro-") as tmp:
        env["CARGO_TARGET_DIR"] = str(Path(target_dir).resolve() if target_dir else tmp)
        # Unique output names force Cargo to rerun rustc even on a warm cache.
        depinfo = Path(tmp) / "expanded.d"
        expanded = invoke([*rustc, "-Zunpretty=expanded", f"--emit=dep-info={depinfo}"],
                          bootstrap=crate, log="expansion.log")
        require(expanded and depinfo.is_file(), "missing compiler expansion or dep-info")
        (out / "expanded.rs").write_text(expanded)
        tracked = _tracked(root, depinfo)
        require(principal in tracked, "compiler did not report the selected source")
        before = _inputs(root, manifests, tracked)
        typed, info = Path(tmp) / "typed.mir", Path(tmp) / "typed.d"
        invoke([*rustc, f"--emit=mir={typed},dep-info={info}"], log="typed.log")
        require(typed.is_file() and typed.stat().st_size and _tracked(root, info) == tracked,
                "typed compiler inputs differ from expansion inputs")
        (out / "typed.mir").write_bytes(typed.read_bytes())
        require(before == _inputs(root, manifests, tracked) and initial == _inputs(root, manifests, [principal]),
                "Rust inputs changed during macro capture")
    (out / "dependencies.txt").write_text(graph.replace(f"({root})", "($WORKSPACE)").replace(
        f"({root}/", "($WORKSPACE/"))
    result = dict(format="srbl-macro-resolution-v1", status="captured", package=package, crate=crate,
                  target=target, target_triple=triple, features=active, profile="release",
                  compiler_version=compiler, stellar=stellar, cargo=invoke(["cargo", "-V"]).strip(),
                  sdk_version=sdk, inputs=before, source_sha256=fingerprint(before),
                  dependency_sha256=digest(out / "dependencies.txt"),
                  expanded_sha256=digest(out / "expanded.rs"), mir_sha256=digest(out / "typed.mir"),
                  implementations=implementations(expanded),
                  typed_conversions=typed_conversions((out / "typed.mir").read_text()),
                  source_correspondence="open",
                  host_correspondence="open", replay="required")
    result["sha256"] = fingerprint(result)
    write_json(out / "macro-resolution.json", result)
    return result


def validate_capture(out: Path, expected_sha256: str):
    """Check artifacts against a separately retained pin, without executing the workspace.

    This validates recorded bytes only. For independent compiler replay regenerate
    them from the trusted workspace and compare the resulting receipt digest.
    """
    receipt = json.loads((out / "macro-resolution.json").read_text())
    require(receipt.get("format") == "srbl-macro-resolution-v1" and receipt.get("status") == "captured",
            "expected captured compiler evidence")
    content = {key: value for key, value in receipt.items() if key != "sha256"}
    require(fingerprint(content) == receipt.get("sha256") == expected_sha256, "macro receipt changed")
    for path, key in [("expanded.rs", "expanded_sha256"), ("typed.mir", "mir_sha256"),
                      ("dependencies.txt", "dependency_sha256")]:
        require(digest(out / path) == receipt[key], f"{path} changed")
    require(fingerprint(receipt["inputs"]) == receipt["source_sha256"], "invalid input manifest")
    require(implementations((out / "expanded.rs").read_text()) == receipt["implementations"],
            "expanded implementations differ")
    require(typed_conversions((out / "typed.mir").read_text()) == receipt["typed_conversions"],
            "typed conversion index differs")
    return receipt
