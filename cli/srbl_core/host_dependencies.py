"""Protocol 30 host dependency discovery, never an implementation certificate.

The default mode never builds a crate. It reports name candidates across cfg
branches. compiler=True is for trusted local Cargo sources only. It collects
rustc THIR function references and closures *after* macro expansion. Trait
dispatch, drops, indirect calls and external crates still need separate proofs.
"""
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from . import host
from .evidence import fingerprint
from .execution import CheckError, digest, require
from .infer import _Unsupported, _spans

_IDENT = re.compile(r"[A-Za-z_]\w*")
_ENTRY = ["impl", "VmCallerEnv", "for", "Host", "{"]


def _inputs(root):
    paths = [root / "Cargo.toml", root / "src/host.rs", *sorted((root / "src").rglob("*.rs"))]
    for name in ("Cargo.lock", "build.rs"):
        if (root / name).is_file():
            paths.append(root / name)
    return {p.relative_to(root).as_posix(): digest(p) for p in dict.fromkeys(paths)}


def _item_candidates(source, path):
    """Distinguish import definitions from unrelated same-name functions."""
    try:
        spans = list(_spans(source))
    except _Unsupported as exc:
        raise CheckError(f"unparsed host source {path}") from exc
    tokens = [s[0] for s in spans]
    close, stack = {}, []
    for i, t in enumerate(tokens):
        if t in ("{", "(", "["):
            stack.append(i)
        elif t in ("}", ")", "]"):
            require(stack and tokens[stack[-1]] == {"}": "{", ")": "(", "]": "["}[t],
                    f"unbalanced Rust delimiters in {path}")
            close[stack.pop()] = i
    require(not stack, f"unclosed Rust delimiters in {path}")
    i, end_impl = 0, 0
    while i + 2 < len(tokens):
        if tokens[i] == "macro_rules" and tokens[i+1] == "!" and i+3 in close:
            i = close[i+3] + 1
            continue
        if path == "src/host.rs" and tokens[i:i+5] == _ENTRY:
            end_impl = close[i+4]
            i += 5
            continue
        entry = i < end_impl
        if tokens[i] == "fn" and _IDENT.fullmatch(tokens[i+1]):
            name = tokens[i+1]
            start = i + 2
            while start < len(tokens) and tokens[start] not in (";", "{"):
                start = close.get(start, start) + 1
            if start not in close:
                i += 1
                continue
            end = close[start]
            body = tokens[start+1:end]
            names = set()
            for j, t in enumerate(body[:-1]):
                if _IDENT.fullmatch(t) and t not in ("if", "while", "for", "match", "return", "as", "let"):
                    if body[j+1] == "(" or body[j+1:j+3] == ["::", "<"]:
                        names.add(t)
                    elif body[j+1] == "!":
                        names.add(t + "!")
            kind = "source_candidate"
        elif entry and tokens[i+1:i+3] == ["!", "("] and i+3 < end_impl:
            name, end = tokens[i+3], close[i+2]
            kind, names = "macro_candidate", {tokens[i] + "!"}
        else:
            i += 1
            continue
        left, right = spans[i][1], spans[end][2]
        line = source.count("\n", 0, left) + 1
        key = f"{path}:{line}:{left - source.rfind(chr(10), 0, left)}"
        yield key, dict(name=name, file=path, line=line, sha256=sha256(source[left:right].encode()).hexdigest(),
                        kind=kind, entry=entry, references=sorted(names))
        i = end + 1


def _source_graph(root, files):
    nodes, index = {}, defaultdict(list)
    for path in files:
        if path.endswith(".rs") and path.startswith("src/"):
            for key, node in _item_candidates((root / path).read_text(), path):
                nodes[key] = node
                index[node["name"]].append(key)
    for node in nodes.values():
        # Overloads stay unresolved. Unique lexical matches are candidates only.
        names = node.pop("references")
        node["calls"] = sorted(index[n][0] for n in names if len(index[n]) == 1)
        node["unresolved"] = [n for n in names if len(index[n]) != 1]
    return nodes


def _reachable(nodes, roots):
    pending, seen = list(roots), set()
    while pending:
        key = pending.pop()
        if key not in seen:
            seen.add(key)
            pending.extend(nodes[key]["calls"])
    return sorted(seen)


# Parse only compiler-produced THIR. Function paths include crate disambiguators.
# A reference to a function value or closure need not execute on every path.
_HEADER = re.compile(rb"^DefId\(0:\d+ ~ (soroban_env_host\[\w+\]::.+)\):\nThir \{", re.M)
_DEF = rb"DefId\(\d+:\d+ ~ ([^\n]+)\),"
_DIRECT = re.compile(rb"kind: Call \{\s+ty: FnDef\(\s+" + _DEF)
_REFERENCE = re.compile(rb"(?:ty: FnDef\(\s+|closure_id: )" + _DEF)
_LOCATION = re.compile(rb"span: (src/[^\n:]+\.rs):(\d+):")
_HOST_METHOD = re.compile(r"soroban_env_host\[\w+\]::host::\{impl#\d+\}::\w+")
_DISPATCH = re.compile(r"soroban_env_host\[\w+\]::vm::dispatch::\w+")


def _thir_graph(data):
    entries = list(_HEADER.finditer(data))
    require(entries and len(entries) == data.count(b"\nDefId(") + int(data.startswith(b"DefId(")),
            "unsupported rustc THIR headers")
    keys = [m.group(1).decode() for m in entries]
    known = set(keys)
    require(len(keys) == len(known), "duplicate THIR body")
    nodes = {}
    for i, key in enumerate(keys):
        end = entries[i+1].start() if i+1 < len(keys) else len(data)
        body = data[entries[i].end():end]
        require(body.rstrip().endswith(b"}"), "incomplete THIR body")
        loc = _LOCATION.search(body)
        direct = [path.decode() for path in _DIRECT.findall(body)]
        refs = {path.decode() for path in _REFERENCE.findall(body)}
        indirect = body.count(b"kind: Call {") - len(direct)
        unresolved = refs - known
        if indirect:
            unresolved.add("<indirect or unparsed call>")
        nodes[key] = dict(name=key.rsplit("::", 1)[1], kind="thir",
                          file=loc.group(1).decode() if loc else None,
                          line=int(loc.group(2)) if loc else None,
                          entry=bool(_HOST_METHOD.fullmatch(key) and
                                     b"soroban_env_common::VmCaller<" in body.partition(b"attributes:")[0]),
                          dispatch=bool(_DISPATCH.fullmatch(key)),
                          sha256=sha256(body).hexdigest(),
                          calls=sorted(refs & known), direct=sorted(set(direct)),
                          unresolved=sorted(unresolved), indirect_calls=indirect)
    return nodes


def _compile(root, features):
    require((root / "Cargo.lock").is_file(), "compiler inventory requires a locked host crate")
    require(all(re.fullmatch(r"[a-zA-Z0-9_+-]+", name) for name in features), "invalid host feature")
    with tempfile.TemporaryDirectory(prefix="srbl-host-inventory-") as work:
        env = dict(os.environ, RUSTUP_TOOLCHAIN="nightly-2026-11-25", RUSTUP_AUTO_INSTALL="0",
                   CARGO_NET_OFFLINE="true",
                   CARGO_BUILD_JOBS="1", CARGO_PROFILE_DEV_DEBUG="0")
        for key in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER",
                    "CARGO_BUILD_TARGET", "RUSTC_BOOTSTRAP", "RUSTC"):
            env.pop(key, None)

        def output(args):
            proc = subprocess.run(args, cwd=work, env=env, capture_output=True, timeout=900)
            require(proc.returncode == 0, f"{args[0]} failed: {proc.stderr[-1500:].decode(errors='replace')}")
            return proc.stdout

        rustc = output(["rustc", "-vV"]).decode()
        target = next(line[6:] for line in rustc.splitlines() if line.startswith("host: "))
        common = ["--offline", "--locked", "--no-default-features", "--manifest-path", str(root / "Cargo.toml")]
        if features:
            common.extend(["--features", ",".join(features)])
        metadata = json.loads(output(["cargo", "metadata", *common, "--format-version", "1",
                                      "--filter-platform", target]))
        packages = [p for p in metadata["packages"] if p["id"] == metadata["resolve"]["root"]]
        require(len(packages) == 1 and Path(packages[0]["manifest_path"]).resolve().parent == root,
                "Cargo resolved a different host")
        resolved, = [n for n in metadata["resolve"]["nodes"] if n["id"] == packages[0]["id"]]
        data = output(["cargo", "rustc", *common, "--lib", "--profile", "check", "--target-dir",
                       str(Path(work) / "target"), "--target", target, "--", "-Zunpretty=thir-flat"])
        return _thir_graph(data), dict(mode="rustc_thir", rustc=rustc, target=target,
                                       toolchain=env["RUSTUP_TOOLCHAIN"],
                                       features=features, resolved_features=sorted(resolved["features"]),
                                       default_features=False, thir_sha256=sha256(data).hexdigest())


def inventory(host_root: Path, compiler=False, features=()):
    """Index every catalog import even if the crate omits its implementation."""
    root = Path(host_root).resolve(strict=True)
    before = _inputs(root)
    manifest = (root / "Cargo.toml").read_text().partition("[package]")[2].split("\n[", 1)[0]
    version = re.search(r'(?m)^version\s*=\s*"([^"]+)"', manifest)
    require(re.search(r'(?m)^name\s*=\s*"soroban-env-host"', manifest) and version,
            "expected a versioned soroban-env-host package")
    require(compiler or not features, "select compiler mode to evaluate features")
    if compiler:
        nodes, config = _compile(root, sorted(set(features)))
    else:
        nodes = _source_graph(root, before)
        config = dict(mode="lexical_candidates", features="unevaluated", target="unevaluated")
    require(_inputs(root) == before, "host sources changed during inventory")
    imports, used = [], set()
    catalog = host.report()["imports"]
    expected = {row["name"] for row in catalog}
    uncatalogued = sorted({n["name"] for n in nodes.values()
                            if (n["entry"] or n.get("dispatch")) and n["name"] not in expected})
    for row in catalog:
        name = row["name"]
        roots = [k for k, n in nodes.items() if n["entry"] and n["name"] == name]
        dispatch = [k for k, n in nodes.items() if n.get("dispatch") and n["name"] == name]
        trait_refs = sorted({ref for k in dispatch for ref in nodes[k]["direct"]
                             if ref.endswith("::vmcaller_env::VmCallerEnv::" + name)})
        reachable = _reachable(nodes, roots + dispatch)
        used.update(reachable)
        status = "missing" if not roots else "ambiguous" if len(roots) != 1 else nodes[roots[0]]["kind"]
        imports.append(dict(import_id=row["module"] + "." + row["export"], name=name,
                            lean_model=row.get("lean"), limitations=row["limitations"],
                            status=status, root=roots[0] if len(roots) == 1 else None,
                            candidates=roots, dispatch=dispatch, dispatch_trait_references=trait_refs, reachable=reachable,
                            unresolved_nodes=sum(bool(nodes[k]["unresolved"]) for k in reachable),
                            host_correspondence="open"))
    pins = dict(schema="srbl.host-dependencies.v1", protocol=30, version=version.group(1),
                source_sha256=fingerprint(before), catalog_sha256=digest(Path(__file__).with_name("host30.json")),
                host_catalog_sha256=sha256(json.dumps(catalog, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
                configuration=config)
    return dict(**pins, identity=fingerprint(pins), files=before, uncatalogued=uncatalogued, imports=imports,
                nodes={key: nodes[key] for key in sorted(used)},
                correspondence="open", coverage=dict(imports=len(imports),
                    unique_roots=sum(i["root"] is not None for i in imports),
                    unique_dispatchers=sum(len(i["dispatch"]) == 1 for i in imports),
                    dispatch_trait_references=sum(len(i["dispatch_trait_references"]) == 1 for i in imports)),
                limitations=["Discovery only. Neither mode proves executable dependency closure.",
                             "Lexical mode follows unique names across cfg branches without type checking.",
                             "THIR mode follows local function references and closures before monomorphization.",
                             "Dispatch and method roots are independently indexed, not proved linked.",
                             "External calls, trait selection, implicit drops and indirect calls need separate evidence."])


CROSS_CONTRACT_HOST_IMPORTS = {
    "call": {
        "import_id": "d._",
        "lean_sdk": "SorobanLean.SDK.CrossContract.strict",
        "lean_bridge": "SorobanLeanAeneas.CrossContract.liftDispatch",
        "role": "strict_invoke",
    },
    "try_call": {
        "import_id": "d.0",
        "lean_sdk": "SorobanLean.SDK.CrossContract.attempt",
        "lean_bridge": "SorobanLeanAeneas.CrossContract.liftDispatchRecoverable",
        "role": "recoverable_invoke",
    },
    "authorize_as_curr_contract": {
        "import_id": "a.3",
        "lean_sdk": "SorobanLean.SDK.CrossContract.withAuthGrants",
        "lean_bridge": "SorobanLeanAeneas.CrossContract.addInvokerTransferGrant",
        "role": "scoped_auth_grants",
    },
    "require_auth": {
        "import_id": "a.0",
        "lean_sdk": "SorobanLean.SDK.Invocation.requireAuth",
        "lean_bridge": "SorobanLeanAeneas.HostBridge.requireAuth",
        "role": "auth_check",
    },
    "require_auth_for_args": {
        "import_id": "a._",
        "lean_sdk": "SorobanLean.SDK.AddressBindings.requireAuthForArgs",
        "lean_bridge": "SorobanLeanAeneas.HostBridge.requireAuthForArgs",
        "role": "auth_args_check",
    },
}


def cross_contract_host_surface(host_root: Path | None = None, *, inventory_report: dict | None = None) -> dict:
    """Summarize protocol-30 cross-contract dispatch & auth host primitives."""
    if inventory_report is None and host_root is not None:
        inventory_report = inventory(host_root)
    if inventory_report is not None:
        by_name = {row["name"]: row for row in inventory_report.get("imports", [])}
    else:
        by_name = {row["name"]: row for row in host.report()["imports"]}

    surface = {}
    for name, meta in CROSS_CONTRACT_HOST_IMPORTS.items():
        row = by_name.get(name) or {}
        surface[name] = {
            **meta,
            "present": bool(row),
            "status": row.get("status", "catalog_only"),
            "lean_model": row.get("lean_model") or row.get("lean"),
            "limitations": list(row.get("limitations") or ()),
            "host_correspondence": row.get("host_correspondence", "open"),
        }
    return {
        "format": "srbl-cross-contract-host-surface-v1",
        "primitives": surface,
        "all_present": all(item["present"] for item in surface.values()),
    }
