"""Inspect typed production guest forwarding bodies for the default Wasm configuration."""
import json
import os
from pathlib import Path
import re
import subprocess

from srbl_core import sdk_inventory as sdk
from srbl_core.execution import digest, require, write_json

_FORWARD = re.compile(r"soroban_env_guest\[[\da-f]+\]::guest::\{impl#\d+\}::(\w+)")
_EXTERN = re.compile(r"soroban_env_guest\[[\da-f]+\]::guest::\w+::\{extern#\d+\}::(\w+)")


def edges(graph, imports, sdk_graph=None):
    """Distinguish a direct extern call from an internal or trait name."""
    by_name = {}
    callers = {name: [] for name in imports}
    for key, node in graph.items():
        for dep in node["direct_host_dependencies"]:
            callers[dep].append(key)
        if wrapper := _FORWARD.fullmatch(key):
            targets = [call for call in node["calls"] if _EXTERN.fullmatch(call)]
            if targets:
                by_name.setdefault(wrapper[1], []).append(dict(body=key, externs=targets))
    sdk_callers = {name: [] for name in imports}
    # Exclude Env forwarding implementations that cover the entire
    # catalog. Keep same-name public methods in other implementations.
    groups = {}
    for key, node in (sdk_graph or {}).items():
        parent, _, name = key.rpartition("::")
        if "::env::{impl#" in parent and name in node["direct_host_dependencies"]:
            groups.setdefault(parent, set()).add(name)
    forwarders = sorted(k for k, v in groups.items() if v == set(imports))
    for key, node in (sdk_graph or {}).items():
        if key.rpartition("::")[0] not in forwarders:
            for dep in node["direct_host_dependencies"]:
                sdk_callers[dep].append(key)
    rows = []
    for name in sorted(imports):
        methods = by_name.get(name, [])
        matched = len(methods) == 1 and len(methods[0]["externs"]) == 1 and (
            _EXTERN.fullmatch(methods[0]["externs"][0])[1] == name)
        rows.append(dict(name=name, import_id=imports[name], methods=methods, matched_extern_name=matched,
                         callers=sorted(callers[name]), sdk_callers=sorted(sdk_callers[name]), correspondence="open"))
    return dict(imports=rows, excluded_sdk_forwarders=forwarders, matching_forwarders=sum(r["matched_extern_name"] for r in rows),
                uncatalogued=sorted(set(by_name) - set(imports)),
                sdk_or_environment_uses=sum(bool(r["callers"] or r["sdk_callers"]) for r in rows),
                direct_uses=sum(bool(r["callers"]) for r in rows))


def _sources(root):
    paths = [root / "Cargo.toml", root / "build.rs", root / "env.json", *sorted((root / "src").rglob("*"))]
    return {p.relative_to(root).as_posix(): digest(p) for p in paths if p.is_file()}


def capture(args, rows, host):
    target = "wasm32v1-none"
    config = target + "--default"
    if rows[config]["status"] != "indexed":
        return {"status": "open", "reason": "missing default Wasm configuration"}
    previous = getattr(args, "relink", None)
    root = previous or args.out
    build = (args.existing / "guest" if args.existing else root / "rustdoc" / config).resolve()
    cargo_target = build / "target" if args.existing else (root / "cargo-target").resolve()
    key = args.out / "sdk" / (config + ".json")
    require(digest(key) == rows[config]["sha256"], "changed default SDK capture")
    sdk_report = json.loads(key.read_bytes())
    pins = sdk_report["pins"]
    env = dict(os.environ, RUSTUP_TOOLCHAIN="nightly-2026-11-25", RUSTUP_AUTO_INSTALL="0",
               CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(cargo_target), RUSTC_WRAPPER="")
    for name in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(name, None)

    def run(*cmd):
        return subprocess.check_output(cmd, cwd=build, env=env, text=True, timeout=900)

    info = json.loads((build / "inventory.json").read_bytes())
    require(info["target"] == target and not info["resolved_features"] and not pins["features"]
            and pins["target"] == target and pins["compiler"] == run("rustc", "-Vv").strip()
            and pins["lock_sha256"] == digest(build / "Cargo.lock")
            and info["manifest_sha256"] == digest(build / "Cargo.toml"), "guest configuration changed")
    stellar = run("stellar", "--version").splitlines()[0]
    require(stellar == info["stellar_cli"], "Stellar CLI changed")
    env["STELLAR_CLI_VERSION"] = stellar.split()[1]
    common = ["--offline", "--locked"]
    meta = json.loads(run("cargo", "metadata", *common, "--format-version", "1", "--filter-platform", target))
    imports = {row["name"]: row["import_id"] for row in host["imports"]}
    nodes, packages = {}, {}
    for package in ("soroban-env-guest", "soroban-env-common"):
        crate = package.replace("-", "_")
        pkg, = [p for p in meta["packages"] if p["name"] == package]
        require(pkg["version"] == "30.0.1", "unexpected guest or environment version")
        location = Path(pkg["manifest_path"]).parent
        files = _sources(location)
        text = run("cargo", "rustc", *common, "--target", target, "-p", package, "--lib",
                   "--profile", "check", "-Z", "build-std=core,alloc", "-j", "1", "--", "-Zunpretty=thir-flat")
        require(files == _sources(location) and digest(build / "Cargo.lock") == pins["lock_sha256"],
                "guest input changed")
        graph = sdk._graph(text, location, set(imports), crate)
        nodes.update(graph)
        packages[package] = dict(version=pkg["version"], source_sha256=sdk._pin(files), bodies=len(graph),
                                 thir_sha256=sdk._digest(text.encode()))
    result = edges(nodes, imports, sdk_report["nodes"])
    report = dict(schema="srbl-guest-forwarders-v1", packages=packages, nodes=nodes,
                  source_sdk_pins=pins, correspondence="open", **result,
                  scope="Default Wasm dependencies only. Extern name matching does not check ABI, lowered code, "
                        "or host implementation. Callers need independent reachability and trait proofs.")
    write_json(args.out / "guest.json", report)
    return dict(status="indexed", matching_forwarders=result["matching_forwarders"], direct_uses=result["direct_uses"],
                sdk_or_environment_uses=result["sdk_or_environment_uses"],
                uncatalogued=result["uncatalogued"], packages=packages)
