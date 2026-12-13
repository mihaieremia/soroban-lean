"""Re-extract generic SDK 30 Map operations and check their boundary proofs offline."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGE = ROOT / "aeneas-bridge"
FIXTURE = HERE.parent / "strict"
sys.path.insert(0, str(ROOT / "cli"))
from srbl_core.execution import binaries, digest, require, write_json
from srbl_core.lean import statement_hashes

TARGETS = {"native": "x86_64-unknown-linux-gnu", "wasm": "wasm32v1-none"}
OPAQUE = "soroban_sdk::unwrap::{soroban_sdk::unwrap::UnwrapOptimized}::unwrap_optimized"
METHODS = {"env": 296, "get": 360, "try_get": 371, "call_once": 377, "set": 416}
BINDINGS = {
    "soroban_env_common.val.Val": "SorobanLean.Host.RuntimeVal",
    "soroban_env_common.val.MapObject": "SorobanLean.Host.CollectionAbi.Entries",
    "soroban_env_common.val.Bool": "_root_.Bool",
    "soroban_sdk.env.Env": "MapBoundary",
}


def check_body(path, wasm):
    data = json.loads(path.read_bytes())
    mir = data["translated"]
    require([item["key"] for item in mir["target_information"]] == [TARGETS["wasm" if wasm else "native"]],
            "unexpected compiler target")
    require(not data["has_errors"], "Charon reported extraction errors")
    files = {f["id"]: f for f in mir["files"] if f}
    expected = dict(METHODS, unwrap_infallible=69)
    if not wasm:
        expected["unwrap_optimized"] = 39
    bodies = {}
    local = []
    for decl in filter(None, mir["fun_decls"]):
        meta = decl["item_meta"]
        name = meta["name"][-1].get("Ident", [""])[0]
        if not isinstance(decl["body"], dict) or "Structured" not in decl["body"]:
            continue
        if meta["is_local"]:
            local.append(name)
        elif name in expected:
            span = meta["span"]["Untagged"]["data"]
            file = files[span["file_id"]]
            source = "map.rs" if name in METHODS else "unwrap.rs"
            require(file["crate_name"] == "soroban_sdk" and
                    file["name"]["Local"].endswith("/soroban-sdk-30.0.0/src/" + source)
                    and name not in bodies, f"unexpected body for {name}")
            bodies[name] = span["beg"]["line"]
    require(bodies == expected and sorted(local) == ["checked", "read", "write"],
            f"missing SDK method or wrapper {bodies} {local}")
    require(mir["options"]["opaque"] == ([OPAQUE] if wasm else []), "changed opaque boundary")
    del mir["options"]["dest_dir"], mir["options"]["dest_file"]
    return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def bind(module, wasm):
    unused = []

    def external(match):
        name = match[1]
        if name not in BINDINGS:
            unused.append(name)
        return "abbrev " + name + " := " + BINDINGS.get(name, "Unit")

    template = (module / "TypesExternal_Template.lean").read_text()
    types = re.sub(r"^axiom (\S+) : Type$", external, template.replace("import Aeneas", ""), flags=re.M)
    require("axiom" not in types, "unresolved external type")
    (module / "TypesExternal.lean").write_text((HERE / "Boundary.lean.in").read_text() + types)
    calls = (HERE / "Calls.lean.in").read_text()
    if wasm:
        calls += (HERE / "WasmUnwrap.lean.in").read_text()
    (module / "FunsExternal.lean").write_text(calls)
    return sorted(unused)


def rejected_control(output, code, target):
    claim = {"native-negative": "set_exact", "wasm-negative": "try_get_exact"}[target]
    return (code == 1 and f"MapRefinement.{claim} depends on unsupported axioms [sorryAx]" in output
            and any(reason in output for reason in ("unsolved goals", "Tactic `rfl` failed", "Type mismatch")))


def check(out, target=None, controls=False):
    locked = json.loads((HERE / "pins.json").read_text())
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="1", LEAN_NUM_THREADS="1",
               CARGO_TARGET_DIR=str(target or (out / "target")), GIT_ALLOW_PROTOCOL="file")
    for flag in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                 "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_TARGET"):
        env.pop(flag, None)

    def verify_sources():
        for name, pin in locked["sources"].items():
            require(digest(ROOT / name) == pin, f"changed source {name}")

    def run(cwd, label, args, negative=False):
        log = cwd / (label + ".log")
        with log.open("w") as stream, log.with_suffix(".stderr").open("w") as stderr:
            result = subprocess.run(args, cwd=BRIDGE if label.startswith("lean-") else cwd,
                                    env=env, stdout=stream, stderr=stderr, timeout=900)
        if negative:
            require(rejected_control(log.read_text(), result.returncode, cwd.name),
                    f"inconclusive control {log}")
        else:
            require(result.returncode == 0, f"{label} failed, see {log} and {log.with_suffix('.stderr')}")
        return log

    verify_sources()
    charon, aeneas = binaries()
    for name, tool, flag in [("charon", charon, "version"), ("aeneas", aeneas, "-version")]:
        require(run(out, name, [tool, flag]).read_text().strip() == locked[name], f"unexpected {name}")
    stellar = run(out, "stellar", ["stellar", "--version"]).read_text().split()
    require(stellar[:2] == ["stellar", "30.0.1"], "expected stellar 30.0.1")
    env["STELLAR_CLI_VERSION"] = stellar[1]
    with (out / "model.log").open("w") as stream:
        subprocess.run(["lake", "build", "SorobanLean.SDK.MapOperations"], cwd=ROOT, env=env,
                       stdout=stream, stderr=subprocess.STDOUT, timeout=900, check=True)

    def replay(directory, negative=False):
        env["LEAN_PATH"] = os.pathsep.join([str(directory), str(ROOT / ".lake/build/lib/lean")])
        for name in ("TypesExternal", "Types", "FunsExternal", "Funs"):
            path = directory / "GuestMap" / (name + ".lean")
            run(directory, "lean-" + name, ["lake", "env", "lean", "-R", directory,
                                            "-o", path.with_suffix(".olean"), path])
        log = run(directory, "lean-proof", ["lake", "env", "lean", "--root=" + str(HERE),
                                             HERE / "Proof.lean"], negative)
        if not negative:
            require(statement_hashes(log, locked["statements"]) == locked["statements"],
                    "theorem inventory or statement changed")
            require("declarations audited" in log.read_text(), "missing axiom audit")
        env.pop("LEAN_PATH")

    targets = {}
    for kind, triple in TARGETS.items():
        wasm = kind == "wasm"
        directory = out / kind
        (directory / "src").mkdir(parents=True)
        for src, dst in [("Contract.toml", "Cargo.toml"), ("contract.lock", "Cargo.lock")]:
            text = (FIXTURE / src).read_text().replace("strict-registry", "map-extraction")
            if wasm:
                text = text.replace('"cdylib", ', '')
            (directory / dst).write_text(text)
        shutil.copyfile(HERE / "entry.rs", directory / "src/lib.rs")
        meta = run(directory, "metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", triple, "--format-version", "1"])
        crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
                  for p in json.loads(meta.read_bytes())["packages"]}

        def verify_crates():
            for source, pin in locked["crates"].items():
                crate, file = source.split("/", 1)
                require(digest(crates[crate] / file) == pin, f"changed production source {source}")

        verify_crates()
        llbc = directory / "contract.llbc"
        run(directory, "charon", [charon, "cargo", "--preset=aeneas", "--dest-file", llbc,
                                  "--include", "soroban_sdk::map", "--include", "soroban_sdk::unwrap",
                                  *(["--opaque", OPAQUE] if wasm else []), "--", "--locked",
                                  *(["--target", triple] if wasm else []), "--lib"])
        require(check_body(llbc, wasm) == locked[kind]["mir"], f"changed {kind} compiler output")
        run(directory, "aeneas", [aeneas, "-backend", "lean", "-abort-on-error", "-use-lean-modules",
                                  "false", "-dest", directory, "-subdir", "GuestMap", "-split-files",
                                  "contract.llbc"])
        module = directory / "GuestMap"
        unused = bind(module, wasm)

        def verify_modules():
            require({p.name: digest(p) for p in module.glob("*.lean")} == locked[kind]["lean"],
                    f"changed {kind} Lean extraction or bindings")

        verify_modules()
        replay(directory)
        if controls:
            bad = out / (kind + "-negative")
            shutil.copytree(module, bad / "GuestMap", ignore=shutil.ignore_patterns("*.olean"))
            binding = bad / "GuestMap/FunsExternal.lean"
            old, new = (("env.put m k v", "env.put m v k") if not wasm
                        else (".ok (.Ok found)", ".ok (.Ok (!found))"))
            text = binding.read_text()
            require(text.count(old) == 1, "unexpected control input")
            binding.write_text(text.replace(old, new))
            replay(bad, negative=True)
        verify_modules()
        verify_crates()
        targets[kind] = dict(target=triple, sdk_methods=METHODS, unit_bindings=unused,
                             modeled_helpers=[OPAQUE] if wasm else [],
                             negative_control="rejected" if controls else "not_requested")
    verify_sources()
    report = dict(format="srbl-sdk-map-v1", status="proved_under_extraction_assumptions",
                  sdk="30.0.0", pins=locked, targets=targets,
                  assumptions=["Rust compiler, Charon and Aeneas semantics for the pinned SDK bodies.",
                               "Decoded immutable map objects, Val and Bool. No guest handle or metering proof.",
                               "Host calls are arbitrary pure callbacks with failures projected to Aeneas errors.",
                               "Typed specialization uses supplied total codecs and decoded CollectionAbi methods.",
                               "Wasm unwrap_optimized is modeled as success or panic on conversion failure."],
                  sdk_conversion_correspondence="open", compiled_wasm_correspondence="open",
                  production_import_equivalence="open")
    write_json(out / "report.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cargo-target", type=Path, help="trusted local Cargo build cache")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    print(check(args.out.resolve(), args.cargo_target.resolve() if args.cargo_target else None,
                args.controls)["status"])
