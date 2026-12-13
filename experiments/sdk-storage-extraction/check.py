"""Re-extract exact Soroban SDK storage bodies and replay their Lean dispatch laws offline."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGE = ROOT / "aeneas-bridge"
FIXTURE = HERE.parent / "strict"
INCLUDE = ("soroban_sdk::storage", "soroban_env_common::storage_type::StorageType", "soroban_sdk::unwrap")
METHODS = {196: "Storage.set", 352: "Persistent.set", 474: "Temporary.set",
           563: "Instance.set", 69: "unwrap_infallible"}
ORACLE = "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever.put_contract_data"
TYPES = {
    "soroban_env_common.val.Val": "SorobanLean.Host.RuntimeVal",
    "soroban_sdk.env.Env": ("SorobanLean.Host.RuntimeVal → SorobanLean.Host.RuntimeVal → "
                            "SorobanLean.Host.Storage.Durability → Result Unit"),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    return sha(path.read_bytes())


def mir_digest(data):
    options = dict(data["translated"]["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(data["translated"], options=options))
    return sha(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode())


def verify_mir(data):
    translated = data["translated"]
    require(translated["options"]["include"] == list(INCLUDE), "changed Charon include set")
    files = {f["id"]: f for f in translated["files"] if f}
    found, calls = {}, []
    for decl in filter(None, translated["fun_decls"]):
        meta = decl["item_meta"]
        name = meta["name"][-1].get("Ident", [""])[0]
        if meta["is_local"]:
            if isinstance(decl["body"], dict):
                calls.append(name)
            continue
        if name not in ("set", "unwrap_infallible"):
            continue
        span = meta["span"]["Untagged"]["data"]
        source = files[span["file_id"]]
        line = span["beg"]["line"]
        filename = "storage.rs" if name == "set" else "unwrap.rs"
        require(source["crate_name"] == "soroban_sdk" and
                source["name"]["Local"].endswith("/soroban-sdk-30.0.0/src/" + filename) and
                span["beg"]["col"] == 4 and line in METHODS and line not in found and
                METHODS[line].split(".")[-1] == name, f"unexpected SDK declaration {name}")
        require(isinstance(decl["body"], dict) and "Structured" in decl["body"],
                f"opaque SDK body at {filename}:{line}")
        found[line] = METHODS[line]
    require(found == METHODS, "missing production SDK body")
    require(sorted(calls) == ["instance_set", "persistent_set", "temporary_set"],
            "unexpected local implementation")


def externals(templates):
    """Supply models only through Aeneas's two external binding templates."""
    types = (templates / "TypesExternal_Template.lean").read_text()
    functions = (templates / "FunsExternal_Template.lean").read_text()
    require(re.findall(r"^axiom (\S+)", functions, re.M) == [ORACLE], "unexpected external function")
    oracle = (HERE / "put.lean.in").read_text()
    signature = functions.split("axiom " + ORACLE)[1].strip()
    require("def " + ORACLE + "\n  " + signature in oracle, "changed external function type")
    unused = []

    def external(match):
        name = match[1]
        if name not in TYPES:
            unused.append(name)
        return "abbrev " + name + " := " + TYPES.get(name, "Unit")

    source = re.sub(r"^axiom (\S+) : Type$", external, types, flags=re.M)
    require("axiom " not in source, "unresolved external type")
    (templates / "TypesExternal.lean").write_text("import SorobanLean.SDK.TypedStorage\n" + source)
    (templates / "FunsExternal.lean").write_text("import Storage.Types\nopen Aeneas Aeneas.Std strict_registry\n" + oracle)
    return sorted(unused)


def statements(log):
    names = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            item = json.loads(line.split(" ", 1)[1])
            require(item["name"] not in names, "duplicate theorem type")
            names[item["name"]] = sha(item["type"].encode())
    return names


def check(out, target=None, controls=False):
    locked = json.loads((HERE / "pins.json").read_text())
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="1", LEAN_NUM_THREADS="1",
               CARGO_TARGET_DIR=str(target or (out / "target")), GIT_ALLOW_PROTOCOL="file")
    for flag in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                 "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(flag, None)

    def verify_inputs():
        for name, pin in locked["sources"].items():
            require(digest(ROOT / name) == pin, f"changed input {name}")

    def run(label, args, cwd=out, negative=False):
        log = out / (label + ".log")
        with log.open("w") as stream, log.with_suffix(".stderr").open("w") as diagnostics:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, timeout=900,
                                    stderr=diagnostics if label == "metadata" else subprocess.STDOUT)
        output = log.read_text()
        if negative:
            require(result.returncode == 1 and "type mismatch" in output.lower() and
                    "SdkSetter.dispatch_all" in output, f"wrong durability control inconclusive, see {log}")
        else:
            require(result.returncode == 0, f"{label} failed, see {log}")
        return output

    verify_inputs()
    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name + "-version", [tool / name, flag]).strip() == locked[name],
                f"unexpected {name} version")
    (out / "src").mkdir()
    shutil.copyfile(FIXTURE / "Contract.toml", out / "Cargo.toml")
    shutil.copyfile(FIXTURE / "contract.lock", out / "Cargo.lock")
    shutil.copyfile(HERE / "entry.rs", out / "src/lib.rs")
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", "x86_64-unknown-linux-gnu",
                                          "--format-version", "1"]))
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in metadata["packages"]}

    def verify_crates():
        for key, pin in locked["crates"].items():
            package, path = key.split("/", 1)
            require(digest(crates[package] / path) == pin, f"changed production source {key}")

    verify_crates()
    llbc = out / "contract.llbc"
    run("charon", [tool / "charon", "cargo", "--preset=aeneas", "--dest-file", llbc,
                   *(flag for item in INCLUDE for flag in ("--include", item)), "--", "--locked", "--lib"])
    verify_crates()
    data = json.loads(llbc.read_bytes())
    verify_mir(data)
    require(mir_digest(data) == locked["mir"], "translated Charon artifact changed")
    run("aeneas", [tool / "aeneas", "-backend", "lean", "-abort-on-error", "-use-lean-modules", "false",
                   "-dest", out, "-subdir", "Storage", "-split-files", "contract.llbc"])
    module = out / "Storage"
    unused = externals(module)

    def verify_lean():
        actual = {f.name: digest(f) for f in module.glob("*.lean")}
        require(actual == locked["lean"], "generated Lean or external bindings changed")

    verify_lean()
    run("model", ["lake", "build", "SorobanLean.SDK.TypedStorage", "SorobanLean.ProofAudit"], ROOT)

    def compile_stage(directory, negative=False):
        env["LEAN_PATH"] = os.pathsep.join([str(directory), str(ROOT / ".lake/build/lib/lean")])
        for name in ("TypesExternal", "Types", "FunsExternal", "Funs"):
            path = directory / "Storage" / (name + ".lean")
            run(directory.name + "-" + name, ["lake", "env", "lean", "-R", directory,
                                              "-o", path.with_suffix(".olean"), path], BRIDGE)
        proof = run(directory.name + "-proof", ["lake", "env", "lean", "--root=" + str(HERE),
                    HERE / "Setter.lean"], BRIDGE, negative)
        if not negative:
            require(statements(proof) == locked["statements"], "theorem type changed")
            require("declarations audited" in proof, "missing axiom audit")

    compile_stage(out)
    if controls:
        bad = out / "wrong-durability"
        shutil.copytree(module, bad / "Storage", ignore=shutil.ignore_patterns("*.olean"))
        external = bad / "Storage/FunsExternal.lean"
        code = external.read_text()
        require(code.count(".Persistent => .persistent") == 1, "unexpected durability map")
        external.write_text(code.replace(".Persistent => .persistent", ".Persistent => .temporary"))
        compile_stage(bad, negative=True)

    verify_inputs()
    verify_crates()
    verify_lean()
    report = dict(format="srbl-sdk-setter-v1", status="proved_under_extraction_assumptions",
                  pins=locked, target="x86_64-unknown-linux-gnu", sdk="30.0.0",
                  methods={name: line for line, name in METHODS.items()},
                  boundary=ORACLE, unit_type_bindings=unused,
                  negative_control="rejected" if controls else "not_requested",
                  assumptions=["Rust compiler, Charon and Aeneas native extraction and Result semantics.",
                               "Decoded Val and arbitrary Env callback at put_contract_data.",
                               "Typed ledger observations use supplied codecs and one modeled transaction.",
                               "Only the disposition of conversion calls is proved for arbitrary IntoVal dictionaries."],
                  sdk_conversion_correspondence="open", wasm_correspondence="open",
                  production_import_equivalence="open")
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cargo-target", type=Path, help="reuse a trusted local Cargo build directory")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    print(check(args.out.resolve(), args.cargo_target.resolve() if args.cargo_target else None,
                args.controls)["status"])
