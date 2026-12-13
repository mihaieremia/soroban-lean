"""Re-extract native IntoVal and TryFromVal from locked SDK sources and replay in Lean."""
import argparse
import copy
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
TARGET = "x86_64-unknown-linux-gnu"
SDK = "soroban-sdk-30.0.0/src/"
COMMON = "soroban-env-common-30.0.1/src/"
FAMILIES = ("u32", "i32", "bool", "unit", "option")
INCLUDE = ("soroban_sdk::env::{impl soroban_sdk::env::IntoVal<_,_> for _}",
           "soroban_sdk::env::{impl soroban_sdk::env::FromVal<_,_> for _}",
           "soroban_sdk::unwrap", "soroban_env_common::error",
           "stellar_xdr::generated::sc_error_type", "stellar_xdr::generated::sc_error_code",
           *(f"soroban_env_common::{k}" for k in ("symbol", "string", "bytes", "val", "num", "option", "convert")))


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


def alias(data):
    """Rename exactly the SDK wrapper in the three name tables to avoid Lean Bool collision."""
    result = copy.deepcopy(data)
    doc = result["translated"]
    path = [{"Ident": [part, 0]} for part in ("soroban_env_common", "val", "Bool")]
    wrapper, = [t for t in doc["type_decls"] if t and t["item_meta"]["name"] == path]
    for key, expected in (("item_names", path), ("short_names", path[-1:])):
        record, = [e for e in doc[key] if e["key"] == {"Type": wrapper["def_id"]}]
        require(record["value"] == expected, "wrong Bool type name")
        record["value"][-1]["Ident"][0] = "SdkBool"
    wrapper["item_meta"]["name"][-1]["Ident"][0] = "SdkBool"
    require(doc["fun_decls"] == data["translated"]["fun_decls"], "function changed")
    return result


def verify_mir(data):
    doc = data["translated"]
    require(doc["options"]["include"] == list(INCLUDE), "different Rust include set")
    require([t["key"] for t in doc["target_information"]] == [TARGET], "different compilation target")
    require(doc["crate_name"] == "val_proofs", "different crate")
    files = {f["id"]: f for f in doc["files"] if f}
    expected = {(SDK + "env.rs", 109, "into_val"), (SDK + "env.rs", 100, "from_val"),
                (SDK + "unwrap.rs", 39, "unwrap_optimized"), (COMMON + "convert.rs", 55, "try_into_val"),
                (COMMON + "option.rs", 9, "try_from_val"), (COMMON + "option.rs", 24, "try_from_val"),
                (COMMON + "error.rs", 149, "from")}
    macros = {(line, macro) for line in range(416, 420) for macro in (67, 73)}
    roots = {f"{kind}_{name}" for name in FAMILIES for kind in ("encode", "decode")}
    for decl in filter(None, doc["fun_decls"]):
        meta = decl["item_meta"]
        name = meta["name"][-1].get("Ident", [""])[0]
        if meta["is_local"]:
            roots.remove(name)
        else:
            span = meta["span"]["Untagged"]
            origin = span["data"]
            file = files[origin["file_id"]]
            source = file["name"].get("Local", "")
            line = origin["beg"]["line"]
            if file["crate_name"] not in ("soroban_env_common", "soroban_sdk"):
                continue
            prefix = SDK if file["crate_name"] == "soroban_sdk" else COMMON
            path = prefix + Path(source).name
            require(source.endswith("/" + path), "unexpected source")
            expected.discard((path, line, name))
            if path == COMMON + "val.rs" and name == "try_from_val":
                macro = span["generated_from_span"]
                require(files[macro["file_id"]]["name"]["Local"].endswith("/" + COMMON + "wrapper_macros.rs"),
                        "unexpected macro origin")
                macros.remove((line, macro["beg"]["line"]))
        require(isinstance(decl["body"], dict) and "Structured" in decl["body"],
                f"opaque production method {name}")
    require(not (roots or expected or macros), "missing production conversion body")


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
            require(result.returncode == 1 and "error:" in output and "SDKVal.packed_u" in output,
                    f"wrong tag control inconclusive, see {log}")
        else:
            require(result.returncode == 0, f"{label} failed, see {log}")
        return output

    verify_inputs()
    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name + "-version", [tool / name, flag]).strip() == locked[name],
                f"unexpected {name} version")
    for src, dst in (("Cargo.toml", "Cargo.toml"), ("sdk.lock", "Cargo.lock"), ("entry.rs", "entry.rs")):
        shutil.copyfile(HERE / src, out / dst)
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", TARGET, "--format-version", "1"]))
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in metadata["packages"]}

    def verify_crates():
        for key, pin in locked["crates"].items():
            package, path = key.split("/", 1)
            require(digest(crates[package] / path) == pin, f"changed production source {key}")

    verify_crates()
    llbc = out / "contract.llbc"
    run("charon", [tool / "charon", "cargo", "--preset=aeneas", "--dest-file", llbc,
                   "--duplicate-defaulted-methods", *(flag for item in INCLUDE for flag in ("--include", item)),
                   "--", "--locked", "--lib"])
    verify_crates()
    data = json.loads(llbc.read_bytes())
    verify_mir(data)
    require(mir_digest(data) == locked["mir"], "translated Charon artifact changed")
    renamed = alias(data)
    require(mir_digest(renamed) == locked["aliased_mir"], "changed Bool rename")
    (out / "aliased.llbc").write_text(json.dumps(renamed))
    run("aeneas", [tool / "aeneas", "-backend", "lean", "-abort-on-error", "-use-lean-modules", "false",
                   "-dest", out, "-subdir", "Val", "-split-files", "aliased.llbc"])
    module = out / "Val"

    def verify_lean():
        actual = {f.name: digest(f) for f in module.glob("*.lean")}
        require(set(actual) == {"Types.lean", "Funs.lean"} and actual == locked["lean"],
                "generated Lean changed or external template present")
        for path in module.glob("*.lean"):
            require(not re.search(r"\b(axiom|sorry|admit)\b", path.read_text()), "unresolved external")

    verify_lean()
    run("model", ["lake", "build", "SorobanLean.SDK.PrimitiveCodecs"], ROOT)

    def compile_stage(directory, negative=False):
        env["LEAN_PATH"] = os.pathsep.join([str(directory), str(ROOT / ".lake/build/lib/lean")])
        for name in ("Types", "Funs"):
            path = directory / "Val" / (name + ".lean")
            run(directory.name + "-" + name, ["lake", "env", "lean", "-R", directory,
                                              "-o", path.with_suffix(".olean"), path], BRIDGE)
        proof = run(directory.name + "-proof", ["lake", "env", "lean", "--root=" + str(HERE),
                    HERE / "Proof.lean"], BRIDGE, negative)
        if not negative:
            require(statements(proof) == locked["statements"], "theorem type changed")
            require("declarations audited" in proof, "missing axiom audit")

    compile_stage(out)
    if controls:
        bad = out / "wrong-tag"
        shutil.copytree(module, bad / "Val", ignore=shutil.ignore_patterns("*.olean"))
        funs = bad / "Val/Funs.lean"
        code = funs.read_text()
        old = "soroban_env_common.val.Tag.U32Val\n  ok v"
        require(code.count(old) == 1, "unexpected tag packing implementation")
        funs.write_text(code.replace(old, old.replace("U32Val", "I32Val")))
        compile_stage(bad, negative=True)

    verify_inputs()
    verify_crates()
    verify_lean()
    report = dict(format="srbl-sdk-val-v1", status="proved_under_extraction_assumptions",
                  pins=locked, target=TARGET, sdk="30.0.0", env_common="30.0.1",
                  families=["u32", "i32", "bool", "()", "Option<u32>"],
                  operations=["IntoVal", "TryFromVal"], external_templates=[],
                  negative_control="rejected" if controls else "not_requested",
                  assumptions=["Rust compiler, Charon and Aeneas native extraction and Result semantics.",
                               "SDK Bool wrapper renamed to SdkBool only in LLBC type name metadata.",
                               "Guest agreement on encoded words uses SRBL GuestAbi and decoded storage codecs."],
                  wasm_correspondence="open", production_import_equivalence="open")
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
