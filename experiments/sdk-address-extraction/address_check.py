"""Re-extract the Rust Address conversion paths for wasm32v1-none and replay the proof."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
VAL = HERE.parent / "sdk-val-extraction"
sys.path.insert(0, str(VAL))
from check import ROOT, BRIDGE, alias, digest, mir_digest, require, statements

TARGET = "wasm32v1-none"
INCLUDE = ("soroban_sdk::env::Env", "soroban_sdk::env::{core::clone::Clone}",
           "soroban_env_guest::guest", "soroban_env_common::error",
           "stellar_xdr::generated::sc_error_type", "stellar_xdr::generated::sc_error_code",
           "soroban_sdk::address", "soroban_sdk::unwrap",
           *(f"soroban_env_common::{k}" for k in ("convert", "val", "object", "address",
                                                 "num", "bytes", "string", "symbol")))
SDK = "soroban-sdk-30.0.0/src/"
COMMON = "soroban-env-common-30.0.1/src/"
GUEST = "soroban-env-guest-30.0.1/src/"


def verify(doc):
    data = doc["translated"]
    require([t["key"] for t in data["target_information"]] == [TARGET], "different target")
    require(data["options"]["include"] == list(INCLUDE), "different dependency extraction")
    files = {f["id"]: f["name"]["Local"] for f in data["files"] if f}
    expected = {(SDK+"address.rs", n, "try_from_val") for n in (106, 114, 124)}
    expected.update({("entry.rs", 3, "encode"), ("entry.rs", 4, "decode"),
                     (SDK+"address.rs", 353, "unchecked_new"), (SDK+"address.rs", 366, "to_val"),
                     (SDK+"env.rs", 205, "clone"), (GUEST+"guest.rs", 27, "clone"),
                     (SDK+"unwrap.rs", 69, "unwrap_infallible"), (COMMON+"convert.rs", 55, "try_into_val"),
                     (COMMON+"val.rs", 721, "get_tag_u8"), (COMMON+"val.rs", 747, "has_tag")})
    macros = {"try_from_val": 67, "try_from": 49, "is_val_type": 10, "try_convert": 8,
              "unchecked_from_val": 14, "to_val": 147}
    for row in filter(None, data["fun_decls"]):
        if not isinstance(row["body"], dict) or "Structured" not in row["body"]:
            continue
        meta = row["item_meta"]
        name = meta["name"][-1].get("Ident", [""])[0]
        span = meta["span"]["Untagged"]
        file = files[span["data"]["file_id"]]
        line = span["data"]["beg"]["line"]
        for key in list(expected):
            if key[1:] == (line, name) and (file == key[0] or file.endswith("/" + key[0])):
                expected.remove(key)
        if file.endswith("/" + COMMON+"val.rs") and line == 347 and name in macros:
            origin = span["generated_from_span"]
            require(files[origin["file_id"]].endswith("/"+COMMON+"wrapper_macros.rs")
                    and origin["beg"]["line"] == macros.pop(name), "changed address wrapper macro")
    require(not expected and not macros, f"missing address bodies {expected} {macros}")


def bind_unused(module):
    # Keep every unused dictionary method opaque to Lean's reduction. Nothing
    # here gives a semantic specification or a certificate for any host import.
    data = (module / "FunsExternal_Template.lean").read_text()
    names = re.findall(r"^axiom\s+(\S+)\s*:", data, re.M)
    require(len(names) == len(set(names)) == 221 and all(
        n == "Never.Insts.CoreFmtDebug.fmt" or n.startswith("soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnv")
        for n in names), "unexpected external")
    text, count = re.subn(r"^axiom (.+?)\n\n|^axiom\n(.*?)\n\n",
                          lambda m: "opaque " + (m[1] or m[2]) + " := by intros; exact .fail .panic\n\n",
                          data + "\n\n", flags=re.M | re.S)
    require(count == len(names), "unbound externals")
    (module / "FunsExternal.lean").write_text(text)
    return count


def check(out, target=None):
    pins = json.loads((HERE / "pins.json").read_bytes())
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2",
               CARGO_TARGET_DIR=str(target or (out / "target")), GIT_ALLOW_PROTOCOL="file")
    for flag in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                 "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(flag, None)

    def run(label, args, cwd=out, negative=False):
        log = out / (label + ".log")
        with log.open("w") as stream, log.with_suffix(".stderr").open("w") as err:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, timeout=900,
                                    stderr=err if label == "metadata" else subprocess.STDOUT)
        output = log.read_text()
        if negative:
            require(result.returncode == 1 and "AddressProof.object_exact depends on unsupported axioms" in output
                    and "unsolved goals" in output, f"wrong tag control inconclusive: {log}")
        else:
            require(result.returncode == 0, f"{label} failed, see {log}")
        return output

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name, [tool / name, flag]).strip() == pins[name], f"changed {name}")
    env["STELLAR_CLI_VERSION"] = run("stellar", ["stellar", "--version"]).split()[1]
    shutil.copyfile(VAL / "Cargo.toml", out / "Cargo.toml")
    shutil.copyfile(VAL / "sdk.lock", out / "Cargo.lock")
    shutil.copyfile(HERE / "entry.rs", out / "entry.rs")
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", TARGET, "--format-version", "1"]))
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in metadata["packages"]}

    def inputs():
        for path, pin in pins["sources"].items():
            require(digest(ROOT / path) == pin, "changed input " + path)
        for key, pin in pins["crates"].items():
            package, path = key.split("/", 1)
            require(digest(crates[package] / path) == pin, "changed production source " + key)

    inputs()
    llbc = out / "contract.llbc"
    run("extract", [tool / "charon", "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
                    "--dest-file", llbc, *(flag for item in INCLUDE for flag in ("--include", item)),
                    "--", "--locked", "--target", TARGET, "--lib"])
    raw = json.loads(llbc.read_bytes())
    verify(raw)
    renamed = alias(raw)
    require(mir_digest(raw) == pins["mir"] and mir_digest(renamed) == pins["aliased_mir"], "changed MIR")
    (out / "renamed.llbc").write_text(json.dumps(renamed))
    run("translate", [tool / "aeneas", "-backend", "lean", "-abort-on-error", "-use-lean-modules",
                      "false", "-dest", out, "-subdir", "Addr", "-split-files", "renamed.llbc"])
    module = out / "Addr"
    unused = bind_unused(module)

    def modules():
        require({p.name: digest(p) for p in module.glob("*.lean")} == pins["lean"], "changed Lean extraction")
        for name in ("Types", "FunsExternal", "Funs"):
            require(not re.search(r"\b(axiom|sorry|admit)\b", (module / (name+".lean")).read_text()),
                    "unresolved external")

    modules()
    run("model", ["lake", "build", "SorobanLean.SDK.ObjectFrame"], ROOT)

    def compile_stage(directory, negative=False):
        env["LEAN_PATH"] = os.pathsep.join([str(directory), str(ROOT / ".lake/build/lib/lean")])
        for name in ("Types", "FunsExternal", "Funs"):
            path = directory / "Addr" / (name + ".lean")
            run(directory.name + "-" + name, ["lake", "env", "lean", "-R", directory,
                                              "-o", path.with_suffix(".olean"), path], BRIDGE)
        proof = run(directory.name + "-proof", ["lake", "env", "lean", "--root=" + str(HERE),
                    HERE / "AddressProof.lean"], BRIDGE, negative)
        if not negative:
            require(statements(proof) == pins["statements"] and "declarations audited" in proof,
                    "changed statement or missing audit")

    compile_stage(out)
    bad = out / "wrong-tag"
    shutil.copytree(module, bad / "Addr", ignore=shutil.ignore_patterns("*.olean"))
    path = bad / "Addr/Funs.lean"
    source = path.read_text()
    old = "Val.has_tag v soroban_env_common.val.Tag.AddressObject"
    require(source.count(old) == 1, "changed tag test")
    path.write_text(source.replace(old, old.replace("Tag.AddressObject", "Tag.MapObject")))
    compile_stage(bad, True)
    inputs()
    modules()
    report = dict(format="srbl-sdk-address-v1", sdk="30.0.0", target=TARGET, pins=pins,
                  status="proved_under_extraction_assumptions", opaque_unused=unused,
                  negative_control="rejected", production_import_equivalence="open", compiled_wasm="open",
                  assumptions=["Rust compiler, Charon and Aeneas Wasm-target extraction and scalar semantics.",
                               "The SDK Bool type has a metadata alias. Unused dictionary functions remain opaque.",
                               "GuestAbi frame model with representable table sizes. Host budget and memory remain open."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cargo-target", type=Path)
    args = parser.parse_args()
    print(check(args.out.resolve(), args.cargo_target.resolve() if args.cargo_target else None)["status"])
