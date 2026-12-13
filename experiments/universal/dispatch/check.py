"""Re-extract production x.3 registration, callback paths and result conversion."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from project import REGISTRY, TARGET, emit, name, registration, relative_lean, relative_roots, require, traces

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
FILES = ["soroban-env-host-30.0.1/src/vm/func_info.rs", "soroban-env-host-30.0.1/src/vm/dispatch.rs",
         "soroban-env-common-30.0.1/env.json", "soroban-env-common-30.0.1/src/num.rs",
         "soroban-env-common-30.0.1/src/val.rs", "soroban-env-common-30.0.1/src/wrapper_macros.rs",
         "soroban-wasmi-29.0.0/src/value.rs"]
INPUTS = [HOST / "host.lock", HOST / "Cargo.toml", HERE / "host.rs", HERE / "Word.lean",
          HERE / "Order.lean", HERE / "project.py", ROOT / "SorobanLean/Host/Value.lean",
          ROOT / "SorobanLean/ProofAudit.lean", HERE.parent / "BOUNDARY.md"]
INCLUDES = """soroban_env_common::val soroban_env_common::num soroban_wasmi::value::Value
wasmi_core::nan_preserving_float soroban_wasmi::func::funcref::FuncRef soroban_wasmi::externref::ExternRef
soroban_wasmi::func::Func soroban_wasmi::externref::ExternObject wasmi_arena::guarded::GuardedEntity
soroban_wasmi::store::StoreIdx soroban_wasmi::func::FuncIdx soroban_wasmi::externref::ExternObjectIdx
core::num::nonzero::NonZero""".split()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def mir_digest(data):
    translated = data["translated"]
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(translated, options=options))
    return hashlib.sha256(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = hashlib.sha256(row["type"].encode()).hexdigest()
    return result


def code_paths(metadata):
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in metadata["packages"]}
    return {key: crates[key.split("/")[0]] / key.split("/", 1)[1] for key in FILES}


def check_marshal(data):
    pending = {("num.rs", 12, "marshal_from_self"), ("num.rs", 56, "from"),
               ("num.rs", 12, "to_val"), ("val.rs", 443, "marshal_from_self"),
               ("val.rs", 706, "get_payload"), ("val.rs", 556, "from"),
               ("num.rs", 17, "from_u32"), ("num.rs", 12, "from"),
               ("val.rs", 760, "from_major_minor_and_tag"), ("val.rs", 754, "from_body_and_tag")}
    for f in filter(None, data["fun_decls"]):
        meta = f["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        source = data["files"][span["file_id"]]
        path = source["name"]["Local"]
        key = Path(path).name, span["beg"]["line"], name(f).split("::")[-1]
        if key in pending:
            require(not meta["is_local"] and source["crate_name"] == "soroban_env_common"
                    and path.endswith("/soroban-env-common-30.0.1/src/" + key[0])
                    and isinstance(f["body"], dict) and "Structured" in f["body"], "opaque codec")
            pending.remove(key)
    require(not pending, "missing conversion bodies")


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    out.mkdir(parents=True)
    lib = out / "marshal"
    lib.mkdir()
    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2",
               CARGO_TARGET_DIR=str(out / "target"), LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out):
        log = out / (label + ".log")
        with log.open("w") as stream, log.with_suffix(".stderr").open("w") as err:
            diagnostics = err if label == "metadata" else subprocess.STDOUT
            subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=diagnostics,
                           check=True, timeout=1200)
        return log.read_text()

    def mir(label, flags, directory=out):
        path = directory / (label + ".llbc")
        run(label, [tool / "charon", "cargo", "--preset=aeneas", *flags,
                    "--dest-file", path, "--", "--locked", "--lib"], directory)
        data = json.loads(path.read_text())
        require(mir_digest(data) == pins["mir"][label], label + " MIR changed")
        return data

    for name_, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name_ + "-version", [tool / name_, flag]).strip() == pins[name_], "tool version")
    require({str(p.relative_to(ROOT)): digest(p) for p in INPUTS} == pins["sources"], "inputs changed")
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    (out / "host.rs").write_text("extern crate soroban_env_host;\n")
    files = code_paths(json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                  "--filter-platform", "x86_64-unknown-linux-gnu", "--format-version", "1"])))
    require({key: digest(p) for key, p in files.items()} == pins["crates"], "registry sources changed")
    abi = json.loads(files["soroban-env-common-30.0.1/env.json"].read_text())
    fn, = [f for m in abi["modules"] if m["export"] == "x" for f in m["functions"] if f["export"] == "3"]
    require(fn["args"] == [] and fn["return"] == "U32Val" and fn["name"] == "get_ledger_sequence", "ABI")

    registered, slot, count = registration(mir("registration", ["--start-from", REGISTRY, "--include", REGISTRY])["translated"])
    paths, calls = traces(mir("dispatch", ["--start-from", TARGET, "--include", TARGET])["translated"])
    (lib / "Callback.lean").write_text(emit(paths, registered))
    data = mir("relative", ["--no-dedup-serialized-ast", "--duplicate-defaulted-methods", "--start-from",
                            TARGET, "--include", "soroban_env_host::vm::dispatch"])
    relative_roots(data["translated"])
    require(mir_digest(data) == pins["mir"]["rely"], "relative roots changed")
    (out / "rely.llbc").write_text(json.dumps(data))
    run("relative-aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false", "rely.llbc"])
    require(digest(out / "Rely.lean") == pins["relative"], "relative translation changed")
    (lib / "Relative.lean").write_text(relative_lean((out / "Rely.lean").read_text()))

    # Name the same Value type already used transitively by the pinned host.
    (lib / "Cargo.toml").write_text(manifest.replace('sha2 = "=0.10.9"',
        'sha2 = "=0.10.9"\nsoroban-wasmi = { version = "=29.0.0", default-features = false }'))
    (lib / "Cargo.lock").write_text((out / "Cargo.lock").read_text().replace(
        '"sha2",\n "soroban-env-host",\n]', '"sha2",\n "soroban-env-host",\n "soroban-wasmi",\n]'))
    shutil.copyfile(HERE / "host.rs", lib / "host.rs")
    check_marshal(mir("marshal", ["--duplicate-defaulted-methods",
                  *(x for item in INCLUDES for x in ("--include", item))], lib)["translated"])
    run("marshal-aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false", "marshal.llbc"], lib)
    raw = lib / "Raw.lean"
    (lib / "Marshal.lean").rename(raw)
    require(digest(raw) == pins["raw"], "marshal translation changed")
    text = raw.read_text()
    stub = "axiom core.num.niche_types.NonZeroU32Inner : Type"
    require(text.count(stub) == text.count("axiom ") == 1 and "sorry" not in text, "unexpected placeholder")
    (lib / "Marshal.lean").write_text(text.replace(stub,
        "def core.num.niche_types.NonZeroU32Inner := { x : Std.U32 // x.val ≠ 0 }"))
    run("build", ["lake", "build", "SorobanLean.Host.Value", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(lib)
    logs = []
    for module in ["Marshal", "Relative", "Callback", "Order", "Word"]:
        src = HERE if module in ("Order", "Word") else lib
        if src == lib:
            require(digest(src / (module + ".lean")) == pins["generated"][module], "source projection changed")
        logs.append(run(module, ["lake", "env", "lean", "--root=" + str(src),
                        "-o", lib / (module + ".olean"), src / (module + ".lean")], ROOT / "aeneas-bridge"))
    require(statements("\n".join(logs)) == pins["statements"], "theorems changed")
    require({str(p.relative_to(ROOT)): digest(p) for p in INPUTS} == pins["sources"], "inputs changed")
    require({key: digest(p) for key, p in files.items()} == pins["crates"], "registry sources changed")
    result = dict(format="srbl-x3-dispatch-v1", status="component_proved", pins=pins,
                  production_import_equivalence="open", registration=registered, slot=slot, raw_entries=count,
                  normal_paths=len(paths), phase_vectors=len(set(paths)), direct_call_sites=calls,
                  assumptions=["Trusted compiler extraction, Aeneas scalar model and pinned Python projections.",
                     "Structural path analysis ignores unwind edges, drops, assignments and branch feasibility.",
                     "NonZeroU32Inner modeled as a nonzero U32 subtype for unrelated Wasmi reference variants.",
                     "Host, error, trap and residual conversion generalized in the U32 relative return slice."],
                  open=["Callback semantics and control flow refinement including failure and unwinding.",
                        "Registration consumption by linker, charge and state effects, tracing and check_env_arg."])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
