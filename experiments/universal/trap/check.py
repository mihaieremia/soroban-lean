"""Fresh offline Wasmi conversion and post-Func::call host MIR replay."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from project import generate, meter, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
INCLUDES = ("core::any::_::is", "core::any::_::type_id", "alloc::boxed::convert::_::downcast",
            "alloc::boxed::convert::_::downcast_unchecked", "core::option::_::and_then",
            "core::option::_::map", "core::result::_::ok", "soroban_wasmi::error::_::from")
TAGS = ("soroban_wasmi::engine::_::host", "soroban_wasmi::engine::_::into_trap")


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()


def sources():
    files = [HERE / name for name in ("host.rs", "capture.sh", "probe.rs", "project.py",
                                      "TrapModel.lean", "TrapProof.lean")]
    files += [HOST / "host.lock", HOST / "Cargo.toml", HERE.parent / "BOUNDARY.md"]
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}


def mir_digest(data):
    translated = data["translated"]
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(translated, options=options))
    return sha(json.dumps(normalized, sort_keys=True, separators=(",", ":")))


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = sha(row["type"])
    return result


def features(log):
    nodes = json.loads(log)["resolve"]["nodes"]
    return {n["id"]: sorted(n["features"]) for n in nodes if n["id"].startswith("registry+")}


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(sources() == pins["sources"], "inputs changed")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2",
               CARGO_TARGET_DIR=str(out / "target"), LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out, extra=None):
        log = out / (label + ".log")
        with log.open("w") as stream, (out / (label + ".stderr")).open("w") as errors:
            subprocess.run(args, cwd=cwd, env={**env, **(extra or {})}, stdout=stream,
                           stderr=errors, check=True, timeout=1800)
        return log.read_text()

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve() / "charon"
    require(run("charon", [tool, "version"]).strip() == pins["charon"], "Charon changed")
    require(run("rustc", ["rustc", "-Vv"]).strip() == pins["rustc"], "rustc changed")
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\nname = "srbl_trap"\npath = "host.rs"')
    lock = (HOST / "host.lock").read_text()
    shutil.copyfile(HERE / "host.rs", out / "host.rs")
    (out / "Cargo.toml").write_text(manifest)
    (out / "Cargo.lock").write_text(lock)
    metadata = ["cargo", "metadata", "--locked", "--offline", "--format-version", "1",
                "--filter-platform", "x86_64-unknown-linux-gnu"]
    baseline = features(run("original", metadata))
    # Add a direct edge to the same locked Wasmi crate, with no change to feature resolution.
    manifest = manifest.replace('sha2 =', 'soroban-wasmi = "=29.0.0"\nsha2 =')
    start = lock.index('name = "srbl-host30"')
    lock = lock[:start] + lock[start:].replace(' "soroban-env-host",',
                                               ' "soroban-env-host",\n "soroban-wasmi",', 1)
    (out / "Cargo.toml").write_text(manifest)
    (out / "Cargo.lock").write_text(lock)
    require(features(run("actual", metadata)) == baseline and
            sha(json.dumps(baseline, sort_keys=True)) == pins["features"], "feature drift")
    compiler = out / "production.mir"
    run("capture", ["cargo", "build", "--locked", "--offline", "--lib"],
        extra={"RUSTC_WRAPPER": str(HERE / "capture.sh"), "MIR_PATH": str(compiler)})
    caller = meter(compiler.read_text())
    (out / "meter.mir").write_text(caller)
    require(sha(caller) == pins["caller"], "compiled caller changed")
    raw = out / "trap.llbc"
    run("extract", [tool, "cargo", "--preset=aeneas",
                    "--include", "wasmi_core::trap", "--include", "wasmi_core::host_error",
                    "--include", "downcast_rs", "--opaque", "soroban_env_host::host::error::HostError",
                    *(x for n in INCLUDES for x in ("--include", n)), "--start-from", "crate",
                    *(x for flag in ("--start-from", "--include") for n in TAGS for x in (flag, n)),
                    "--dest-file", raw, "--", "--locked", "--lib"])
    data = json.loads(raw.read_text())
    require(mir_digest(data) == pins["mir"], "Wasmi LLBC changed")
    generated = out / "TrapFlow.lean"
    generated.write_text(generate(data, caller))
    require(sha(generated.read_text()) == pins["generated"], "projection changed")
    shutil.copyfile(HERE / "probe.rs", out / "probe.rs")
    (out / "Cargo.toml").write_text(manifest + '\n[[bin]]\nname = "probe"\npath = "probe.rs"\n')
    observed = run("native", ["cargo", "run", "--offline", "--locked", "--quiet", "--bin", "probe"])
    require(observed.strip() == "host payloads 105, distinct non-host-error cases 4", "probe changed")
    run("build", ["lake", "build", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(out)
    for name in ("TrapModel", "TrapFlow", "TrapProof"):
        src = out if name == "TrapFlow" else HERE
        log = run(name, ["lake", "env", "lean", "--root=" + str(src),
                         "-o", out / (name + ".olean"), src / (name + ".lean")], ROOT / "aeneas-bridge")
    require(statements(log) == pins["statements"], "theorems changed")
    require(sha(generated.read_text()) == pins["generated"] and sources() == pins["sources"],
            "inputs changed")
    report = dict(format="srbl-x3-trap-v1", status="conditional", pins=pins,
                  production_import_equivalence="open", native=observed.strip(),
                  assumptions=["Trusted pinned Charon, rustc MIR and normal-flow projection.",
                               "TypeId equality reflects concrete type identity. Box operations and dynamic dispatch preserve values.",
                               "Assumes successful allocation, valid Rust values and normal returns without unwinding.",
                               "Engine routing to selected tag, caller settlement and diagnostic effects remain adapters."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
