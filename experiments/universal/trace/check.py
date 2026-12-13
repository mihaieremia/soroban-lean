"""Re-extract the x.3 trace decision and replay both control-flow lemmas."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from lower import project, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"


def sha(b):
    return hashlib.sha256(b).hexdigest()


def sources():
    files = [HERE / p for p in ("host.rs", "lower.py", "Gate.lean", "TraceFlow.lean")]
    files += [HOST / "Cargo.toml", HOST / "host.lock", ROOT / "SorobanLean/ProofAudit.lean"]
    return {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in files}


def mir(data):
    t = data["translated"]
    opts = dict(t["options"])
    del opts["dest_dir"], opts["dest_file"]
    return sha(json.dumps(dict(data, translated=dict(t, options=opts)),
                          sort_keys=True, separators=(",", ":")).encode())


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = sha(row["type"].encode())
    return result


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(sources() == pins["sources"], "inputs changed")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2",
               CARGO_TARGET_DIR=str(out / "target"), LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out, expected=0):
        log = out / (label + ".log")
        with log.open("w") as stream:
            r = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                               timeout=1200)
        require(r.returncode == expected, f"unexpected status, see {log}")
        return log.read_text()

    tool = Path(env["AENEAS_HOME"]).resolve() / "charon"
    require(run("version", [tool, "version"]).strip() == pins["charon"], "tool changed")
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    shutil.copyfile(HERE / "host.rs", out / "host.rs")
    raw = out / "trace.llbc"
    run("charon", [tool, "cargo", "--preset=aeneas",
                   "--include", "soroban_env_host::host::{_}::tracing_enabled",
                   "--include", "soroban_env_host::host::{_}::try_borrow_trace_hook",
                   "--dest-file", raw, "--", "--locked", "--lib"])
    data = json.loads(raw.read_text())
    require(mir(data) == pins["mir"], "MIR changed")
    generated = project(data)
    require(sha(generated.encode()) == pins["generated"], "control flow changed")
    (out / "ExtractedTrace.lean").write_text(generated)
    run("build", ["lake", "build", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(out)
    for name in ("TraceFlow", "ExtractedTrace", "Gate"):
        src = out if name == "ExtractedTrace" else HERE
        log = run(name, ["lake", "env", "lean", "--root=" + str(src),
                         "-o", out / (name + ".olean"), src / (name + ".lean")], ROOT)
    require(statements(log) == pins["statements"], "theorems changed")
    # Replace the disabled predicate and ensure the same decision theorem fails.
    modified = generated.replace(".branch .disabled", ".branch .hookOk", 1)
    require(modified != generated, "missing mutation site")
    (out / "Changed.lean").write_text(modified.replace("def extracted", "def changed") +
        (HERE / "Gate.lean").read_text().split("import ExtractedTrace", 1)[1].replace(
            "extracted", "changed"))
    rejected = run("negative", ["lake", "env", "lean", "--root=" + str(out),
                                out / "Changed.lean"], ROOT, 1)
    require("Tactic `rfl` failed" in rejected, "unexpected negative control")
    require(sources() == pins["sources"], "inputs changed during proof")
    report = dict(format="srbl-x3-trace-v1", status="conditional_normal_flow",
                  pins=pins, production_import_equivalence="open",
                  assumptions=["Trusted Charon and specialized projection of the pinned MIR.",
                               "No unwinding. Borrow outcomes and drop effects are parameters.",
                               "External hook and lifecycle invocation are parameters."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
