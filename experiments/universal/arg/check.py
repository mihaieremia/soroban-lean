"""Rebuild validation of U32Val via the actual Host default integrity method."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from specialize import default_binding, specialize

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
VERSION = "30.0.1"
INCLUDE = ("soroban_env_common::env::{_}::check_env_arg",
           "soroban_env_common::env::EnvBase::check_val_integrity", "soroban_env_common::num",
           "soroban_env_common::val::{_}::from", "soroban_env_host::host::{_}::check_val_integrity")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def sources():
    files = [HERE / p for p in ("host.rs", "specialize.py", "Validated.lean")]
    files += [HOST / "Cargo.toml", HOST / "host.lock", ROOT / "SorobanLean/ProofAudit.lean"]
    for dependency in ("object-codec", "admission"):
        files += [ROOT / "experiments" / dependency / name for name in ("check.py", "pins.json")]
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


def environment():
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_TARGET_DIR"):
        env.pop(key, None)
    return env


def run(out, env, label, args, cwd=None, expected=0):
    log = out / (label + ".log")
    with log.open("w") as stream:
        r = subprocess.run(args, cwd=cwd or out, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           timeout=1800)
    require(r.returncode == expected, f"unexpected status, see {log}")
    return log.read_text()


def lean(out, env, name, src):
    return run(out, env, name, ["lake", "env", "lean", "--root=" + str(src),
               "-o", out / (name + ".olean"), src / (name + ".lean")], ROOT / "aeneas-bridge")


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(sources() == pins["sources"], "inputs changed")
    out.mkdir(parents=True)
    env = environment()
    tool = Path(env["AENEAS_HOME"]).resolve()
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    shutil.copyfile(HERE / "host.rs", out / "host.rs")
    raw = out / "arg.llbc"
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = [pool.submit(run, out, env, name, [sys.executable, "-B",
                ROOT / "experiments" / name / "check.py", "--out", out / name])
                for name in ("admission", "object-codec")]
        run(out, env, "charon", [tool / "charon", "cargo", "--preset=aeneas",
            "--duplicate-defaulted-methods", *(item for name in INCLUDE for item in ("--include", name)),
            "--dest-file", raw, "--", "--locked", "--lib"])
        data = json.loads(raw.read_text())
        require(mir(data) == pins["mir"], "MIR changed")
        default_binding(data)
        run(out, env, "aeneas", [tool / "aeneas", "-backend", "lean",
                                 "-use-lean-modules", "false", "arg.llbc"])
        text = (out / "Arg.lean").read_text()
        require(sha(text.encode()) == pins["raw"], "raw translation changed")
        generated = specialize(text)
        require(sha(generated.encode()) == pins["generated"], "specialization changed")
        (out / "Specialized.lean").write_text(generated)
        for job in jobs:
            require(job.result().strip() == "proved_under_extraction_assumptions", "dependency failed")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, out / "admission" / VERSION,
                                                out / "object-codec" / VERSION]))
    lean(out, env, "Specialized", out)
    log = lean(out, env, "Validated", HERE)
    require(statements(log) == pins["statements"], "theorems changed")
    require(sources() == pins["sources"], "inputs changed during proof")
    report = dict(format="srbl-x3-validation-v1", status="component_proved",
                  pins=pins, production_import_equivalence="open",
                  assumptions=["Trusted extraction, scalar semantics and specialization.",
                               "Admission uses an exhaustive native tag table.",
                               "Pure returned word only. Host effects require separate refinement."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
