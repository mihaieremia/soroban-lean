"""Measure fuel boundaries on a disposable observer build and compare the unmodified runner."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from check import HERE, ROOT, digest, require, runner
import tracker
import fuel_cost


def build(evidence, out):
    out.mkdir(parents=True)
    metadata = evidence / "budget/metadata.log"
    tracker.verify_vm_sources(metadata)
    host = tracker.source_root(metadata).parent
    work = out / "observer"
    runner(work)
    copy = work / "host"
    shutil.copytree(host, copy)
    config = work / "Cargo.toml"
    config.write_text(config.read_text() + '\n[patch.crates-io]\nsoroban-env-host = {path = "host"}\n')
    lock = work / "Cargo.lock"
    old = '''name = "soroban-env-host"
version = "30.0.1"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "e361f8e5c2fab8dd3a9e268330fbf1056555ee2df9016def15f69ef0089aebf9"
'''
    require(lock.read_text().count(old) == 1, "changed host lock")
    lock.write_text(lock.read_text().replace(old, old.split("source")[0]))
    path = copy / "src/vm/fuel_refillable.rs"
    text = path.read_text()
    for phase, marker in [("supply", "self.add_fuel(fuel)"), ("return", "self.reset_fuel()")]:
        marker += "\n    }"
        require(text.count(marker) == 1, "fuel hook changed")
        text = text.replace(marker, '''{
            let b = host.as_budget();
            eprintln!("SRBL_PHASE {} {} {} {} {} {} {}", "PHASE", fuel, b.get_cpu_insns_consumed()?,
                b.get_mem_bytes_net()?, b.get_mem_bytes_consumed()?,
                b.get_cpu_insns_remaining()?, b.get_mem_bytes_remaining()?);
        }
        '''.replace('"PHASE"', f'"{phase}"') + marker)
    path.write_text(text)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="4")
    for key in ("CARGO_TARGET_DIR", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
        env.pop(key, None)
    with (out / "build.log").open("w") as log:
        subprocess.run(["cargo", "build", "--locked", "--offline"], cwd=work, env=env, check=True,
                       stdout=log, stderr=subprocess.STDOUT, timeout=600)
    return work


def measure(evidence, work):
    execution = evidence / "ledger/execution"
    wasm = execution / "guest/wasm/inventory.wasm"
    baseline = json.loads((execution / "report.json").read_text())
    require(digest(wasm) == baseline["wasm_sha256"] == json.loads(
        (evidence / "report.json").read_text())["wasm_sha256"], "different compiled guest")
    require(digest(work / "main.rs") == digest(execution / "host/main.rs"), "different harness")
    traces = []
    for row in baseline["observations"]:
        args = [wasm, str(row["sequence"]), str(row["ttl"])]
        def run(root):
            return subprocess.run([root / "target/debug/srbl-host30", *args], check=True,
                                  capture_output=True, text=True, timeout=30)
        plain, observed = run(execution / "host"), run(work)
        require(plain.stdout == observed.stdout and plain.stdout.split() == [
            "30.0.1", "30", digest(wasm), *args[1:], row["xdr"], str(row["cpu"]), str(row["memory"])],
            "observer differs from original host")
        steps = []
        for line in observed.stderr.splitlines():
            tag, phase, *values = line.split()
            require(tag == "SRBL_PHASE" and len(values) == 6, "bad observation")
            steps.append(dict(phase=phase, **dict(zip(
                ("fuel", "cpu", "net", "peak", "cpu_left", "mem_left"), map(int, values)))))
        require([s["phase"] for s in steps] == ["supply", "return"] * 3, "unexpected call boundaries")
        traces.append(dict(**row, steps=steps))
    require(len(traces) == 12, "incomplete runtime checks")
    return traces


def replay(evidence, out, traces):
    prediction = fuel_cost.predict(evidence / "budget/metadata.log",
                                   evidence / "ledger/execution/guest/wasm/inventory.wasm")
    statements = set()
    for row in traces:
        steps = row["steps"]
        require([s["fuel"] for s in steps[1::2]] == prediction["fuel"], "fuel boundary drift")
        start = steps[0]
        matrix = [[s[k] for k in ("fuel", "cpu", "net", "peak", "cpu_left", "mem_left")] for s in steps]
        require(all(type(x) is int and 0 <= x < 2**64 for values in matrix for x in values),
                "invalid observation")
        statements.add(f'LedgerSnapshots.predicted {start["cpu"]} {start["net"]} {start["peak"]} = '
                       f'some {matrix}')
    require(statements, "empty traces")
    source = out / "Replay.lean"
    source.write_text("import Snapshots\nset_option maxRecDepth 8192\n" +
                      "".join(f"theorem observation_{i} : {s} := by rfl\n" for i, s in enumerate(sorted(statements))) +
                      "#assert_module_standard_axioms\n")
    env = dict(os.environ, LEAN_NUM_THREADS="3")
    paths = [out, evidence, evidence / "ledger", evidence / "ledger/extraction",
             evidence / "abi/30.0.1", evidence / "budget/lean"]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    for src in (HERE / "Snapshots.lean", source):
        with (out / (src.stem + ".log")).open("w") as log:
            subprocess.run(["lake", "--dir", ROOT / "aeneas-bridge", "env", "lean",
                            "--root=" + str(src.parent), "-o", out / (src.stem + ".olean"), src],
                           cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=300)
    return dict(status="observed_and_replayed", production_import_equivalence="open",
                prediction=prediction, observations=len(traces), distinct_budget_traces=len(statements),
                observer_sha256=digest(out / "observer/host/src/vm/fuel_refillable.rs"),
                reference_report_sha256=digest(evidence / "report.json"),
                replay_sha256=digest(source), model_sha256=digest(HERE / "Snapshots.lean"),
                observations_sha256=digest(out / "observations.json"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    evidence, out = args.evidence.resolve(), args.out.resolve()
    data = measure(evidence, build(evidence, out))
    (out / "observations.json").write_text(json.dumps(data, indent=2) + "\n")
    report = replay(evidence, out, data)
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["status"])
