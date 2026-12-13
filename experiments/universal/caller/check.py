"""Rebuild x.3 caller construction, getter preservation and successful lookup."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from flow import abstract, borrow_chain, generate, paths, require
from parameters import abstract_loan

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BODY = HERE.parent / "body"
DISPATCH = HERE.parent / "dispatch" / "pins.json"
TARGET = "soroban_env_host::vm::dispatch::get_ledger_sequence"
INPUTS = [HERE / p for p in ("caller.rs", "Preserve.lean", "parameters.py", "flow.py")]
INPUTS += [BODY / p for p in ("check.py", "parameters.py", "pins.json")]
INPUTS += [DISPATCH, HERE.parent / "BOUNDARY.md"]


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


def sources():
    return {str(p.relative_to(ROOT)): digest(p) for p in INPUTS}


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(sources() == pins["sources"], "inputs changed")
    out.mkdir(parents=True)
    body = out / "body"
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2",
               CARGO_TARGET_DIR=str(body / "target"))
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out):
        log = out / (label + ".log")
        with log.open("w") as stream:
            subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           check=True, timeout=1800)
        return log.read_text()

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    run("getter", [sys.executable, "-B", BODY / "check.py", "--out", body])
    report = json.loads((body / "report.json").read_text())
    require(report["status"] == "proved_under_extraction_assumptions" and
            report["pins"] == json.loads((BODY / "pins.json").read_text()), "getter replay")
    for filename in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(body / filename, out / filename)
    (out / "host.rs").write_text("extern crate soroban_env_host;\n")

    def extract(label, flags):
        path = out / (label + ".llbc")
        run(label, [tool / "charon", "cargo", "--preset=aeneas", *flags, "--dest-file", path,
                    "--", "--locked", "--lib"])
        return json.loads(path.read_text())

    original = extract("dispatch", ["--start-from", TARGET, "--include", TARGET])
    require(mir_digest(original) == json.loads(DISPATCH.read_text())["mir"]["dispatch"], "dispatch MIR")
    census = paths(original["translated"])
    (out / "Flow.lean").write_text(generate(census))
    require(digest(out / "Flow.lean") == pins["flow"], "caller local traces changed")

    shutil.copyfile(HERE / "caller.rs", out / "host.rs")
    loan = extract("caller", ["--no-dedup-serialized-ast", "--include", "soroban_env_common::vmcaller_env"])
    require(mir_digest(loan) == pins["caller"], "original caller MIR changed")
    chain = borrow_chain(loan["translated"])
    abstract(loan["translated"])
    require(mir_digest(loan) == pins["loan"], "token abstraction changed")
    (out / "loan.llbc").write_text(json.dumps(loan))
    run("aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false", "loan.llbc"])
    raw = out / "Raw.lean"
    (out / "Loan.lean").rename(raw)
    require(digest(raw) == pins["raw"], "raw translation changed")
    (out / "Loan.lean").write_text(abstract_loan(raw.read_text()))
    require(digest(out / "Loan.lean") == pins["generated"], "parameterization changed")
    env["LEAN_PATH"] = os.pathsep.join(map(str, (out, body)))
    for module, src in (("Flow", out), ("Loan", out), ("Preserve", HERE)):
        log = run(module, ["lake", "env", "lean", "--root=" + str(src),
                           "-o", out / (module + ".olean"), src / (module + ".lean")], ROOT / "aeneas-bridge")
        if module != "Flow":
            require("declarations audited" in log, "missing axiom audit")
    require(statements(log) == pins["statements"], "theorems changed")
    require(sources() == pins["sources"] and digest(out / "Loan.lean") == pins["generated"]
            and digest(out / "Flow.lean") == pins["flow"], "evidence changed")
    result = dict(format="srbl-x3-caller-v1", status="conditional_segment", pins=pins,
                  production_import_equivalence="open", import_id="x.3",
                  normal_paths=sum(census.values()), lookup_paths=sum(n for p, n in census.items() if "lookup" in p),
                  caller_local_traces=[dict(path=list(p), count=n) for p, n in census.items()],
                  original_mutable_place_chain=chain,
                  assumptions=["Trusted Charon, Aeneas, primitive semantics and LLBC projections.",
                     "Two nested lifetime summaries are modeled as shared to treat caller internals as opaque.",
                     "The returned mutable payload and writeback remain explicit. No contents of Caller are inspected.",
                     "Ledger access and error factory are parameters. Path projection ignores unwind and unrelated state."],
                  open=["Compiler correspondence of the inner lifetime abstraction and full callback semantics.",
                        "Effects of traces, fuel, diagnostics, mutation of resources referenced by the caller and rollback."])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
