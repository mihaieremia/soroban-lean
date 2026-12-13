"""Rebuild normal-path selection from the pinned callback and getter sources."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from lower import CALLBACK, emit, lower, name, require, walk

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CALLER = HERE.parent / "caller"
BODY = HERE.parent / "body"
DISPATCH = HERE.parent / "dispatch"
INPUTS = [HERE / "Prefix.lean", HERE.parent / "refinement/Simulation.lean",
          HERE / "PathProof.lean", HERE / "Selection.lean", HERE / "lower.py",
          CALLER / "pins.json", BODY / "pins.json", DISPATCH / "pins.json"]
sys.path.insert(0, str(CALLER))
import flow


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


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


def negative_control(data):
    fn, = [f for f in data["fun_decls"] if f and name(f) == CALLBACK
           and isinstance(f["body"], dict) and "Ident" in f["item_meta"]["name"][-1]]
    # Reverse the actual Continue and Break targets of the first budget
    # charge switch. Keep all calls present, so an inventory check cannot
    # detect this mutation on its own.
    switch = next(sw for sw in walk(fn["body"], "Switch")
                  if list(walk(sw["data"]["scrutinee"], "Local")) == [31])
    arms = switch["data"]["branches"]
    arms[0][1], arms[1][1] = arms[1][1], arms[0][1]
    return emit(lower(data)[0])


def check(out, caller):
    pins = read(HERE / "pins.json")
    require(sources() == pins["sources"], "inputs changed")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="2", CARGO_BUILD_JOBS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, expected=0, cwd=ROOT / "aeneas-bridge"):
        log = out / (label + ".log")
        with log.open("w") as stream:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=1800)
        require(result.returncode == expected, f"unexpected exit, see {log}")
        return log.read_text()

    if caller is None:
        caller = out / "caller"
        run("caller", [sys.executable, "-B", CALLER / "check.py", "--out", caller], cwd=ROOT)
    cp, bp, dp = [read(path / "pins.json") for path in (CALLER, BODY, DISPATCH)]
    for directory, status, lock in ((caller, "conditional_segment", cp),
                                    (caller / "body", "proved_under_extraction_assumptions", bp)):
        report = read(directory / "report.json")
        require(report["status"] == status and report["pins"] == lock, "stale dependency")
        require(all(digest(ROOT / path) == h for path, h in lock["sources"].items()), "source changed")
    data = read(caller / "dispatch.llbc")
    require(mir_digest(data) == dp["mir"]["dispatch"], "changed callback")
    translated = data["translated"]
    census = flow.paths(translated)
    (out / "Flow.lean").write_text(flow.generate(census))
    require(digest(out / "Flow.lean") == cp["flow"], "caller projection changed")
    graph, counts = lower(translated)
    require(sum(counts.values()) == sum(census.values()), "normal edge census changed")
    (out / "Projected.lean").write_text(emit(graph))
    require(digest(out / "Projected.lean") == pins["projected"], "dataflow projection changed")
    modules = {"Getter": (caller / "body", bp["generated"]), "GetterProof": (BODY, bp["sources"][
        "experiments/universal/body/GetterProof.lean"]), "Loan": (caller, cp["generated"]),
        "Preserve": (CALLER, cp["sources"]["experiments/universal/caller/Preserve.lean"]),
        "Selection": (HERE, pins["sources"]["experiments/universal/selection/Selection.lean"]),
        "Simulation": (HERE.parent / "refinement", pins["sources"]["experiments/universal/refinement/Simulation.lean"]),
        "Prefix": (HERE, pins["sources"]["experiments/universal/selection/Prefix.lean"]),
        "PathProof": (HERE, pins["sources"]["experiments/universal/selection/PathProof.lean"])}
    for module, (src, h) in modules.items():
        dest = out / (module + ".lean")
        shutil.copyfile(src / dest.name, dest)
        require(digest(dest) == h, "unexpected dependency " + module)
    run("build", ["lake", "build", "SorobanLean.Host.Value", "SorobanLean.ProofAudit"], cwd=ROOT)
    env["LEAN_PATH"] = str(out)

    def lean(src, module, expected=0, prefix=""):
        return run(prefix + module, ["lake", "env", "lean", "--root=" + str(src),
                   "-o", src / (module + ".olean"), src / (module + ".lean")], expected)

    expected = {"GetterProof": bp["statements"], "Preserve": cp["statements"], "PathProof": pins["statements"], "Prefix": pins["prefix"]}
    for module in ["Getter", "GetterProof", "Loan", "Flow", "Preserve", "Selection", "Projected", "PathProof", "Simulation", "Prefix"]:
        log = lean(out, module)
        if module not in ("Flow", "Projected"):
            require("declarations audited" in log, "missing proof audit")
        if module in expected:
            require(statements(log) == expected[module], "theorem drift in " + module)

    control = out / "negative"
    control.mkdir()
    (control / "Projected.lean").write_text(negative_control(translated))
    require(digest(control / "Projected.lean") != pins["projected"], "unchanged branch control")
    shutil.copyfile(out / "PathProof.lean", control / "PathProof.lean")
    env["LEAN_PATH"] = os.pathsep.join(map(str, (control, out)))
    lean(control, "Projected", prefix="negative-")
    failure = lean(control, "PathProof", expected=1, prefix="negative-")
    require("Tactic `rfl` failed" in failure and "Projected.program" in failure, "wrong branch control diagnostic")
    require(sources() == pins["sources"] and digest(out / "Projected.lean") == pins["projected"],
            "evidence changed")
    result = dict(format="srbl-x3-selection-v1", status="conditional_segment", pins=pins,
                  production_import_equivalence="open", import_id="x.3",
                  normal_paths=sum(counts.values()), syntactic_exits=dict(counts),
                  reversed_charge_edges="rejected_by_lean",
                  assumptions=["Trusted Charon, specialized LLBC projection and parent getter and caller assumptions.",
                     "Later guards are arbitrary. A disabled entry trace must succeed. Normal-path branch labels and failure sources only.",
                     "Caller correspondence inherits the nested-lifetime abstraction and arbitrary ledger accessor."],
                  open=["Obtain guard results from the live VM and prove registration, state and charge transitions.",
                        "Full payload/error transport, drop effects, unwinding, rollback and observable state."])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--caller", type=Path)
    args = parser.parse_args()
    print(check(args.out.resolve(), args.caller.resolve() if args.caller else None))
