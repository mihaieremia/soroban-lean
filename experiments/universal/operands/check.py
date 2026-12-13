"""Recompile the pinned x.3 callback operand graph and its independent normal form."""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from compile import render
from lower import CALLBACK, name, require, walk

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SELECTION = HERE.parent / "selection"
CALLER = HERE.parent / "caller"
DISPATCH = HERE.parent / "dispatch"
BODY = HERE.parent / "body"
MODULES = ("Operands", "Normal", "OperandProof")
INPUTS = [HERE / (k + ".lean") for k in MODULES] + [HERE / "compile.py", SELECTION / "lower.py",
    *(p / "pins.json" for p in (BODY, CALLER, SELECTION, DISPATCH))]


def read(path):
    return json.loads(path.read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    return {str(p.relative_to(ROOT)): digest(p) for p in INPUTS}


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


def callback(data):
    fn, = [f for f in data["fun_decls"] if f and name(f) == CALLBACK
           and isinstance(f["body"], dict) and "Ident" in f["item_meta"]["name"][-1]]
    return fn["body"]


def changed_operand(data):
    changed = deepcopy(data)
    # A same-type mutation. Instead of passing the checker result to the
    # marshaller, pass its earlier, unvalidated input from local 69.
    found = 0
    for call in walk(callback(changed), "Call"):
        if call["dest"]["kind"].get("Local") == 81:
            place = call["call"]["args"][0]["Move"]["kind"]
            require(place == {"Local": 82}, "unexpected marshal source")
            place["Local"] = 69
            found += 1
    require(found, "no marshal operand changed")
    return render(changed)


def reversed_switch(data):
    changed = deepcopy(data)
    # Keep the right result and arguments, but reverse the exit tracing gate's
    # true and false edges in one copy of the callback tail.
    sw = next(sw for sw in walk(callback(changed), "Switch")
              if list(walk(sw["data"]["scrutinee"], "Local")) == [46])
    arm, = sw["data"]["branches"]
    arm[1], sw["data"]["fallback"] = sw["data"]["fallback"], arm[1]
    return render(changed)


def check(out, selection, caller):
    pins = read(HERE / "pins.json")
    require(sources() == pins["sources"], "inputs changed")
    sp, cp, bp, dp = [read(p / "pins.json") for p in (SELECTION, CALLER, BODY, DISPATCH)]
    for src, lock in ((selection, sp), (caller, cp)):
        rpt = read(src / "report.json")
        require(rpt["status"] == "conditional_segment" and rpt["pins"] == lock, "stale dependency")
    data = read(caller / "dispatch.llbc")
    require(mir_digest(data) == dp["mir"]["dispatch"], "wrong callback")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, expected=0, cwd=ROOT / "aeneas-bridge"):
        log = out / (label + ".log")
        with log.open("w") as stream:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=1200)
        require(result.returncode == expected, f"unexpected exit, see {log}")
        return log.read_text()

    def lean(src, module, expected=0, prefix=""):
        return run(prefix + module, ["lake", "env", "lean", "--root=" + str(src),
                   "-o", src / (module + ".olean"), src / (module + ".lean")], expected)

    expected = {"GetterProof": bp["statements"], "Preserve": cp["statements"],
                "PathProof": sp["statements"], "OperandProof": pins["statements"]}
    deps = {"Getter": bp["generated"], "GetterProof": bp["sources"]["experiments/universal/body/GetterProof.lean"],
            "Loan": cp["generated"], "Flow": cp["flow"],
            "Preserve": cp["sources"]["experiments/universal/caller/Preserve.lean"],
            "Selection": sp["sources"]["experiments/universal/selection/Selection.lean"],
            "Projected": sp["projected"], "PathProof": sp["sources"]["experiments/universal/selection/PathProof.lean"]}
    for m, h in deps.items():
        dest = out / (m + ".lean")
        shutil.copyfile(selection / dest.name, dest)
        require(digest(dest) == h, "unexpected dependency " + m)
    for m in MODULES:
        shutil.copyfile(HERE / (m + ".lean"), out / (m + ".lean"))
    source = render(data["translated"])
    (out / "Generated.lean").write_text(source)
    require(digest(out / "Generated.lean") == pins["generated"], "operand projection changed")
    run("build", ["lake", "build", "SorobanLean.Host.Value", "SorobanLean.ProofAudit"], cwd=ROOT)
    env["LEAN_PATH"] = str(out)
    for m in [*deps, "Operands", "Normal", "Generated", "OperandProof"]:
        log = lean(out, m)
        if m not in ("Flow", "Projected"):
            require("declarations audited" in log, "missing proof audit")
        if m in expected:
            require(statements(log) == expected[m], "theorem drift in " + m)

    for label, fn in (("operand", changed_operand), ("reversal", reversed_switch)):
        control = out / label
        control.mkdir()
        variant = fn(data["translated"])
        require(variant != source, "unchanged mutation")
        (control / "Generated.lean").write_text(variant)
        env["LEAN_PATH"] = os.pathsep.join(map(str, (control, out)))
        if label == "operand":
            lean(control, "Generated", prefix=label + "-")
            shutil.copyfile(out / "OperandProof.lean", control / "OperandProof.lean")
            log = lean(control, "OperandProof", 1, prefix=label + "-")
            require("unsolved goals" in log and "result_eq" in log, "wrong operand control failure")
        else:
            log = lean(control, "Generated", 1, prefix=label + "-")
            require("type mismatch" in log.lower() and "Execution" in log, "wrong switch control failure")
    require(sources() == pins["sources"] and digest(out / "Generated.lean") == pins["generated"],
            "evidence changed")
    report = dict(format="srbl-x3-operands-v1", status="conditional_segment", pins=pins,
                  production_import_equivalence="open", import_id="x.3",
                  controls=dict(marshal_operand="rejected_by_result_eq", tracing_edge_reversal="rejected_by_index"),
                  assumptions=["Trusted compiler, Charon, specialized LLBC translation and parent proof assumptions.",
                    "Typed operations are parameters. Every guard is selected from their actual results.",
                    "The projection represents normal edges, caller writeback and explicit state threading."],
                  open=["Discharge typed operation semantics against production state and prove compiler correspondence.",
                        "Full cleanup, drop effects, unwinding, rollback, representation and metering correspondence."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--selection", type=Path, required=True)
    parser.add_argument("--caller", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.out.resolve(), args.selection.resolve(), args.caller.resolve()))
