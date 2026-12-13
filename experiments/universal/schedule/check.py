"""Recompile the pinned charge/fuel and result simulations together."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
METER = HERE.parent / "meter"
FLOW = METER / "flow"
ORDER = """Admission Fields Error Symbol Format Check Object ObjectProof Specialized Validated
LedgerBorrow BorrowFlow BorrowProof LocalGetter LocalGetterProof LocalMarshal LocalRelative
LocalWord Joint Simulation Sequence General FailureFacts BodyBridge Joined ReturnBridge TraceFlow
ExtractedTrace Gate TraceBridge""".split()


def sources(composition, flow):
    meter = flow / "lean"
    return {
        **{n: composition / (n + ".lean") for n in ORDER},
        **{n: meter / (n + ".lean") for n in ("Meter/TypesExternal", "Meter/Types",
                                             "Meter/FunsExternal", "Meter/Funs")},
        "FuelCounter": ROOT / "experiments/ledger-reference/FuelCounter.lean",
        **{n: METER / (n + ".lean") for n in ("ProofFuel", "ProofCharge", "ProofBoundary", "ProofTracker")},
        "Adapters": FLOW / "Adapters.lean",
        "DefaultMethods": meter / "DefaultMethods.lean",
        **{n: FLOW / (n + ".lean") for n in ("Access", "Transfer", "Aligned")},
        "MeterBridge": HERE / "MeterBridge.lean",
    }


def scoped(name, text):
    if name in ORDER or name == "MeterBridge":
        return text
    # The discriminant elaborator generates instances at the root namespace.
    return re.sub(r"\b(ScErrorType|ScErrorCode)\b", r"Meter\1", text)


def sha(b):
    return sha256(b).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = sha(row["type"].encode())
    return result


def check(out, composition, flow):
    pins = json.loads((HERE / "pins.json").read_text())
    for directory, lock in ((composition, HERE.parent / "arg/compose_pins.json"),
                            (flow, FLOW / "pins.json")):
        report = json.loads((directory / "report.json").read_text())
        require(report["pins"] == json.loads(lock.read_text())
                and report["production_import_equivalence"] == "open", "stale dependency")
    (out / "Meter").mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="2", CARGO_NET_OFFLINE="true")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)

    def invoke(label, args, cwd, expected=0):
        log = out / (label + ".log")
        with log.open("w") as stream:
            r = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                               timeout=900)
        require(r.returncode == expected, f"unexpected status, see {log}")
        return log.read_text()

    invoke("base", ["lake", "build", "SorobanLean.Host.LedgerContext", "SorobanLean.Host.Meter",
                    "SorobanLean.Host.GuestAbi", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(out)
    files = sources(composition, flow)
    require(set(files) == set(pins["inputs"]), "missing input")
    for name, path in files.items():
        raw = path.read_bytes()
        require(sha(raw) == pins["inputs"][name], f"input drift in {name}")
        code = scoped(name, raw.decode())
        require(sha(code.encode()) == pins["modules"][name], f"unexpected rewrite of {name}")
        src = out / (name + ".lean")
        src.write_text(code)
        log = invoke(name, ["lake", "env", "lean", "--root=" + str(out), "-o",
                      out / (name + ".olean"), src], ROOT / "aeneas-bridge")
    require(statements(log) == pins["statements"], "statement drift")
    bad = code.replace("rawUpdate i.budget .DispatchHostFunction", "rawUpdate i.budget .WasmInsnExec")
    require(code != bad, "mutation missing")
    (out / "Changed.lean").write_text(bad)
    log = invoke("negative", ["lake", "env", "lean", "--root=" + str(out),
                 out / "Changed.lean"], ROOT / "aeneas-bridge", 1)
    require("Tactic `rfl` failed" in log and "Metered.extracted" in log, "wrong control rejection")
    report = dict(format="srbl-x3-metered-schedule-v1", status="conditional_composition",
                  production_import_equivalence="open", pins=pins,
                  assumptions=["All extraction assumptions of the meter, flow and result components.",
                               "Shared mutation is a witness. Loading and committing live data require simulation."],
                  open=["Host representation and callback binding", "trace effects and diagnostics",
                        "meter access and error conversion", "escalation", "caller access", "cleanup"])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("composition", "flow", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    print(check(**{k: v.resolve() for k, v in vars(parser.parse_args()).items()}))
