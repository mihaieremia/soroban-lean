"""Replay the combined x.3 theorem without reusing generated object files."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from schedule.check import require, sha, sources, statements

FINAL = ("Delivery", "LiveSchedule", "Installed", "Runtime", "Linked", "Observed")


def modules(bundle):
    for name in sources(Path(), Path()):
        yield name, (bundle / "schedule" / (name + ".lean")).read_bytes()
    for name in ("Flow", "Loan", "Preserve"):
        directory = HERE.parent / "caller" if name == "Preserve" else bundle / "caller"
        code = (directory / (name + ".lean")).read_text()
        code = code.replace("srbl_host30", "srbl_Body").replace("import GetterProof", "import LocalGetterProof")
        yield name, re.sub(r"\b(ScErrorType|ScErrorCode)\b", r"Loan\1", code).encode()
    for name in ("TrapModel", "TrapFlow", "TrapProof", "LiveHeap", "LiveFlow", "LiveProof"):
        directory = HERE.parent / ("trap" if name.startswith("Trap") else "writeback")
        if name == "TrapFlow":
            directory = bundle / "trap"
        if name == "LiveFlow":
            directory = bundle / "writeback/lean"
        yield name, (directory / (name + ".lean")).read_bytes()
    for name in ("StoreAdapters", "StoreCore", "Caller", "Projection", "HostMethods", "Alignment", "Defaults"):
        directory = bundle / "store/lean" if name in ("StoreCore", "HostMethods") else HERE.parent / "store"
        code = (directory / (name + ".lean")).read_text()
        yield name, re.sub(r"\b(ScErrorType|ScErrorCode)\b", r"Meter\1", code).encode()
    for name in ("DisabledPath", "Conversion"):
        directory = bundle / "disabled/lean" if name == "DisabledPath" else HERE.parent / "disabled"
        code = (directory / (name + ".lean")).read_text()
        code = re.sub(r"\b(ScErrorType|ScErrorCode)\b", r"Meter\1", code)
        yield name, re.sub(r"\bTag\b", "DisabledTag", code).encode()
    for name in ("Selection", "Projected", "PathProof", "Prefix"):
        code = (bundle / "selection" / (name + ".lean")).read_text()
        yield name, code.replace("srbl_host30", "srbl_Body").encode()
    for name in FINAL:
        yield name, (HERE / (name + ".lean")).read_bytes()


def check(bundle, out):
    pins = json.loads((HERE / "pins.json").read_text())
    for key in ("schedule", "caller", "trap", "writeback", "store", "disabled", "selection"):
        report = json.loads((bundle / key / "report.json").read_text())
        require(report["pins"] == json.loads((HERE.parent / key / "pins.json").read_text())
                and report["production_import_equivalence"] == "open", "stale " + key)
    files = dict(modules(bundle))
    require({k: sha(v) for k, v in files.items()} == pins["modules"], "module drift")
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
    lean = ["lake", "env", "lean", "--root=" + str(out)]
    logs = []
    for name, code in files.items():
        src = out / (name + ".lean")
        src.write_bytes(code)
        log = invoke(name, [*lean, "-o", out / (name + ".olean"), src], ROOT / "aeneas-bridge")
        if name in FINAL:
            logs.append(log)
    require(statements("\n".join(logs)) == pins["statements"], "statement drift")
    code = files["LiveSchedule"]
    bad = code.replace(b".DispatchHostFunction", b".WasmInsnExec", 1)
    require(code != bad, "missing mutation")
    (out / "Changed.lean").write_bytes(bad)
    log = invoke("negative", [*lean, out / "Changed.lean"], ROOT / "aeneas-bridge", 1)
    require("unsolved goals" in log and "dispatch" in log, "wrong control rejection")
    shared = code.replace(b"BudgetWriteback.project h p, f, disabled",
        b"(if let .replenish := _phase then Budget.mk (h p).value (decide (LedgerBorrow.available (h p).flag)) else BudgetWriteback.project h p), f, disabled", 1)
    require(shared != code, "missing refill mutation")
    (out / "Shared.lean").write_bytes(shared)
    log = invoke("negative-refill", [*lean, out / "Shared.lean"], ROOT / "aeneas-bridge", 1)
    require("unsolved goals" in log and "LiveSchedule.shared_refuses_refill" in log,
            "shared refill control did not reach the regression theorem")
    report = dict(format="srbl-x3-delivery-v1", status="conditional_composition",
                  production_import_equivalence="open", pins=pins,
                  assumptions=["Extraction and representation assumptions of each input component.",
                               "The caller counter and metering flag match the projection.",
                               "The caller is present. The host error payload has the specified dynamic type.",
                               "Reports, trace sites, charge errors, escalation and cleanup commute with projection."],
                  open=["Concrete host and store representation", "dispatch execution and callback binding",
                        "diagnostic effects and final rollback"])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.bundle.resolve(), args.out.resolve()))
