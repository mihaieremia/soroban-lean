"""Recompile the projected body composition from pinned Lean sources."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from check import HERE, ROOT, TARGET, digest, read, require, statements

DEPENDENCIES = {
    "body": ("srbl-x3-body-v1", "proved_under_extraction_assumptions", "Getter"),
    "state": ("srbl-ledger-borrow-v1", "conditional", "BorrowFlow"),
    "refinement": ("srbl-callback-composition-v1", "conditional_composition", "Sequence"),
}
MODULES = ("Simulation", "Sequence", "LedgerBorrow", "BorrowFlow", "BorrowProof",
           "Getter", "GetterProof", "BodyBridge")


def inputs(paths, pins):
    result = {"BodyBridge": (HERE / "BodyBridge.lean", pins["source"])}
    for name, (fmt, status, module) in DEPENDENCIES.items():
        src = HERE.parent / name
        source_pins = src / "pins.json"
        require(digest(source_pins) == pins["dependencies"][name], f"{name} pin set changed")
        expected = read(source_pins)
        report = read(paths[name] / "report.json")
        require(report["format"] == fmt and report["status"] == status and report["pins"] == expected
                and report["production_import_equivalence"] == "open", f"stale {name} prerequisite")
        for path, sha in expected["sources"].items():
            file = ROOT / path
            require(digest(file) == sha, f"source changed: {path}")
            if file.parent == src and file.suffix == ".lean":
                result[file.stem] = (file, sha)
        result[module] = (paths[name] / (module + ".lean"), expected["generated"])
    require(result.keys() == set(MODULES), "incomplete module set")
    return result


def check(out, paths):
    pins = read(HERE / "bridge_pins.json")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)

    def run(label, args, cwd=ROOT):
        log = out / (label + ".log")
        with log.open("w") as stream:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=1200)
        require(result.returncode == 0, f"{label} failed, see {log}")
        return log.read_text()

    for name in DEPENDENCIES:
        if name not in paths:
            paths[name] = out / name
            run(name, [sys.executable, "-B", HERE.parent / name / "check.py", "--out", paths[name]])
    # Supplied prerequisite directories cannot inject oleans or additional modules.
    modules = inputs(paths, pins)
    for name, (src, sha) in modules.items():
        dst = out / (name + ".lean")
        shutil.copyfile(src, dst)
        require(digest(dst) == sha, f"unexpected {name} source")
    run("build", ["lake", "build", "SorobanLean.ProofAudit", "SorobanLean.Host.Value",
                  "SorobanLean.Host.LedgerContext"])
    env["LEAN_PATH"] = str(out)
    logs = []
    for name in MODULES:
        logs.append(run(name, ["lake", "env", "lean", "--root=" + str(out),
                               "-o", out / (name + ".olean"), out / (name + ".lean")], ROOT / "aeneas-bridge"))
    expected = {}
    for name in DEPENDENCIES:
        expected.update(read(HERE.parent / name / "pins.json")["statements"])
    require(statements("\n".join(logs[:-1])) == expected, "prerequisite theorem drift")
    require(statements(logs[-1]) == pins["statements"] and "declarations audited" in logs[-1],
            "body composition theorems changed")
    for name, (src, sha) in inputs(paths, pins).items():
        require(digest(src) == sha == digest(out / (name + ".lean")), f"changed {name} source")
    report = dict(format="srbl-x3-body-composition-v1", status="conditional_composition",
                  pins=pins, import_id=TARGET, production_import_equivalence="open",
                  assumptions=["Trusts the extraction and source assumptions of body, state and refinement.",
                               "The accessor is instantiated with the separate borrow schedule.",
                               "Diagnostic report correspondence is a hypothesis, including its state effects.",
                               "Callback dispatch, metering and full representation remain open."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    for component in DEPENDENCIES:
        parser.add_argument("--" + component, type=Path)
    args = parser.parse_args()
    print(check(args.out.resolve(), {k: v.resolve() for k in DEPENDENCIES if (v := getattr(args, k))}))
