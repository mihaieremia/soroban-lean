"""Compose the x.3 schedule, projected getter and pure error augmentation."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import bridge
from check import HERE, ROOT, TARGET, digest, read, require, statements

MODULES = (*bridge.MODULES, "General", "FailureFacts", "Joined")


def rename_tag(text):
    # Aeneas's discriminant generator creates a root instDiscriminantTagU8
    # for both copies of this type. Only rename fully qualified Lean names.
    result, count = re.subn(r"\bsoroban_env_common\.val\.Tag\b",
                            "soroban_env_common.val.FailureTag", text)
    require(count == 39, "unexpected enum declaration or uses")
    return result


def inputs(body, failure):
    paths = {m: body / (m + ".lean") for m in bridge.MODULES}
    paths["General"] = failure / "General.lean"
    paths["FailureFacts"] = HERE.parent / "failure/FailureFacts.lean"
    paths["Joined"] = HERE / "Joined.lean"
    return paths


def check(out, body, failure):
    pins = read(HERE / "joined_pins.json")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)

    def run(label, args, cwd=ROOT, timeout=300):
        log = out / (label + ".log")
        with log.open("w") as stream:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=timeout)
        require(result.returncode == 0, f"{label} failed, see {log}")
        return log.read_text()

    if not body:
        body = out / "bridge"
        run("bridge", [sys.executable, "-B", HERE / "bridge.py", "--out", body], timeout=3600)
    if not failure:
        failure = out / "failure"
        run("failure", [sys.executable, "-B", HERE.parent / "failure/check.py", "--out", failure],
            timeout=1800)
    for folder, lock, fmt, status in (
        (body, HERE / "bridge_pins.json", "srbl-x3-body-composition-v1", "conditional_composition"),
        (failure, HERE.parent / "failure/pins.json", "srbl-x3-failure-v1", "conditional"),
    ):
        report = read(folder / "report.json")
        require(digest(lock) == pins["dependencies"][fmt] and report["pins"] == read(lock)
                and report["format"] == fmt and report["status"] == status
                and report["production_import_equivalence"] == "open", "stale dependency")
    paths = inputs(body, failure)
    require({k: digest(v) for k, v in paths.items()} == pins["sources"], "component sources changed")
    for name in MODULES:
        content = paths[name].read_text()
        if name == "General":
            content = rename_tag(content)
        (out / (name + ".lean")).write_text(content)
    expected = dict(pins["sources"], General=pins["renamed"])
    run("build", ["lake", "build", "SorobanLean.Host.GuestAbi", "SorobanLean.Host.LedgerContext",
                  "SorobanLean.ProofAudit"])
    env["LEAN_PATH"] = str(out)
    logs = []
    for name in MODULES:
        source = out / (name + ".lean")
        require(digest(source) == expected[name], "component rewrite changed")
        logs.append(run(name, ["lake", "env", "lean", "--root=" + str(out),
                               "-o", out / (name + ".olean"), source], ROOT / "aeneas-bridge"))
    require(statements("\n".join(logs[:-1])) == pins["prerequisites"], "imported theorems changed")
    require(statements(logs[-1]) == pins["statements"] and "declarations audited" in logs[-1],
            "joined statements changed")
    for name in MODULES:
        require(digest(out / (name + ".lean")) == expected[name] and
                digest(paths[name]) == pins["sources"][name], "source drift during replay")
    report = dict(format="srbl-x3-joined-v1", import_id=TARGET, status="conditional_composition",
                  production_import_equivalence="open", pins=pins,
                  assumptions=["Extraction assumptions inherited from body, state, refinement and failure.",
                               "The accessor uses the checked borrow schedule. Diagnostic state effects are parameters.",
                               "Augmentation uses the extracted identity with a renamed Lean Tag type.",
                               "Actual registration, schedule, representation, frame proofs and ten external phase simulations remain open."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--bridge", type=Path)
    parser.add_argument("--failure", type=Path)
    args = parser.parse_args()
    print(check(args.out.resolve(), args.bridge and args.bridge.resolve(), args.failure and args.failure.resolve()))
