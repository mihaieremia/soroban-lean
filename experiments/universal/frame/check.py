"""Recompile the pinned borrow and getter models with x.3 frame proofs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
REFINEMENT = HERE.parent / "refinement"
DEPS = {"body": ("srbl-x3-body-v1", "proved_under_extraction_assumptions"),
        "state": ("srbl-ledger-borrow-v1", "conditional"),
        "refinement": ("srbl-callback-composition-v1", "conditional_composition")}
MODULES = ("Simulation", "Sequence", "LedgerBorrow", "BorrowFlow", "BorrowProof",
           "Getter", "GetterProof", "BodyBridge", "FrameProof", "HostLayout", "Inventory")
LOCKS = [REFINEMENT / "bridge_pins.json", REFINEMENT / "bridge.py",
         HERE.parent / "BOUNDARY.md", *(HERE.parent / n / "pins.json" for n in DEPS)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_text())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def locks():
    return {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in LOCKS}


def declarations(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = sha(row["type"].encode())
    return result


def sources(base):
    for name, (fmt, status) in DEPS.items():
        doc = read(base / name / "report.json")
        pins = read(HERE.parent / name / "pins.json")
        require(doc["pins"] == pins and doc["format"] == fmt and doc["status"] == status
                and doc["production_import_equivalence"] == "open", f"stale {name} prerequisite")
        for path, digest in pins["sources"].items():
            require(sha((ROOT / path).read_bytes()) == digest, f"source changed: {path}")
    return {"Simulation": REFINEMENT / "Simulation.lean",
            "Sequence": base / "refinement/Sequence.lean",
            "LedgerBorrow": HERE.parent / "state/LedgerBorrow.lean",
            "BorrowFlow": base / "state/BorrowFlow.lean",
            "BorrowProof": HERE.parent / "state/BorrowProof.lean",
            "Getter": base / "body/Getter.lean", "GetterProof": HERE.parent / "body/GetterProof.lean",
            "BodyBridge": REFINEMENT / "BodyBridge.lean", "FrameProof": HERE / "FrameProof.lean",
            "Inventory": HERE / "Inventory.lean"}


def inventory(base):
    doc = read(base / "state/state.llbc")
    t = doc["translated"]
    # Reuse the state component's digest scheme, stripping output location only.
    del t["options"]["dest_dir"], t["options"]["dest_file"]
    expected = read(HERE.parent / "state/pins.json")["mir"]
    require(sha(json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()) == expected,
            "state MIR changed")
    decl = t["type_decls"][12]
    meta = decl["item_meta"]
    span = meta["span"]["Untagged"]["data"]
    file, = [f for f in t["files"] if f and f["id"] == span["file_id"]]
    require(not meta["is_local"] and file["crate_name"] == "soroban_env_host" and
            file["name"]["Local"].endswith("/soroban-env-host-30.0.1/src/host.rs") and
            meta["name"] == [{"Ident": [k, 0]} for k in ("soroban_env_host", "host", "HostImpl")],
            "wrong host declaration")
    fields = {}
    for field in decl["kind"]["Struct"]:
        name = field["name"]
        source = field["span"]["Untagged"]["data"]
        require(name and name not in fields and source["file_id"] == span["file_id"], "bad field")
        fields[name] = source["beg"]["line"]
    code = ("import SorobanLean.ProofAudit\nnamespace SorobanUniversal.Sequence.Footprint\n"
            "def hostFields : List String := " + json.dumps(list(fields)) +
            "\nend SorobanUniversal.Sequence.Footprint\n#assert_module_standard_axioms\n")
    return code, fields


def check(out, base):
    pins = read(HERE / "pins.json")
    require(locks() == pins["dependencies"], "changed dependency locks")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH"):
        env.pop(key, None)

    def run(name, args, cwd=ROOT, timeout=600):
        log = out / (name + ".log")
        with log.open("w") as stream:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=timeout)
        require(result.returncode == 0, f"{name} failed, see {log}")
        return log.read_text()

    if base is None:
        base = out / "bridge"
        run("bridge", [sys.executable, "-B", REFINEMENT / "bridge.py", "--out", base], timeout=3600)
    for name, src in sources(base).items():
        shutil.copyfile(src, out / (name + ".lean"))
    generated, fields = inventory(base)
    (out / "HostLayout.lean").write_text(generated)

    def verify():
        require({m: sha((out / (m + ".lean")).read_bytes()) for m in MODULES} == pins["sources"],
                "proof source drift")
        require(locks() == pins["dependencies"], "changed dependency locks")

    verify()
    run("build", ["lake", "build", "SorobanLean.ProofAudit", "SorobanLean.Host.Value",
                  "SorobanLean.Host.LedgerContext"])
    env["LEAN_PATH"] = str(out)
    logs = []
    for module in MODULES:
        logs.append(run(module, ["lake", "env", "lean", "--root=" + str(out),
                                 "-o", out / (module + ".olean"), out / (module + ".lean")],
                        ROOT / "aeneas-bridge"))
    verify()
    expected = {}
    for name in DEPS:
        expected.update(read(HERE.parent / name / "pins.json")["statements"])
    expected.update(read(REFINEMENT / "bridge_pins.json")["statements"])
    expected.update(pins["statements"])
    require(declarations("\n".join(logs)) == expected, "changed theorem statements")
    report = dict(format="srbl-x3-frame-v1", status="conditional_composition",
                  pins=pins, import_id="x.3", production_import_equivalence="open",
                  host_impl_lines=fields, mutable_host_fields=["budget", "events", "disable_tracing"],
                  assumptions=["Trusted prerequisites of the x.3 body bridge and state lowering.",
                               "The field inventory establishes coverage of HostImpl, not native write sets.",
                               "Outside trace stages, updates are restricted to the writable projection.",
                               "Transitions return normally and restore temporary borrows.",
                               "Absolute fixed-field equality additionally requires trace noninterference."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    print(check(args.out.resolve(), args.replay and args.replay.resolve()))
