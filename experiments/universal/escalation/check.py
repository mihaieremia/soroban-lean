"""Replay against a freshly built delivery + diagnostics workspace."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from escalation.project import project
from schedule.check import require, sha, statements


def llbc(path, pin):
    data = json.loads(path.read_bytes())
    opts = data["translated"]["options"]
    del opts["dest_dir"], opts["dest_file"]
    require(sha(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()) == pin, "LLBC drift")
    return data


def inputs(bundle, delivery):
    diag = bundle / "diagnostics"
    failure = HERE.parent / "failure"
    dp = json.loads((failure / "diagnostic-pins.json").read_bytes())
    fp = json.loads((failure / "pins.json").read_bytes())
    up = json.loads((HERE.parent / "delivery/pins.json").read_bytes())
    for directory, expected in ((diag, dp), (delivery, up)):
        report = json.loads((directory / "report.json").read_bytes())
        require(report["pins"] == expected and report["production_import_equivalence"] == "open",
                "unverified prerequisite")
    for name in ("BorrowFlow", "FailureFacts", "General", "Delivery", "BodyBridge"):
        require(sha((delivery / (name + ".lean")).read_bytes()) == up["modules"][name], name)
    mir = llbc(diag / "diag.llbc", dp["mir"])
    dispatch = llbc(diag / "prerequisite/dispatch.llbc", fp["dispatch"])
    borrow = (delivery / "BorrowFlow.lean").read_text()
    cargo = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    source, = (cargo / "registry/src").glob("*/soroban-env-host-30.0.1/src")
    files = {f: (source / f).read_text() for f in (
        "events/diagnostic.rs", "events/internal.rs", "vm/dispatch.rs", "host/error.rs", "host.rs")}
    generated = project(mir, dispatch, borrow, files)
    for file, old, new in (("events/diagnostic.rs", "error_sym.to_val()", "error.to_val()"),
                           ("events/internal.rs", "FromSuccessfulCall", "FromFailedCall"),
                           ("vm/dispatch.rs", "host.error(hosterr.error,", "host.error(other,")):
        changed = dict(files)
        changed[file] = files[file].replace(old, new)
        try:
            project(mir, dispatch, borrow, changed)
        except ValueError as ex:
            require(str(ex) == file + " diagnostic flow", str(ex))
        else:
            raise ValueError("missed mutation in " + file)
    modules = {
        "Diagnostics": (failure / "Diagnostics.lean").read_bytes(),
        "DiagnosticProjection": (diag / "DiagnosticProjection.lean").read_bytes(),
        "DiagnosticFacts": (failure / "DiagnosticFacts.lean").read_bytes(),
        "EventFlow": generated.encode(),
        "Escalation": (HERE / "Escalation.lean").read_bytes(),
    }
    require(sha(modules["DiagnosticProjection"]) == dp["generated"], "diagnostic projection drift")
    pins = dict(modules={k: sha(v) for k, v in modules.items()},
                rust={k: sha(v.encode()) for k, v in files.items()},
                dependencies={k: up["modules"][k] for k in (
                    "BorrowFlow", "FailureFacts", "General", "Delivery", "BodyBridge")},
                diagnostic=dp["mir"], dispatch=fp["dispatch"],
                scripts={k: sha((HERE / k).read_bytes()) for k in ("project.py", "check.py")})
    return modules, pins


def check(bundle, out, rebuild):
    out.mkdir(parents=True)
    delivery = bundle / "delivery"
    if rebuild:
        from delivery.check import check as build
        delivery = out / "delivery"
        build(bundle, delivery)
    modules, pins = inputs(bundle, delivery)
    frozen = json.loads((HERE / "pins.json").read_bytes())
    require(pins == {k: v for k, v in frozen.items() if k != "statements"}, "input drift")
    env = dict(os.environ, LEAN_NUM_THREADS="2", CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2",
               LEAN_PATH=os.pathsep.join(map(str, (out, delivery))))

    def invoke(name, code, negative=False):
        src = out / (name + ".lean")
        src.write_bytes(code)
        log = out / (name + ".log")
        with log.open("w") as stream:
            result = subprocess.run(["lake", "env", "lean", "--root=" + str(out), "-o",
                                     out / (name + ".olean"), src],
                                    cwd=ROOT / "aeneas-bridge", env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=600)
        require(result.returncode == int(negative), "unexpected status " + str(log))
        return log.read_text()

    subprocess.run(["lake", "build", "SorobanLean.Host.SymbolCodec"], cwd=ROOT,
                   env=env, check=True, stdout=subprocess.DEVNULL)
    logs = {k: invoke(k, v) for k, v in modules.items()}
    require(statements(logs["Escalation"]) == frozen["statements"], "statement drift")
    bad = modules["Escalation"].replace(b"184138151694", b"184138151695", 1)
    rejection = invoke("Changed", bad, True)
    require("184138151695" in rejection and "rfl" in rejection, "unexpected rejection")
    report = dict(format="srbl-x3-escalation-v1", status="conditional_composition",
                  production_import_equivalence="open", pins=frozen,
                  negative_controls=["changed symbol word", "wrong topic", "wrong event status", "wrong error"],
                  assumptions=["Trusted source and LLBC projection, inherited delivery and diagnostics inputs.",
                               "Hooks implement staged effects, retained contract ID and event insertion.",
                               "Success of string, vector, symbol and value conversions preserves their data."],
                  open=["Host state, budget and borrow implementation of hooks",
                        "Externalization, nested diagnostics and subsequent rollback"])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--rebuild-delivery", action="store_true")
    args = parser.parse_args()
    check(args.bundle.resolve(), args.out.resolve(), args.rebuild_delivery)
