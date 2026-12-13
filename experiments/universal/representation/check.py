"""Fresh offline replay of x.3 typed allocation and store correspondence."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from delivery import check as delivery
from schedule.check import require, sha, statements
from representation.paths import lower

MODULES = ("Machine", "Binding", "Lifetime", "Identity")


def run(directory, label, cmd, env, expected=0):
    log = directory / (label + ".log")
    with log.open("w") as stream:
        status = subprocess.run(cmd, cwd=directory, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                timeout=1200).returncode
    require(status == expected, f"unexpected status {status}, see {log}")
    return log.read_text()


def extract(out, env):
    ref = ROOT / "experiments/wasm/host30"
    manifest = (ref / "Cargo.toml").read_text()
    manifest = manifest.replace('[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"')
    (out / "Cargo.toml").write_text(manifest)
    (out / "Cargo.lock").write_bytes((ref / "host.lock").read_bytes())
    (out / "host.rs").write_text("extern crate soroban_env_host;\n")
    names = json.loads((HERE / "include.json").read_text())
    tool = Path(env["AENEAS_HOME"]) / "charon"
    run(out, "charon", [tool, "cargo", "--preset=aeneas", "--start-from", names[0],
                        *(v for name in names for v in ("--include", name)),
                        "--dest-file", out / "heap.llbc", "--", "--locked", "--lib"],
        dict(env, CARGO_TARGET_DIR=str(out / "target"), CARGO_BUILD_JOBS="2"))


def evidence(out):
    data = json.loads((out / "heap.llbc").read_text())
    t = data["translated"]
    for k in ("dest_dir", "dest_file"):
        t["options"].pop(k, None)
    canonical = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    return dict(graph=sha(canonical), paths=lower(t),
                files={f: sha((out / f).read_bytes()) for f in ("host.rs", "Cargo.toml", "Cargo.lock")})


def controls(out, lean, env):
    t = json.loads((out / "heap.llbc").read_text())["translated"]
    fields = t["type_decls"][27]["kind"]["Struct"]
    fields[2], fields[6] = fields[6], fields[2]
    try:
        lower(t)
    except ValueError as err:
        require("field 27.2" in str(err), "wrong field rejection")
    else:
        raise ValueError("accepted wrong ledger field")
    fields[2], fields[6] = fields[6], fields[2]
    body = t["fun_decls"][11]["body"]["Structured"]["body"]["statements"]
    body[:] = [s for s in body if not isinstance(s["kind"], dict) or
               s["kind"].get("Drop", {}).get("place", {}).get("kind") != {"Local": 2}]
    try:
        lower(t)
    except ValueError as err:
        require("unbalanced Host lifetime" in str(err), "wrong destructor rejection")
    else:
        raise ValueError("accepted omitted Host drop")
    src = (out / "Machine.lean").read_text()
    bad = src.replace("setValue s.budgets (ptr s)", "setValue s.budgets (ptr s + 1)")
    require(src != bad, "missing pointer mutation")
    (out / "WrongPointer.lean").write_text(bad)
    log = run(out, "negative", [*lean, out / "WrongPointer.lean"], env, 1)
    require("projected_commit" in log or "LiveSchedule.post" in log, "wrong pointer rejection")


def audit(out, env):
    delivery_pins = json.loads((HERE.parent / "delivery/pins.json").read_text())
    require(json.loads((out / "delivery/report.json").read_text())["pins"] == delivery_pins,
            "delivery pin drift")
    env = dict(env, LEAN_PATH=os.pathsep.join(map(str, (out, out / "delivery"))))
    lean = ["lake", "--dir", ROOT / "aeneas-bridge", "env", "lean", "--root=" + str(out)]
    logs = []
    hashes = {}
    for module in MODULES:
        path = out / (module + ".lean")
        path.write_bytes((HERE / path.name).read_bytes())
        hashes[module] = sha(path.read_bytes())
        logs.append(run(out, module, [*lean, "-o", out / (module + ".olean"), path], env))
    controls(out, lean, env)
    return dict(delivery=sha(json.dumps(delivery_pins, sort_keys=True).encode()),
                modules=hashes, statements=statements("\n".join(logs)), source=evidence(out),
                scripts={n: sha((HERE / n).read_bytes()) for n in ("paths.py", "include.json", "check.py")})


def environment():
    env = dict(os.environ, LEAN_NUM_THREADS="2", CARGO_NET_OFFLINE="true")
    for k in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(k, None)
    return env


def check(bundle, out):
    pins = json.loads((HERE / "pins.json").read_text())
    out.mkdir(parents=True, exist_ok=False)
    env = environment()
    extract(out, env)
    require(evidence(out) == pins["source"], "extraction drift")
    delivery.check(bundle, out / "delivery")
    require(audit(out, env) == pins, "representation drift")
    report = dict(format="srbl-x3-representation-v1", status="conditional_composition",
                  production_import_equivalence="open", pins=pins,
                  controls=["swapped ledger and budget", "omitted Host drop", "redirected budget write"],
                  assumptions=["Typed allocations, live pointers, stable addresses and valid Store fields.",
                               "Trusted Charon projection, normal Rc operations and balanced external counts.",
                               "Getter reports preserve ledger, allocation identity, configuration and fuel.",
                               "Trace, escalation, error conversion and cleanup commute with projection."],
                  open=["Raw memory and allocation validity, allocator and unwind semantics.",
                        "Full external effects and native callback execution."])
    (out / "report.json").write_text(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--bundle", required=True, type=Path)
    args = parser.parse_args()
    print(check(args.bundle.resolve(), args.out.resolve()))
