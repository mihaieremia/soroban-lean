"""Reject changed trap fields, downcasts, branch targets and diagnostic operands."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, sha
from project import caller, generate, name, program, require


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"mutation passed {fn.__name__}")


def controls(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((out / "report.json").read_text())["pins"] == pins, "stale report")
    mir = (out / "meter.mir").read_text()
    data = json.loads((out / "trap.llbc").read_text())
    flow = generate(data, mir)
    require(sha(flow) == pins["generated"], "stale projection")
    reject(caller, mir.replace("_144 = move _135;", "_144 = move _145;"))
    reject(caller, mir.replace("::downcast::<host::error::HostError>", "::downcast::<Other>"))
    reject(caller, mir.replace("0: bb64, 1: bb65,", "0: bb65, 1: bb64,"))

    take, = [f for f in data["translated"]["fun_decls"] if f and name(f) == "srbl_trap::take"]
    downcast, = [s["kind"]["Call"] for s in take["body"]["Structured"]["body"]["statements"]
                 if "Call" in s["kind"]]
    concrete = downcast["call"]["func"]["Regular"]["generics"]["types"]
    original = concrete[0]
    concrete[0] = {"Deduplicated": -1}
    reject(program, data)
    concrete[0] = original

    packed, = [f for f in data["translated"]["fun_decls"]
               if f and name(f) == "wasmi_core::trap::from" and isinstance(f["body"], dict)]
    reason, = [s["kind"]["Assign"][1]["Aggregate"][0]["Adt"]
               for s in packed["body"]["Structured"]["body"]["statements"]
               if "Assign" in s["kind"] and "Aggregate" in s["kind"]["Assign"][1]]
    old = reason[1]
    reason[1] = 0
    reject(program, data)
    reason[1] = old
    table, = [t for t in data["translated"]["type_decls"] if t and name(t) == "downcast_rs::Downcast"
              and t["item_meta"]["name"][-1].get("Builtin") == ["VTable", 0]]
    item = next(x for x in table["kind"]["Struct"] if x["name"] == "method_into_any")
    item["name"] = "method_as_any"
    reject(program, data)
    item["name"] = "method_into_any"

    reversed_args = generate(data, mir.replace("_140 = [move _141, move _142]",
                                               "_140 = [move _142, move _141]"))
    require(reversed_args != flow, "diagnostic argument order was lost")
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, str(out)]), LEAN_NUM_THREADS="2")
        path = Path(tmp) / "TrapFlow.lean"
        for code in (flow, reversed_args):
            path.write_text(code)
            subprocess.run(["lake", "env", "lean", "--root=" + tmp,
                            "-o", path.with_suffix(".olean"), path],
                           cwd=ROOT / "aeneas-bridge", env=env, check=True, timeout=180)
            proof = subprocess.run(["lake", "env", "lean", "--root=" + str(HERE),
                                    HERE / "TrapProof.lean"], cwd=ROOT / "aeneas-bridge",
                                   env=env, text=True, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, timeout=180)
            if code == flow:
                require(proof.returncode == 0, "positive control failed")
            else:
                require(proof.returncode != 0 and "TrapTransport.caller" in proof.stdout,
                        "wrong diagnostic order accepted")
    print("trap controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    controls(parser.parse_args().out.resolve())
