"""Mutation tests for the pinned caller slice. Never edit the original replay."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT
from flow import abstract, borrow_chain, name, paths, require, walk


def reject(fn, data):
    try:
        fn(data)
    except ValueError:
        return
    raise AssertionError("incorrect caller evidence accepted")


def controls(out):
    require(json.loads((out / "report.json").read_text())["pins"] == json.loads((HERE / "pins.json").read_text()),
            "stale caller evidence")
    d = json.loads((out / "caller.llbc").read_text())["translated"]
    borrow_chain(d)
    f, = [f for f in d["fun_decls"] if f and name(f).endswith("::try_mut")]
    first = next(walk(f["body"], "Assign"))
    first[1]["Ref"]["kind"] = "Shared"
    reject(borrow_chain, d)
    abstract(d)
    reject(abstract, d)
    d = json.loads((out / "dispatch.llbc").read_text())["translated"]
    paths(d)
    f = next(f for f in d["fun_decls"] if f and isinstance(f["body"], dict)
             and name(f) == "soroban_env_host::vm::dispatch::get_ledger_sequence")
    for dest, rhs in walk(f["body"], "Assign"):
        if dest["kind"].get("Local") == 109:
            rhs["Ref"]["place"]["kind"]["Local"] = 1
            break
    reject(paths, d)
    with TemporaryDirectory() as tmp:
        base = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (base, out, out / "body"))), LEAN_NUM_THREADS="2")

        def lean(module):
            src = base if module == "Flow" else HERE
            return subprocess.run(["lake", "env", "lean", "--root=" + str(src),
                                   "-o", base / (module + ".olean"), src / (module + ".lean")],
                                  cwd=ROOT / "aeneas-bridge", env=env, text=True, timeout=180,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        for changed in (False, True):
            text = (out / "Flow.lean").read_text()
            if changed:
                text = text.replace(".someCaller, ", "", 1)
            (base / "Flow.lean").write_text(text)
            require(lean("Flow").returncode == 0, "could not compile trace fixture")
            result = lean("Preserve")
            if changed:
                require(result.returncode == 1 and "unsolved goals" in result.stdout, "removed caller construction passed")
            else:
                require(result.returncode == 0, "positive trace control failed")
    print("caller controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    controls(parser.parse_args().out.resolve())
