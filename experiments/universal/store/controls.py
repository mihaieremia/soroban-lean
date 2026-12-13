"""Mutation checks for production Caller and Store evidence."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, host_methods, localize, lower, meter, require


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"{fn.__name__} accepted changed evidence")


def controls(base):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((base / "report.json").read_text())["pins"] == pins, "stale report")
    meter.verify(ROOT, pins["sources"])
    for mode in ("store", "refill"):
        data = json.loads((base / (mode + ".llbc")).read_text())
        require(meter.mir_digest(data) == pins[mode]["original"], "stale MIR")
        for decl in filter(None, data["translated"]["fun_decls"]):
            meta = decl["item_meta"]
            if meta["name"][-1].get("Ident", [""])[0] != "fuel_total":
                continue
            span = meta["span"]["Untagged"]
            if mode == "store" and span["data"]["beg"]["line"] == 861:
                decl["body"] = "Opaque"
            if mode == "refill" and span["data"]["beg"]["line"] == 71:
                span["generated_from_span"]["beg"]["line"] += 1
        rejected(localize, data, mode)
    lean = base / "lean"
    module = lean / "Meter"
    shared = (module / "Funs.lean").read_text() + (module / "Types.lean").read_text()
    raw = (base / "StoreRaw.lean").read_text()
    host = (base / "RefillRaw.lean").read_text()
    rejected(lower, raw, shared.replace("def soroban_wasmi.store.Fuel.reset_fuel", "def stale"))
    rejected(host_methods, host.replace("self.inner.fuel.total", "self.inner.fuel.remaining"), raw, shared)
    src = lean / "StoreCore.lean"
    require(meter.sha(src) == pins["adapted"][src.name], "changed caller extraction")
    with TemporaryDirectory() as work:
        tmp = Path(work)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (tmp, lean))), LEAN_NUM_THREADS="2")
        for changed in (False, True):
            text = src.read_text()
            if changed:
                text = text.replace("self.inner.fuel.total", "self.inner.fuel.remaining")
            (tmp / src.name).write_text(text)
            for path in (tmp / src.name, HERE / "Caller.lean"):
                result = subprocess.run(["lake", "env", "lean", "--root=" + str(path.parent),
                                         "-o", tmp / (path.stem + ".olean"), path],
                                        cwd=ROOT / "aeneas-bridge", env=env, text=True, timeout=300,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if changed and path.stem == "Caller":
                    require(result.returncode == 1 and
                            "CallerFuel.total depends on unsupported" in result.stdout,
                            "wrong total field was not rejected by CallerFuel.total")
                else:
                    require(result.returncode == 0, f"unexpected Lean failure in {path.name}")
    print("Store controls passed. Lean rejected remaining fuel in place of total fuel.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    controls(parser.parse_args().base.resolve())
