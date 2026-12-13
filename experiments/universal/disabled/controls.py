"""Reject changed payloads, switch arms, cleanup, and a well-typed wrong error code."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, meter, require, specialize


def controls(base):
    pins = json.loads((HERE / "pins.json").read_text())
    meter.verify(ROOT, pins["sources"])
    data = json.loads((base / "disabled.llbc").read_text())
    require(meter.mir_digest(data) == pins["original"], "changed production body")
    require(meter.mir_digest(specialize(data)) == pins["restricted"], "changed specialization")
    for case in ("payload", "wrong path", "wrong cleanup"):
        changed = deepcopy(data)
        root = changed["translated"]["fun_decls"][32]["body"]["Structured"]["body"]
        store = root["statements"][26]["kind"]["Switch"]["branches"][4]["statements"]
        switch = store[2]["kind"]["Switch"]
        cleanup = switch["branches"][1]["statements"][8]["kind"]["Switch"]
        if case == "payload":
            store[1]["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Projection"][1]["Field"][1] = 1
        elif case == "wrong path":
            switch["data"]["fallback"] = 0
        else:
            cleanup["branches"][0]["statements"].pop()
        try:
            specialize(changed)
        except ValueError as exc:
            require(case in str(exc), "unexpected specialization error")
        else:
            raise AssertionError("accepted mutation " + case)
    lean = base / "lean"
    source = lean / "DisabledPath.lean"
    require(meter.sha(source) == pins["adapted"], "changed conversion adapter")
    with TemporaryDirectory(dir=base) as work:
        tmp = Path(work)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (tmp, lean))), LEAN_NUM_THREADS="2")
        for changed in (False, True):
            text = source.read_text()
            if changed:
                text = text.replace("ScErrorCode.InvalidAction", "ScErrorCode.InvalidInput")
            (tmp / source.name).write_text(text)
            for path in (tmp / source.name, HERE / "Conversion.lean"):
                result = subprocess.run(["lake", "env", "lean", "--root=" + str(path.parent),
                                         "-o", tmp / (path.stem + ".olean"), path],
                                        cwd=ROOT / "aeneas-bridge", env=env, text=True, timeout=300,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if changed and path.stem == "Conversion":
                    require(result.returncode == 1 and "Tactic `rfl` failed" in result.stdout
                            and "25769804035#u64" in result.stdout, "wrong code not rejected")
                else:
                    require(result.returncode == 0, "unexpected failure in " + path.name)
    print("Rejected three LLBC mutations and a well-typed InvalidInput substitution.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    controls(parser.parse_args().base.resolve())
