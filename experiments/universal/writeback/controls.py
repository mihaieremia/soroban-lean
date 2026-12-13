"""Mutation tests for the shared-place trace and error writeback theorem."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, lower, meter, origins, require


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"{fn.__name__} accepted changed evidence")


def controls(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((out / "report.json").read_text())["pins"] == pins, "stale report")
    doc = json.loads((out / "live.llbc").read_text())
    require(origins(doc) == pins["origins"] and meter.mir_digest(doc) == pins["mir"], "stale LLBC")
    generated, visits = lower(doc)
    lean = out / "lean"
    require(generated == (lean / "LiveFlow.lean").read_text() and visits == pins["visits"],
            "stale writeback traces")

    def statements(data, fn):
        return data["translated"]["fun_decls"][fn]["body"]["Structured"]["body"]["statements"]

    wrong = deepcopy(doc)
    wrong["translated"]["fun_decls"][87]["body"] = "Opaque"
    rejected(origins, wrong)
    wrong = deepcopy(doc)
    root = statements(wrong, 21)
    field, = [a["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]
              for a in root if "Assign" in a["kind"] and "Ref" in a["kind"]["Assign"][1]
              and "Field" in a["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]]
    require(field == {"Field": [None, 2]}, "unexpected Rc projection")
    field["Field"][1] = 1
    rejected(lower, wrong)
    for fn in (11, 12):
        wrong = deepcopy(doc)
        root = statements(wrong, fn)
        drop, = [stmt for stmt in root if "Drop" in stmt["kind"]]
        root.remove(drop)
        rejected(lower, wrong)

    with TemporaryDirectory() as work:
        tmp = Path(work)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (tmp, lean))), LEAN_NUM_THREADS="2")

        def compile_file(path):
            return subprocess.run(
                ["lake", "env", "lean", "--root=" + str(path.parent), "-o",
                 tmp / (path.stem + ".olean"), path], cwd=ROOT / "aeneas-bridge", env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300)

        broken = generated.replace("let written := setValue locked p updated",
            "let written := match reply with\n"
            "      | .Err _ => locked\n"
            "      | .Ok _ => setValue locked p updated", 1)
        require(broken != generated, "writeback site missing")
        for code in (generated, broken):
            path = tmp / "LiveFlow.lean"
            path.write_text(code)
            result = compile_file(path)
            require(result.returncode == 0, "test program did not compile")
            proof = compile_file(HERE / "LiveProof.lean")
            if code == generated:
                require(proof.returncode == 0 and meter.statements(proof.stdout) == pins["statements"],
                        "positive control failed")
            else:
                require(proof.returncode == 1 and "BudgetWriteback.bulk_correct" in proof.stdout
                        and "error:" in proof.stdout, "discarded error writeback passed Lean")
    print("live-cell controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    controls(parser.parse_args().out.resolve())
