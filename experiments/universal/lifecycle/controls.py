"""Normal path and mutation controls for a completed lifecycle bundle."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, digest, lower, origins, require, sha, statements


def controls(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((out / "report.json").read_text())["pins"] == pins, "stale bundle")
    doc = json.loads((out / "live.llbc").read_text())
    program, visits = lower(doc)
    require(digest(doc) == pins["mir"] and origins(doc, visits) == pins["origins"] and
            visits == pins["visits"] and sha(program.encode()) == pins["generated"], "changed evidence")
    opaque = deepcopy(doc)
    opaque["translated"]["fun_decls"][56]["body"] = "Opaque"
    try:
        origins(opaque, visits)
    except ValueError:
        pass
    else:
        raise AssertionError("opaque trace_hook borrow accepted")
    wrong = deepcopy(doc)
    rows = wrong["translated"]["fun_decls"][51]["body"]["Structured"]["body"]["statements"]
    drop, = [r for r in rows if "Drop" in r["kind"]]
    rows.remove(drop)
    try:
        changed, paths = lower(wrong)
    except ValueError:
        pass
    else:
        require(changed != program and paths != visits, "missing release did not change evidence")

    with TemporaryDirectory() as temp:
        tmp = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (tmp, out))), LEAN_NUM_THREADS="2")

        def compile_file(path):
            return subprocess.run(
                ["lean", "--root=" + str(path.parent), "-o", tmp / (path.stem + ".olean"), path],
                cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, timeout=180)

        mutations = [
            (program, None),
            (program.replace("(post - 1)", "post", 1), "Lifecycle.call_exact"),
            (program.replace("(r.result,", "(.ok (),", 1), "Lifecycle.call_exact"),
            (program.replace(".envRet name result", '.envRet "wrong" result'), "Lifecycle.return_exact"),
        ]
        for code, rejected in mutations:
            src = tmp / "ExtractedLifecycle.lean"
            src.write_text(code)
            require(compile_file(src).returncode == 0, "test program did not compile")
            proof = compile_file(HERE / "LifecycleProof.lean")
            if rejected:
                require(proof.returncode == 1 and rejected + " uses [sorryAx]" in proof.stdout,
                        f"unexpected outcome for {rejected}")
            else:
                expected = {k: v for k, v in pins["statements"].items() if k.startswith("Lifecycle.")}
                require(proof.returncode == 0 and statements(proof.stdout) == expected,
                        "positive control failed")
    print("lifecycle controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    controls(parser.parse_args().out.resolve())
