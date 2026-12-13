"""Mutation checks against a completed state-component replay."""
from copy import deepcopy
import os
import subprocess
import sys
import tempfile

from check import HERE, ROOT, Path, digest, json, lower, origins, require, sha


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"mutation accepted by {fn.__name__}")


def controls(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((out / "report.json").read_text())["pins"] == pins, "stale report")
    doc = json.loads((out / "state.llbc").read_text())
    require(digest(doc) == pins["mir"], "unexpected input")
    generated, visited = lower(doc)
    require(sha(generated.encode()) == pins["generated"], "unexpected generated program")
    require(origins(doc, visited) == pins["origins"], "unexpected source")
    for idx in (21, 23, 37, 43, 47, 50):
        changed = deepcopy(doc)
        changed["translated"]["fun_decls"][idx]["body"] = "Opaque"
        reject(origins, changed, visited)
    changed = deepcopy(doc)
    changed["translated"]["fun_decls"][23]["item_meta"]["span"]["Untagged"][
        "generated_from_span"]["beg"]["line"] += 1
    reject(origins, changed, visited)
    # Dropping the release must not pass even if the MIR hash check is bypassed.
    changed = deepcopy(doc)
    stmts = changed["translated"]["fun_decls"][21]["body"]["Structured"]["body"]["statements"]
    stmts[:] = [s for s in stmts if "Drop" not in s["kind"]]
    reject(lower, changed)
    # Independently recompile the proof against a mislabelled error and a
    # non-restored counter, without changing production or replay artifacts.
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (base, out))), LEAN_NUM_THREADS="2")
        for idx, code in enumerate((generated,
                                    generated.replace("missing ledger info", "bad diagnostic"),
                                    generated.replace("((flag + 1) - 1)", "(flag + 1)"))):
            src = base / "BorrowFlow.lean"
            src.write_text(code)
            subprocess.run(["lean", "--root=" + tmp, "-o", base / "BorrowFlow.olean", src],
                           check=True, cwd=ROOT, env=env, stdout=subprocess.PIPE, timeout=120)
            result = subprocess.run(["lean", "--root=" + str(HERE), HERE / "BorrowProof.lean"],
                                    cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=120)
            if idx == 0:
                require(result.returncode == 0, "positive proof control failed")
            else:
                require(result.returncode == 1 and "Tactic `rfl` failed" in result.stdout,
                        "expected Lean to reject altered observation")
    print("state controls passed")


if __name__ == "__main__":
    controls(Path(sys.argv[1]).resolve())
