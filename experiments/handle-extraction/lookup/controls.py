"""Mutation tests for the pinned Rust projection and the Lean correspondence."""
import argparse
import os
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile

from check import HERE, ROOT, VERSION, mir, require, sha
from project import emit


def controls(out):
    pins = json.loads((HERE / "pins.json").read_text())
    full = json.loads((out / "full.llbc").read_text())
    require(mir(full) == pins["mir"], "unexpected baseline")
    code = (HERE / "Projection.lean.in").read_text()
    original = full["translated"]
    baseline, _ = emit(original, code)
    require(sha(baseline.encode()) == pins["projection"], "unexpected projection")
    changed = deepcopy(original)

    def visit(x):
        if isinstance(x, dict):
            if "Call" in x and x["Call"]["call"]["func"]["Regular"]["kind"] == {"Fun": 73}:
                args = x["Call"]["call"]["args"]
                args[1] = args[0]
                return True
            return any(visit(v) for v in x.values())
        return isinstance(x, list) and any(visit(v) for v in x)

    require(visit(changed["fun_decls"][54]["body"]), "missing slice call")
    try:
        emit(changed, code)
    except ValueError as exc:
        require("Slice.get" in str(exc), "wrong register diagnostic")
    else:
        raise ValueError("accepted wrong lookup index")
    # An altered tag must compile as a definition but fail the original theorem.
    changed = deepcopy(original)
    [tags] = [t["kind"]["Enum"] for t in changed["type_decls"] if t
              and t["item_meta"]["name"][-1].get("Ident", [""])[0] == "Tag"]
    [tag] = [t for t in tags if t["name"] == "MapObject"]
    tag["discriminant"]["Unsigned"][1] = "75"
    mutated, _ = emit(changed, code)
    require(mutated != baseline, "tag not projected")
    with tempfile.TemporaryDirectory(dir=out) as name:
        work = Path(name)
        (work / "Projection.lean").write_text(mutated)
        base = out / "base"
        path = os.pathsep.join(map(str, (work, base, base / "admission" / VERSION,
                                        base / "object-codec" / VERSION, ROOT / ".lake/build/lib/lean")))
        env = dict(os.environ, LEAN_PATH=path, LEAN_NUM_THREADS="1")
        cmd = ["lake", "env", "lean"]
        subprocess.run(cmd + [f"--root={work}", "-o", work / "Projection.olean", work / "Projection.lean"],
                       check=True, cwd=ROOT / "aeneas-bridge", env=env, timeout=240)
        test = subprocess.run(cmd + [HERE / "VisitProof.lean"], cwd=ROOT / "aeneas-bridge",
                              env=env, text=True, capture_output=True, timeout=240)
        log = test.stdout + test.stderr
        require(test.returncode != 0 and "error" in log and "Visit.discriminants" in log,
                "changed tag escaped discriminant proof")
    print("Rejected changed lookup register and changed MapObject tag.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    controls(parser.parse_args().out.resolve())
