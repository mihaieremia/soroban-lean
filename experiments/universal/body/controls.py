"""Integrity checks against completed x.3 component evidence without changing it."""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, graph, mir_digest, parameters, require, sha, statements


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"{fn.__name__} accepted changed evidence")


def controls(out):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((out / "report.json").read_text())["pins"] == pins, "stale report")
    raw = (out / "Raw.lean").read_text()
    require(sha(out / "Raw.lean") == pins["raw"] and sha(out / "Getter.lean") == pins["generated"]
            and parameters.abstract(raw) == (out / "Getter.lean").read_text(), "stale extraction")
    reject(parameters.abstract, raw + "\naxiom untrusted : False\n")
    reject(parameters.abstract, raw + "\nexample : False := by sorry\n")
    data = json.loads((out / "getter.llbc").read_text())
    require(graph(data) == pins["graph"] and mir_digest(data) == pins["mir"], "stale MIR")
    for name in ("get_ledger_sequence", "call_once", "from_major_minor_and_tag"):
        changed = deepcopy(data)
        fn = next(f for f in changed["translated"]["fun_decls"] if f and
                  f["item_meta"]["name"][-1].get("Ident", [""])[0] == name
                  and isinstance(f["body"], dict))
        fn["body"] = "Opaque"
        reject(graph, changed)
        require(mir_digest(changed) != pins["mir"], "missed opaque body")
    proof_log = (out / "GetterProof.log").read_text()
    require(statements(proof_log) == pins["statements"], "stale theorems")
    reject(statements, proof_log + "\n" + proof_log)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Probe.lean"
        env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="2")
        proof = (HERE / "GetterProof.lean").read_text()
        for changed in (False, True):
            path.write_text(proof.replace("fromU32 li.sequence_number.bv", "fromU32 li.base_reserve.bv")
                            if changed else proof)
            result = subprocess.run(["lake", "env", "lean", "--root=" + tmp, path],
                                    cwd=ROOT / "aeneas-bridge", env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
            if changed:
                require(result.returncode == 1 and "HostGetter.closure_correct" in result.stdout
                        and "error:" in result.stdout, "accepted substitution of base_reserve")
            else:
                require(result.returncode == 0 and statements(result.stdout) == pins["statements"],
                        "positive control failed")
    print("x.3 body controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    controls(parser.parse_args().out.resolve())
