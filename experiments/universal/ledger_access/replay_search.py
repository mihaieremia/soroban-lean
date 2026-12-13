"""Rebuild search charge and composition from both pinned ledger extractions."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from check_metered import inspect_metered
from replay_metered import (HERE, ROOT, build, digest, fingerprint, lower, project, prove,
                            read, require, sha, types)
from search import project_search


def sources():
    return {name: digest(HERE / name) for name in
            ("search.py", "replay_search.py", "SearchProof.lean", "check_metered.py", "metered_pins.json")}


def prove_search(out, program):
    proof = (HERE / "SearchProof.lean").read_text()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(out))
    env.pop("LEAN_SRC_PATH", None)

    def compile(text, name, success):
        path = out / (name + ".lean")
        log = path.with_suffix(".log")
        path.write_text(text)
        command = ["lean", "--root=" + str(out)]
        if success:
            command += ["-o", path.with_suffix(".olean")]
        with log.open("w") as stream:
            result = subprocess.run([*command, path], cwd=ROOT, env=env, timeout=300,
                                    stdout=stream, stderr=subprocess.STDOUT)
        require(result.returncode == (0 if success else 1), f"unexpected Lean exit in {log}")
        return log.read_text()

    for i, (old, new, diagnostic) in enumerate((
            ("1625,", "1600,", "decide"), ("compare billed.2", "compare state", "rfl"))):
        require(old in program, "control token absent")
        compile(program.replace(old, new, 1), "SearchFlow", True)
        log = compile(proof, "BadSearch" + str(i), False)
        require("error" in log and diagnostic in log, "unexpected control rejection")
    compile(program, "SearchFlow", True)
    return types(compile(proof, "SearchProof", True))


def run(access, metered, out):
    pins = read(HERE / "search_pins.json")
    require(sources() == pins["sources"], "changed search projection")
    inspect_metered(access, metered)
    base = read(HERE / "pins.json")
    extended = read(HERE / "metered_pins.json")
    footprint = read(access / "storage.llbc")
    doc = read(metered / "storage.llbc")
    require(fingerprint(doc) == extended["mir"] and fingerprint(footprint) == base["mir"],
            "changed production input")
    out.mkdir(parents=True)
    require(build(out, lower(footprint)[0]) == base["statements"], "changed footprint theorem")
    require(prove(out, project(doc)[0]) == extended["statements"], "changed lookup theorem")
    program, costs = project_search(doc)
    require(sha(program.encode()) == pins["generated"], "changed search output")
    require(prove_search(out, program) == pins["statements"], "changed search theorem")
    inspect_metered(access, metered)
    require(sources() == pins["sources"] and digest(out / "SearchFlow.lean") == pins["generated"],
            "search evidence changed during replay")
    result = dict(format="srbl-footprint-search-v1", status="conditional", production_import_equivalence="open",
                  pins=pins, parent=extended, search_bytes_by_leading_zeros=costs,
                  assumptions=["Trusted compiler, Charon and specialized execution of the pinned graph.",
                               "Valid references, 64-bit length, leading zeros and saturating arithmetic.",
                               "Binary search with comparison effects and closure error writeback is supplied.",
                               "Budget charge and slice indexing are supplied as stateful and pure inputs respectively.",
                               "No proof of live key identity, all budget transitions, unwind, commit or rollback."])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("access", "metered", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    print(run(args.access.resolve(), args.metered.resolve(), args.out.resolve()))
