"""Rebuild the enforcing footprint component with the map lookup body."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from controls import check
import extract
from metered import BOUNDARIES, ENTRY, GET, project
from replay_access import (HERE, FAMILY, ROOT, build, digest, fingerprint,
                           lower, read, require, sha)


def sources():
    return {name: digest(HERE / name) for name in
            ("metered.py", "replay_metered.py", "MeteredProof.lean", "controls.py", "pins.json")}


def types(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            data = json.loads(line.split(" ", 1)[1])
            require(data["name"] not in result, "duplicate theorem type")
            result[data["name"]] = sha(data["type"].encode())
    require(len(result) == 2, "missing lookup statements")
    return result


def prove(out, program):
    proof = (HERE / "MeteredProof.lean").read_text()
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

    for i, (old, new) in enumerate((("pay 25", "pay 24"),
                                   (".error chargeError, charged.2", ".error chargeError, search.2"))):
        require(old in program, "control token absent")
        compile(program.replace(old, new, 1), "MeteredLookup", True)
        diagnostic = compile(proof, "BadMeter" + str(i), False)
        require("error" in diagnostic and "rfl" in diagnostic, "wrong metering diagnostic")
    compile(program, "MeteredLookup", True)
    return types(compile(proof, "MeteredProof", True))


def run(access, out):
    pins = read(HERE / "metered_pins.json")
    require(sources() == pins["sources"], "metered inputs changed")
    check(access)
    base = read(HERE / "pins.json")
    source = lower(read(access / "storage.llbc"))[0]
    require(sha(source.encode()) == base["generated"], "changed footprint projection")
    includes = extract.INCLUDES
    try:
        extract.INCLUDES += ("soroban_env_host::host::metered_map", "soroban_env_host::host::declared_size")
        doc, roots, graph = extract.fresh(out, read(FAMILY / "pins.json"))
    finally:
        extract.INCLUDES = includes
    require(fingerprint(doc) == pins["mir"] and digest(out / "crate/host.rs") == base["wrapper"],
            "changed extended translation")
    for idx, name, line in ((ENTRY, "enforce_access", 134), (GET, "get", 227)):
        meta = doc["translated"]["fun_decls"][idx]["item_meta"]
        require(meta["span"]["Untagged"]["data"]["beg"]["line"] == line and
                {"Ident": [name, 0]} in meta["name"], "unexpected extended root")
    program, paths = project(doc)
    require(sha(program.encode()) == pins["generated"], "changed metered projection")
    require(build(out, source) == base["statements"], "changed dependency type")
    require(prove(out, program) == pins["statements"], "changed metered theorem type")
    require(sources() == pins["sources"] and digest(out / "MeteredLookup.lean") == pins["generated"] and
            fingerprint(read(out / "storage.llbc")) == pins["mir"], "extended evidence changed")
    check(access)
    info = dict(format="srbl-footprint-lookup-v1", status="conditional", production_import_equivalence="open",
                graph=graph, pins=pins, parent=base, roots=roots, boundaries=BOUNDARIES, paths=paths,
                diagnostics=[s for s in (out / "storage.log").read_text().splitlines()
                             if s.startswith(("warning:", "error:"))],
                assumptions=["Pinned Charon and specialized execution with valid Rust references.",
                             "Find, including search charges, comparison and error effects, is supplied.",
                             "Budget charge and its resulting state are supplied. Standard u64 saturating operations.",
                             "Slice dereference and indexing use an external slot projection.",
                             "No full host dispatch, memory, transaction or rollback correspondence."])
    (out / "report.json").write_text(json.dumps(info, indent=2, sort_keys=True) + "\n")
    return info["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--access", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(run(args.access.resolve(), args.out.resolve()))
