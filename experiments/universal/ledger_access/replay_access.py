"""Fresh offline extraction, proof from source and negative controls."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from extract import HERE, VERSION, fingerprint, fresh, inspect, read, require
from inventory import ROOT, digest, sha
from project import lower

PROOF = HERE / "AccessProof.lean"
FAMILY = HERE.parent / "family"


def lean_sources():
    ordered = {}
    def visit(path):
        for line in path.read_text().splitlines():
            if line.startswith("import SorobanLean."):
                dep = ROOT / (line[7:].replace(".", "/") + ".lean")
                if dep not in ordered:
                    visit(dep)
        ordered[path] = digest(path)
    visit(PROOF)
    return ordered


def sources():
    files = [HERE / "project.py", HERE / "extract.py", HERE / "replay_access.py",
             HERE.parent / "state/lower.py", FAMILY / "check.py", FAMILY / "pins.json",
             ROOT / "lean-toolchain", *lean_sources()]
    return {str(p.relative_to(ROOT)): digest(p) for p in files}


def statements(log):
    pins = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in pins, "duplicate theorem")
            pins[row["name"]] = sha(row["type"].encode())
    require(len(pins) == 11, "missing theorem")
    return pins


def build(out, source):
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1")
    env.pop("LEAN_SRC_PATH", None)

    def compile(path, root, expect=True):
        stem = out / path.relative_to(root).with_suffix("")
        stem.parent.mkdir(parents=True, exist_ok=True)
        args = ["lean", "--root=" + str(root)]
        if expect:
            args.extend(["-o", stem.with_suffix(".olean")])
        log = stem.with_suffix(".log")
        with log.open("w") as stream:
            result = subprocess.run([*args, path], cwd=ROOT, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=600)
        require(result.returncode == (0 if expect else 1), f"unexpected Lean exit in {log}")
        return log.read_text()

    def generated(text):
        path = out / "LedgerAccess.lean"
        path.write_text(text)
        compile(path, out)

    for path in lean_sources():
        if path != PROOF:
            compile(path, ROOT)
    changes = [(".error (.lookup e)", ".error .exceededLimit"),
               (".ok (some .read), .write => .error .exceededLimit", ".ok (some .read), .write => .ok ()"),
               ("def denialWord : UInt64 := ", "def denialWord : UInt64 := 1 + ")]
    for i, (old, new) in enumerate(changes):
        require(old in source, "missing control target")
        generated(source.replace(old, new, 1))
        control = out / f"Changed{i}.lean"
        control.write_bytes(PROOF.read_bytes())
        log = compile(control, out, False)
        require("error" in log and "rfl" in log, "wrong control rejection")
    generated(source)
    return statements(compile(PROOF, HERE))


def run(out):
    pins = read(HERE / "pins.json")
    family = read(FAMILY / "pins.json")
    require(sources() == pins["sources"], "changed sources")
    for path, h in family["sources"].items():
        require(digest(ROOT / path) == h, "upstream source changed: " + path)
    doc, entries, graph = fresh(out, family)
    require(fingerprint(doc) == pins["mir"] and digest(out / "crate/host.rs") == pins["wrapper"],
            "changed production extraction")
    calls = inspect(doc, entries)
    generated, paths = lower(doc)
    require(sha(generated.encode()) == pins["generated"], "changed projection")
    require(build(out, generated) == pins["statements"], "theorem type drift")
    require(sources() == pins["sources"] and digest(out / "LedgerAccess.lean") == pins["generated"]
            and fingerprint(read(out / "storage.llbc")) == pins["mir"], "evidence changed during replay")
    report = dict(format="srbl-footprint-v1", status="conditional", production_import_equivalence="open",
                  host=VERSION, graph=graph, pins=pins, dependencies=calls, paths=paths,
                  diagnostics=[s for s in (out / "storage.log").read_text().splitlines()
                               if s.startswith(("warning:", "error:"))],
                  assumptions=["Trusted compiler, Charon monomorphization and specialized LLBC evaluator.",
                               "Valid references, enforcing mode and a normally returning metered lookup.",
                               "Symbolic lookup result includes arbitrary lookup errors and post-lookup state.",
                               "Continuation, metering, error decoration, commit and rollback not refined."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(run(parser.parse_args().out.resolve()))
