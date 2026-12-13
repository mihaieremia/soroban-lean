"""Compile a pinned extension on the fresh delivery modules and require a specific Lean rejection."""
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
from schedule.check import require, sha, statements


def replay(directory, delivery, out, module, old, new, diagnostic, *, imports=(), failure="unsolved goals"):
    pins = json.loads((directory / "pins.json").read_text())
    parent = json.loads((delivery / "report.json").read_text())
    expected = (HERE / "delivery/pins.json").read_bytes()
    require(sha(expected) == pins["parent"] and parent["pins"] == json.loads(expected)
            and parent["production_import_equivalence"] == "open", "stale delivery replay")
    for name, digest in parent["pins"]["modules"].items():
        require(sha((delivery / (name + ".lean")).read_bytes()) == digest, "changed " + name)
    extra = {}
    for key in imports:
        lock = (HERE / key / "pins.json").read_bytes()
        report = json.loads((delivery.parent / key / "report.json").read_text())
        require(report["pins"] == json.loads(lock) and report["production_import_equivalence"] == "open",
                "stale dependency " + key)
        extra[key] = sha(lock)
    require(extra == pins.get("imports", {}), "changed dependencies")
    code = (directory / (module + ".lean")).read_bytes()
    require(sha(code) == pins["source"], "changed extension proof")
    out.mkdir(parents=True)
    search = os.pathsep.join(map(str, [delivery, *(delivery.parent / k for k in imports)]))
    env = dict(os.environ, LEAN_NUM_THREADS="2", CARGO_NET_OFFLINE="true", LEAN_PATH=search)
    env.pop("LEAN_SRC_PATH", None)

    def compile_source(name, source, status):
        path = out / (name + ".lean")
        path.write_bytes(source)
        log = out / (name + ".log")
        output = ["-o", out / (name + ".olean")] if status == 0 else []
        with log.open("w") as stream:
            result = subprocess.run(["lake", "env", "lean", "--root=" + str(out), *output, path],
                                    cwd=ROOT / "aeneas-bridge", env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=600)
        require(result.returncode == status, "unexpected status in " + str(log))
        return log.read_text()

    require(statements(compile_source(module, code, 0)) == pins["statements"], "statement drift")
    changed = code.replace(old, new, 1)
    require(changed != code, "missing control mutation")
    log = compile_source("Changed", changed, 1)
    require(failure.lower() in log.lower() and diagnostic in log, "wrong control rejection")
    return pins
