"""Frame mutation controls. Preserve the completed replay unchanged."""
import os
import subprocess
import sys
import tempfile

from check import HERE, MODULES, Path, ROOT, locks, read, require, sha


def controls(out):
    pins = read(HERE / "pins.json")
    require(read(out / "report.json")["pins"] == pins and locks() == pins["dependencies"],
            "stale frame report")
    require({k: sha((out / (k + ".lean")).read_bytes()) for k in MODULES} == pins["sources"],
            "stale proof inputs")
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=str(out))
        env.pop("LEAN_SRC_PATH", None)

        def replay(name, before=None, after=None):
            code = (out / (name + ".lean")).read_text()
            if before:
                require(code.count(before) == 1, "mutation target drift")
                code = code.replace(before, after)
            src = base / (name + ".lean")
            src.write_text(code)
            result = subprocess.run(["lake", "env", "lean", "--root=" + tmp, src],
                                    cwd=ROOT / "aeneas-bridge", env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
            if before:
                require(result.returncode == 1 and "error:" in result.stdout and
                        ("type mismatch" in result.stdout.lower() or "Tactic" in result.stdout
                         or "unsolved goals" in result.stdout), "mutation did not break proof")
            else:
                require(result.returncode == 0, "positive control failed")
        replay("FrameProof")
        replay("Inventory")
        replay("FrameProof", "{s with rest := (s.rest.1, m)}", "{s with rest := (s.rest.1, m), ledger := none}")
        replay("FrameProof", "| (.ok r, t) => (d.traceReturn r t).2", "| (.ok _, t) => t")
        replay("Inventory", '("storage", .stable .storage)', '("storage", .stable .objects)')
    print("frame controls passed")


if __name__ == "__main__":
    controls(Path(sys.argv[1]).resolve())
