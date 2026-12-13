"""Mutation checks for the body composition and optional joined callback theorem."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, digest, read, require, statements
from controls import changed


def controls(base, joined=False):
    pins = read(HERE / ("joined_pins.json" if joined else "bridge_pins.json"))
    report = read(base / "report.json")
    require(report["pins"] == pins and report["production_import_equivalence"] == "open",
            "expected conditional report")
    source = base / ("Joined.lean" if joined else "BodyBridge.lean")
    expected = pins["sources"]["Joined"] if joined else pins["source"]
    require(digest(source) == expected, "different checked source")
    good = source.read_text()
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=str(base), LEAN_NUM_THREADS="2")

        def lean(code, expected):
            path = Path(tmp) / "Mutation.lean"
            path.write_text(code)
            result = subprocess.run(["lake", "env", "lean", "--root=" + tmp, path],
                                    cwd=ROOT / "aeneas-bridge", env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, timeout=180)
            require(result.returncode == expected, f"unexpected Lean status {result.returncode}")
            if expected:
                require("error:" in result.stdout and "unknown module" not in result.stdout,
                        "expected failed proof")
            return result.stdout

        require(statements(lean(good, 0)) == pins["statements"], "positive bridge replay failed")
        mutations = [
            ("(.ok (augmented s r).val, s)", "(.ok (augmented s r).val, {s with flag := 0})"),
            ("pending.accessCaller, pending.refill", "pending.accessCaller, pending.charge"),
            ("(projection : v.project = project π)", "(projection : True)"),
            ("word = Value.fromU32 li.sequence_number.bv", "word = Value.fromU32 li.protocol_version.bv"),
        ] if joined else [
            ("sequence := li.sequence_number.bv", "sequence := li.protocol_version.bv"),
            ("flag := s.flag + 1", "flag := s.flag"),
            ("rest := busy.2", "rest := s.rest"),
            ("⟨Value.fromU32 n⟩", "⟨Value.fromU32 0⟩"),
        ]
        for old, new in mutations:
            lean(changed(good, old, new), 1)
    print(f"4 {source.stem} controls passed, production import remains open")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--joined", action="store_true")
    args = parser.parse_args()
    controls(args.base.resolve(), args.joined)
