"""Mutation checks for an existing conditional replay. Never mutate the originals."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, INDEX, ROOT, TARGET, digest, generate, read, require, statements


def reject(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("altered evidence accepted")


def changed(text, old, new):
    require(text.count(old) == 1, f"invalid mutation target {old}")
    return text.replace(old, new)


def controls(base):
    pins = read(HERE / "pins.json")
    report = read(base / "report.json")
    require(report["pins"] == pins and report["production_import_equivalence"] == "open",
            "expected conditional report")
    source = base / "Sequence.lean"
    require(digest(source) == pins["generated"], "different theorem generation")
    good = source.read_text()
    simulation = (HERE / "Simulation.lean").read_text()
    row = dict(name="get_ledger_sequence", export="3", args=[], **{"return": "U32Val"})
    index = read(INDEX)

    def render(entries):
        return generate(TARGET, {"modules": [dict(export="x", functions=entries)]}, index)

    require(render([row]) == good, "positive render failed")
    reject(lambda: render([row, row]))
    reject(lambda: render([dict(row, args=[{"type": "U32Val"}])]))
    reject(lambda: render([dict(row, min_supported_protocol=30)]))
    reject(lambda: render([dict(row, name="get_ledger_version")]))
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=str(base), LEAN_NUM_THREADS="2")

        def lean(code, expected):
            path = Path(tmp) / "Mutation.lean"
            path.write_text(code)
            result = subprocess.run(["lake", "env", "lean", "--root=" + tmp, path], cwd=ROOT, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120)
            require(result.returncode == expected, f"unexpected Lean status {result.returncode}")
            if expected:
                require("error:" in result.stdout and "unknown module" not in result.stdout,
                        "expected a failed proof")
            return result.stdout

        require(statements(lean(good, 0) + lean(simulation, 0)) == pins["statements"],
                "positive type replay mismatch")
        # These edits leave the proof obligations unchanged but break the proof.
        lean(changed(good, "stop (.ok (.ok (Value.fromU32 n)))", "stop (.ok (.ok 0))"), 1)
        lean(changed(simulation, "bindStep d.refill fun _ => stop pending", "stop pending"), 1)
        lean(changed(simulation, "(.error e, t) => (.error e, t)",
                     "(.error e, t) => (.error e, s)"), 1)
        lean(changed(good, "(d : Duties v.project p c.phases)", "(d : True)"), 1)
        # A weaker universal statement still type-checks. Its type pin must fail.
        weak = changed(good,
                       "(∃ s word, (actual () s).1 = .ok word) ∧ (∃ s e, (actual () s).1 = .error e) := by",
                       "(∃ s word, (actual () s).1 = .ok word) ∧ True := by")
        weak = changed(weak, ", ok, trap⟩", ", ok, trivial⟩")
        name = "SorobanUniversal.Sequence.compose"
        require(statements(lean(weak, 0))[name] != pins["statements"][name], "weak claim matched pin")
    print("9 controls passed, production import remains open")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    controls(parser.parse_args().base.resolve())
