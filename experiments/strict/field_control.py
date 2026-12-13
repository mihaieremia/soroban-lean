"""Check that the optional-record capacity statement cannot drop the None case."""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def check(root=ROOT):
    source = (root / "SorobanLean/SDK/FieldFrame.lean").read_text()
    room = "f.objects.length < 2^31 ∧ f.relative.length < 2^31"
    original = f"v = none ∨ ({room})"
    if source.count(original) != 3:
        raise ValueError("check the optional-record theorem before changing the control")
    env = dict(os.environ, LEAN_NUM_THREADS="2", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "Capacity.lean"
        for text, mutated in ((source, False), (source.replace(original, room, 1), True)):
            path.write_text(text)
            p = subprocess.run(["lake", "env", "lean", "--root=" + work, path], cwd=root,
                               env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               timeout=120, text=True)
            if mutated:
                if p.returncode != 1 or "Type mismatch" not in p.stdout or "capacity.mp" not in p.stdout:
                    raise ValueError("expected rejection at the capacity implication: " + p.stdout[:300])
            elif p.returncode:
                raise ValueError(p.stdout[:300])
    print("optional-record proof accepted and changed capacity rejected")


if __name__ == "__main__":
    check()
