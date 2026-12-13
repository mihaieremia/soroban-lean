"""Require Lean to reject a same-typed optional Boolean projection change."""
from pathlib import Path
import os
import subprocess
import sys

from check import ROOT, BRIDGE, require


def reject(stage):
    text = (stage / "Bindings.lean").read_text()
    original = "(Option.map id) :=\n  SDKVal.sdk_option_bool api env"
    require(text.count(original) == 1, "expected one shared optional Boolean theorem")
    path = stage / "WrongModel.lean"
    changed = text.replace(original, original.replace("Option.map id", "Option.map Bool.not"))
    path.write_text(changed)
    line = changed[:changed.index("SDKVal.sdk_option_bool api env")].count("\n") + 1
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(stage), str(ROOT / ".lake/build/lib/lean")]),
               GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1")
    log = stage / "wrong-model.log"
    with log.open("w") as stream:
        result = subprocess.run(["lake", "env", "lean", "--root=" + str(stage), path],
                                cwd=BRIDGE, env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=600)
    errors = log.read_text().split("error:", 2)
    require(result.returncode == 1 and len(errors) >= 2 and f"WrongModel.lean:{line}:" in errors[0]
            and "Type mismatch" in errors[1] and "sdk_option_bool" in errors[1] and "(Option.map not)" in errors[1],
            f"wrong model control inconclusive, inspect {log}")


if __name__ == "__main__":
    reject(Path(sys.argv[1]).resolve())
    print("changed Boolean projection rejected")
