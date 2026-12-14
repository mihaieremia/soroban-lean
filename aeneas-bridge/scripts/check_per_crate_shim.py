#!/usr/bin/env python3
"""Extract two contracts through per-crate shim manifests and import both Lean outputs.

Usage (offline, with the pinned release unpacked):
    AENEAS_HOME=/path/to/aeneas-release python3 scripts/check_per_crate_shim.py
"""
from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


BRIDGE = Path(__file__).resolve().parent.parent
FIXTURE = BRIDGE / "rust" / "per-crate-shim-fixture"
CASES = (
    ("ShimA", "audit-a", "fixture_a_soroban_sdk_aeneas_shim"),
    ("ShimB", "audit-b", "fixture_b_soroban_sdk_aeneas_shim"),
)


def main() -> int:
    home = Path(os.environ.get("AENEAS_HOME", ""))
    charon, aeneas = home / "charon", home / "aeneas"
    if not charon.is_file() or not aeneas.is_file():
        print("set AENEAS_HOME to the unpacked Aeneas release", file=sys.stderr)
        return 2
    env = {**os.environ, "RUSTC_WRAPPER": ""}
    with tempfile.TemporaryDirectory() as tmp_name:
        tmp = Path(tmp_name)
        lean = tmp / "lean"
        for namespace, crate, shim in CASES:
            llbc = tmp / f"{crate}.llbc"
            subprocess.run(
                [str(charon), "cargo", "--preset=aeneas", "--dest-file", str(llbc)],
                cwd=FIXTURE / crate, env=env, check=True,
            )
            subprocess.run(
                [str(aeneas), "-backend", "lean", "-abort-on-error", "-dest", str(lean),
                 "-subdir", namespace, "-namespace", namespace, "-split-files", str(llbc)],
                env=env, check=True, stdout=subprocess.DEVNULL,
            )
            generated = lean / namespace
            shutil.copyfile(generated / "TypesExternal_Template.lean",
                            generated / "TypesExternal.lean")
            funs = (generated / "Funs.lean").read_text()
            if (f"{shim}.Env" not in funs or
                    re.search(r"(?<![A-Za-z0-9_])soroban_sdk_aeneas_shim\.Env", funs)):
                raise RuntimeError(f"{crate}: external Env did not use its wrapper crate name")

        both = lean / "Both.lean"
        both.write_text(
            "import ShimA.Funs\n"
            "import ShimB.Funs\n"
            "open Aeneas Aeneas.Std Result\n"
            "#check fixture_a_soroban_sdk_aeneas_shim.Env\n"
            "#check fixture_b_soroban_sdk_aeneas_shim.Env\n"
            "example (env : fixture_a_soroban_sdk_aeneas_shim.Env) : "
            "ShimA.use_env env = ok 1#u32 := rfl\n"
            "example (env : fixture_b_soroban_sdk_aeneas_shim.Env) : "
            "ShimB.use_env env = ok 2#u32 := rfl\n"
        )
        lake_path = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], cwd=BRIDGE, text=True
        ).strip()
        lean_bin = subprocess.check_output(
            ["lake", "env", "which", "lean"], cwd=BRIDGE, text=True
        ).strip()
        lean_env = {**env, "LEAN_PATH": f"{lean}:{lake_path}"}
        for namespace, _, _ in CASES:
            for name in ("TypesExternal", "Types", "Funs"):
                source = lean / namespace / f"{name}.lean"
                subprocess.run([lean_bin, str(source), "-o", str(source.with_suffix(".olean"))],
                               cwd=lean, check=True, env=lean_env)
        subprocess.run([lean_bin, str(both)], cwd=lean, check=True, env=lean_env)
    print("per-crate shim: two distinct SDK namespaces coexist in one Lean import")
    return 0


if __name__ == "__main__":
    sys.exit(main())
