"""Resolve a primed Lake project's tool paths once per verification job."""
import json
import os
from pathlib import Path
import subprocess
import sys


# Ask Lake for the selected toolchain and library search paths. Never write
# the environment to an artifact or pass arbitrary environment data via argv.
_PATHS = ("PATH", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_GITHASH",
          "LEAN", "LEAN_AR", "ELAN", "ELAN_HOME", "ELAN_TOOLCHAIN", "LAKE",
          "LAKE_HOME", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH")
_QUERY = ("import json,os; print(json.dumps({k:os.environ[k] for k in "
          + repr(_PATHS) + " if k in os.environ}))")


def resolve(cwd: Path, env=None):
    """Return a command prefix and env for fresh Lean processes in this project."""
    fallback = (["lake", "env", "lean"], env)
    if not (cwd / "lakefile.toml").is_file() or not sys.executable:
        return fallback
    try:
        proc = subprocess.run(["lake", "env", sys.executable, "-I", "-S", "-c", _QUERY],
                              cwd=cwd, env=env, capture_output=True, timeout=30)
        if proc.returncode:
            return fallback
        paths = json.loads(proc.stdout)
        if not (isinstance(paths, dict) and paths.keys() <= set(_PATHS)
                and all(isinstance(s, str) for s in paths.values())
                and paths.get("LEAN_PATH") and paths.get("PATH") and paths.get("LEAN_SYSROOT")):
            return fallback
        return ["lean"], dict(os.environ if env is None else env, **paths)
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return fallback


def check(run, project, args, log, timeout, context=None):
    """Keep normal Lake invocation for one-off checks and independent replay."""
    if context is None:
        run(["lake", "env", "lean", *args], project, log, timeout=timeout)
    else:
        command, env = context
        run([*command, *args], project, log, timeout=timeout, env=env)
