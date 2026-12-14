"""Subprocess execution and evidence shared by verification, scan and suite runs."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


AENEAS = "nightly-2026.11.12-0d21a9e"
CHARON = "454586e9b770231e66d2062993e632dfc06463e2"
AENEAS_RELEASE = f"https://github.com/AeneasVerif/aeneas/releases/tag/{AENEAS}"


class CheckError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CheckError(message)


def run(args, cwd, log=None, env=None, timeout=None):
    args = list(map(str, args))
    if log is None:
        p = subprocess.run(args, cwd=cwd, text=True, capture_output=True, env=env, timeout=timeout)
        if p.returncode:
            raise CheckError(f"{args[0]} exited {p.returncode}: {p.stderr.strip()}")
        return p.stdout
    with log.open("w") as stream:
        p = subprocess.run(args, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, env=env, timeout=timeout)
    require(p.returncode == 0, f"{Path(args[0]).name} exited {p.returncode}. See {log}")


def binaries():
    directory = os.environ.get("AENEAS_HOME")
    return tuple(str(Path(directory).expanduser().resolve() / b) if directory else b
                 for b in ("charon", "aeneas"))


def doctor(cwd=None, only=None):
    charon, aeneas = binaries()
    probes = {"cargo": ["cargo", "--version"], "stellar": ["stellar", "--version"],
              "lake": ["lake", "--version"], "charon": [charon, "version"],
              "aeneas": [aeneas, "-version"]}
    result = {}
    for tool, cmd in probes.items():
        if only is not None and tool not in only:
            continue
        try:
            version = run(cmd, cwd or Path.cwd()).strip()
            expected = {"aeneas": AENEAS, "charon": CHARON}.get(tool)
            result[tool] = {"ok": expected is None or expected in version, "version": version}
            if expected:
                result[tool]["expected"] = expected
        except (OSError, CheckError) as e:
            result[tool] = {"ok": False, "error": str(e)}
        if tool in ("charon", "aeneas"):
            result[tool]["release"] = AENEAS_RELEASE
    return result


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_inputs(lean):
    """Fingerprint project Lean sources and configuration apart from the Lake cache."""
    retained = {}
    configs = {"lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"}
    for folder, dirs, names in os.walk(lean):
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d not in {"generated", "target"})
        for name in sorted(names):
            if name in configs or (name.endswith(".lean") and not name.endswith("_Template.lean")):
                path = Path(folder) / name
                retained[path.relative_to(lean).as_posix()] = digest(path)
    return retained


def commit_info(root):
    try:
        return {"commit": run(["git", "rev-parse", "HEAD"], root).strip(),
                "dirty": bool(run(["git", "status", "--porcelain"], root).strip())}
    except (OSError, CheckError):
        return None


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


class Stages:
    """A stage passes only after both the command and its evidence checks succeed."""

    def __init__(self, report, output, label="srbl", timeout=None):
        self.items = report["stages"]
        self.output = output
        self.label = label
        self.timeout = timeout

    def check(self, name, work):
        print(f"{self.label}: {name}", file=sys.stderr, flush=True)
        item = {"name": name, "status": "failed"}
        self.items.append(item)
        work()
        item["status"] = "passed"

    def command(self, name, argv, cwd, check=None, env=None):
        def execute():
            log = self.output / f"{name}.log"
            run(argv, cwd, log, env=env, timeout=self.timeout)
            if check:
                check(log)

        self.check(name, execute)
