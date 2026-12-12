#!/usr/bin/env python3
"""Compatibility entry point for srbl init --template."""
from pathlib import Path
import shutil
import subprocess
import sys


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    command = [sys.executable, root / "cli/srbl.py", "init", "--template", "minimal"]
    if shutil.which("git"):
        revision = subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, capture_output=True, text=True)
        if revision.returncode == 0:
            command.extend(["--soroban-lean-rev", revision.stdout.strip()])
    sys.exit(subprocess.call([*command, *sys.argv[1:]]))
