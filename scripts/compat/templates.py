"""Build each starter against the local bridge and its primed dependencies."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BRIDGE = ROOT / "aeneas-bridge"


def build(template, dest):
    subprocess.run([sys.executable, ROOT / "scaffold/soroban-lean-init.py",
                    "--contract-name", "consumer", "--target-dir", dest,
                    "--template", template], check=True)
    lean = dest / "lean"
    config = lean / "lakefile.toml"
    original = config.read_text()
    # Test the checkout before publication. Keep the starter's actual build targets.
    config.write_text(original[:original.index("[[require]]")] +
                      '[[require]]\nname = "soroban_lean_aeneas"\npath = ' +
                      json.dumps(str(BRIDGE)) + "\n\n" + original[original.index("[[lean_lib]]"):])
    (lean / ".lake").mkdir()
    (lean / ".lake/packages").symlink_to((BRIDGE / ".lake/packages").resolve(strict=True))
    subprocess.run(["lake", "build"], cwd=lean, check=True,
                   env={**os.environ, "MATHLIB_NO_CACHE_ON_UPDATE": "1"})


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        for name in json.loads((ROOT / "baseline/consumers.json").read_text())["templates"]:
            build(name, Path(tmp) / name)
