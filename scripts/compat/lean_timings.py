"""Measure library builds on fresh project caches with third-party dependencies primed."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]


def measure():
    with tempfile.TemporaryDirectory() as scratch:
        results = {}
        for folder, library in [(".", "SorobanLean"), ("aeneas-bridge", "SorobanLeanAeneas")]:
            source, dest = ROOT / folder, Path(scratch) / folder
            shutil.copytree(source / library, dest / library)
            for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", library + ".lean"):
                shutil.copyfile(source / name, dest / name)
            if folder == "aeneas-bridge":
                (dest / ".lake").mkdir()
                packages = (source / ".lake/packages").resolve(strict=True)
                (dest / ".lake/packages").symlink_to(packages, target_is_directory=True)
            for mode in ("cold", "warm"):
                start = time.monotonic()
                subprocess.run(["lake", "build"], cwd=dest, check=True, stdout=subprocess.DEVNULL)
                results[f"{library}_{mode}"] = round(time.monotonic() - start, 2)
        return results


if __name__ == "__main__":
    print(json.dumps(measure()))
