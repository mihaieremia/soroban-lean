"""Compile each declared example SDK and shim feature combination."""
from itertools import combinations
from pathlib import Path
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def check(manifest):
    metadata = subprocess.check_output(["cargo", "metadata", "--no-deps", "--format-version", "1",
                                        "--manifest-path", manifest])
    package, = json.loads(metadata)["packages"]
    features = sorted(set(package["features"]) - {"default"})
    for n in range(len(features) + 1):
        for selected in combinations(features, n):
            print(package["name"], selected, flush=True)
            subprocess.run(["cargo", "check", "--quiet", "--lib", "--manifest-path", manifest,
                            "--no-default-features", "--features", ",".join(selected)], check=True)


if __name__ == "__main__":
    for example in ("fee-split", "storage-contract"):
        for crate in ("aeneas", "contract"):
            check(ROOT / "examples" / example / crate / "Cargo.toml")
