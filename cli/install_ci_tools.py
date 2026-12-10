"""Install the pinned Linux x86-64 binaries for the CLI acceptance job."""

import argparse
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import tarfile


def unpack_asset(root, name, spec):
    archive = root / f"{name}.tar.gz"
    subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--retry", "3",
                    "--max-time", "180", "--output", archive, spec["url"]], check=True)
    with archive.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    if actual != spec["sha256"]:
        raise ValueError(f"{name} archive checksum mismatch: {actual}")
    dest = root / name
    dest.mkdir()
    with tarfile.open(archive, "r:gz") as bundle:
        bundle.extractall(dest, filter="data")
    return dest


def executable(folder, name):
    hits = [path for path in folder.rglob(name) if path.is_file() and path.stat().st_mode & 0o111]
    if len(hits) != 1:
        raise ValueError(f"expected exactly one {name} executable in {folder}, got {hits}")
    return hits[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("this installer is for the Linux x86-64 CI job")
    root = args.destination.resolve()
    root.mkdir(parents=True, exist_ok=False)
    spec = json.loads(Path(__file__).with_name("compatibility.json").read_text())["ci_linux_x86_64"]
    stellar = executable(unpack_asset(root, "stellar", spec["stellar"]), "stellar")
    aeneas_dir = unpack_asset(root, "aeneas", spec["aeneas"])
    aeneas = executable(aeneas_dir, "aeneas")
    if executable(aeneas_dir, "charon").parent != aeneas.parent:
        raise ValueError("the Aeneas archive must place both tools in one directory")
    print(json.dumps({"stellar_bin": str(stellar.parent), "aeneas_home": str(aeneas.parent),
                      "rust": spec["rust"]}))


if __name__ == "__main__":
    main()
