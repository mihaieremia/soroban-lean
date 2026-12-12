"""Run from the repo root after building SorobanLean.Host.MlDsa. No network access."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

PIN = {
    "44": "0ca1b5df4575263e29b31fae7569a3da41df9a3b6fee56720a992d0cd1153b68",
    "65": "49ac366d76115eab56b7116f10d06e288e6f23fe6cfb90b26bfb2d731a8d1e02",
    "87": "e9e04216d4217265a5affba2568476d35742dbd8ffc9d4c23b3441334a08a224",
}


def check(paths):
    subprocess.run(["lake", "env", "lean", "--run", "tests/host/MlDsa.lean", *paths],
                   check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="run all 631 cases instead of 27")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    cargo = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    with tempfile.TemporaryDirectory() as root:
        paths = []
        for v, digest in PIN.items():
            name = f"wycheproof-0.7.0/src/data/mldsa_{v}_verify_test.json"
            for source in cargo.glob(f"registry/src/*/{name}"):
                raw = source.read_bytes()
                if hashlib.sha256(raw).hexdigest() == digest:
                    break
            else:
                raise SystemExit(f"Missing pinned {name} in local Cargo registry")
            for group in json.loads(raw)["testGroups"]:
                for case in group["tests"]:
                    if not args.all and case["tcId"] > 9:
                        continue
                    target = Path(root) / f"{v}-{case['tcId']}"
                    target.mkdir()
                    (target / "variant").write_text(v)
                    (target / "expected").write_text(case["result"])
                    (target / "pk").write_bytes(bytes.fromhex(group["publicKey"]))
                    for key in ("sig", "ctx", "msg"):
                        (target / key).write_bytes(bytes.fromhex(case.get(key, "")))
                    paths.append(target)
        if len(paths) != (631 if args.all else 27):
            raise SystemExit("Unexpected case count")
        jobs = min(args.jobs, len(paths))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(check, (paths[i::jobs] for i in range(jobs))))
        print(f"Passed all {len(paths)} selected Wycheproof ML-DSA cases")


if __name__ == "__main__":
    main()
