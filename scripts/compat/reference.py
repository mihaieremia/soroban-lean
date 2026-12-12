"""Compare the Lean ScVal and SHA-256 models with independent byte results."""

from base64 import b64decode
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]


def main():
    pinned = json.loads((ROOT / "cli/compatibility.json").read_text())
    stellar = pinned["ci_linux_x86_64"]["stellar"]["version"]
    versions = subprocess.check_output(["stellar", "--version"], text=True).splitlines()
    if [v.split()[:2] for v in versions[:2]] != [["stellar", stellar], ["stellar-xdr", "30.0.0"]]:
        sys.exit(f"Expected stellar {stellar} and stellar-xdr 30.0.0, got {versions}")
    result = subprocess.run(["lake", "env", "lean", "--run", "scripts/compat/reference.lean"],
                            cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        sys.exit(result.stdout or "Lean reference checks failed")
    seen = set()
    for line in result.stdout.splitlines():
        if not line.startswith("SCVAL\t"):
            print(line)
            continue
        _, value, encoded, hashed = line.split("\t")
        output = subprocess.check_output(["stellar", "xdr", "encode", "--type", "ScVal"],
                                         input=value, text=True)
        reference = b64decode(output.strip(), validate=True)
        if bytes(json.loads(encoded)) != reference:
            sys.exit(f"ScVal encoding mismatch for {value}")
        if bytes(json.loads(hashed)) != sha256(reference).digest():
            sys.exit(f"SHA-256 mismatch for {value}")
        seen.add(value)
    if len(seen) != 19:
        sys.exit(f"Expected 19 distinct reference cases, got {len(seen)}")
    print(f"{versions[1]} and hashlib.sha256 matched all {len(seen)} inputs.")


if __name__ == "__main__":
    main()
