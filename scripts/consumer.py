"""Install a pinned local wheel and run one fresh offline srbl check.

Usage: python3 -I scripts/consumer.py WHEEL [srbl check options]
Set SRBL_WHEEL_SHA256 independently. For release checks, set SRBL_REVIEW_SHA256
and pass --review. Use --technical only for unsigned development checks.
"""
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import venv


def main(args):
    if not args or args[0] in ("--help", "-h"):
        print(__doc__, file=sys.stderr)
        return 0 if args else 2
    wheel = Path(args[0])
    pin = os.environ.get("SRBL_WHEEL_SHA256", "")
    if not re.fullmatch(r"[a-f0-9]{64}", pin):
        raise ValueError("set SRBL_WHEEL_SHA256 to the approved lowercase wheel digest")
    if not wheel.name.startswith("srbl-") or wheel.suffix != ".whl":
        raise ValueError("expected a local srbl wheel")
    data = wheel.read_bytes()
    if sha256(data).hexdigest() != pin:
        raise ValueError("wheel differs from SRBL_WHEEL_SHA256")
    with TemporaryDirectory(prefix="srbl-consumer-") as tmp:
        # Install exactly the bytes checked, even if the original path changes.
        local = Path(tmp) / wheel.name
        local.write_bytes(data)
        env = Path(tmp) / "env"
        venv.create(env, with_pip=True)
        python = env / "bin/python"
        subprocess.run([python, "-I", "-m", "pip", "--isolated", "install", "--no-index",
                        "--no-deps", local], check=True, stdout=sys.stderr)
        return subprocess.run([python, "-I", "-m", "srbl", "check", "--offline", "--json",
                               *args[1:]], env=dict(os.environ, PIP_NO_INDEX="1")).returncode


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"consumer setup failed: {error}", file=sys.stderr)
        sys.exit(2)
