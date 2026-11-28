#!/usr/bin/env python3
"""Check the base and frame PRNG streams around a caught child failure."""

import argparse
import json
from pathlib import Path
import subprocess

from test_linked_contracts import byte_value, check_sequence, success
from test_vm import ROOT, run_json


def cases(first, second, next_in_frame):
    for step, expected in (
        ("draw@", first),
        ("after@callee,symbol:burn", second),
        ("after@callee,symbol:draw", second),
        ("after@callee,symbol:missing", first),
        ("after@callee,symbol:__reserved", first),
        ("after@self,symbol:burn", first),
        ("continue@callee,symbol:burn", next_in_frame),
        ("continue@callee,symbol:missing", next_in_frame),
    ):
        yield step, {"result": success(byte_value(expected)), "events": []}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    # Recorded from the pinned host with the seed reset before each invocation.
    expected_streams = {
        "00" * 32: ("524ee29b", "3a350933", "9c71075e"),
        "01" * 32: ("90a4c03d", "5da8b751", "61753194"),
    }
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        count = 0
        for seed, expected in expected_streams.items():
            vectors = list(cases(*expected))
            for runner in (args.oracle, args.lean):
                check_sequence(runner, args.wasm, args.wasm, vectors, options=("--seed", seed))
            count += len(vectors)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {count} linked PRNG steps")


if __name__ == "__main__":
    main()
