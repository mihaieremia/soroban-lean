#!/usr/bin/env python3
"""Compare SDK authorization with a pinned enforcing-mode host and Lean."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from test_vm import MAX_SMALL_U64, MAX_U64, ROOT, run_json


SOURCE = "source"
OTHER = "other"
FIRST_OBJECT_U64 = MAX_SMALL_U64 + 1
DENIED = {"status": "error", "kind": "Auth", "code": "InvalidAction"}


@dataclass(frozen=True)
class Call:
    label: str
    export: str
    actor: str
    grant: str
    args: tuple[int, ...]
    expected: int | None

    def wire(self, wasm):
        return ("--auth", wasm.resolve(), self.export, self.actor, self.grant, *self.args)

    def result(self):
        if self.expected is None:
            return DENIED
        return {"status": "ok", "value": str(self.expected)}


CASES = (
    Call("matching full root", "check", SOURCE, "check:source,41", (41,), 41),
    Call("no source grant", "check", SOURCE, "-", (41,), None),
    Call("wrong root function", "check", SOURCE, "check_twice:source,41", (41,), None),
    Call("wrong full argument", "check", SOURCE, "check:source,42", (41,), None),
    Call("wrong full address argument", "check", SOURCE, "check:other,41", (41,), None),
    Call("wrong full argument order", "check", SOURCE, "check:41,source", (41,), None),
    Call("wrong full argument type", "check", SOURCE, "check:41,41", (41,), None),
    Call("wrong full argument count", "check", SOURCE, "check:source", (41,), None),
    Call("different authorizing account", "check", OTHER, "check:other,41", (41,), None),
    Call("inline U64 boundary", "check", SOURCE, f"check:source,{MAX_SMALL_U64}",
         (MAX_SMALL_U64,), MAX_SMALL_U64),
    Call("object U64 in full root", "check", SOURCE, f"check:source,{FIRST_OBJECT_U64}",
         (FIRST_OBJECT_U64,), FIRST_OBJECT_U64),
    Call("matching projected root", "project", SOURCE, "project:41", (41, 42), 41),
    Call("different ignored argument", "project", SOURCE, "project:41", (41, MAX_U64), 41),
    Call("wrong projected argument", "project", SOURCE, "project:42", (41, 42), None),
    Call("full frame in place of projection", "project", SOURCE, "project:source,41,42",
         (41, 42), None),
    Call("empty projection grant", "project", SOURCE, "project:", (41, 42), None),
    Call("no projection grant", "project", SOURCE, "-", (41, 42), None),
    Call("projection with different authorizing account", "project", OTHER, "project:41",
         (41, 42), None),
    Call("object U64 in projection", "project", SOURCE, f"project:{MAX_U64}", (MAX_U64, 0),
         MAX_U64),
    Call("single root reused in one frame", "check_twice", SOURCE, "check_twice:source,41",
         (41,), None),
    Call("two matching roots in one frame", "check_twice", SOURCE,
         "check_twice:source,41|check_twice:source,41", (41,), 41),
    Call("only one matching root in one frame", "check_twice", SOURCE,
         "check_twice:source,41|check_twice:source,42", (41,), None),
)


def check_result(binary, wasm, case):
    result = run_json(binary, *case.wire(wasm))
    expected = case.result()
    if any(result.get(field) != value for field, value in expected.items()):
        raise ValueError(f"{binary.name}: expected {expected!r}, got {result!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled auth-guard fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    expected_version = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"could not verify oracle provenance: {error}\n")
    if version != expected_version:
        parser.exit(1, f"oracle provenance differs from the pinned host: {version!r}\n")

    for case in CASES:
        try:
            for runner in (args.oracle, args.lean):
                check_result(runner, args.wasm, case)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{case.label}: {detail or error}\n")
    print(f"Lean and the pinned host matched {len(CASES)} enforcing authorization cases")


if __name__ == "__main__":
    main()
