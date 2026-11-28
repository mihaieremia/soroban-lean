#!/usr/bin/env python3
"""Compare seeded SDK PRNG results with the pinned Protocol 30 host."""

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

from test_int256 import ok, typed
from test_vm import MAX_U64, ROOT, run_json


ZERO_SEED = bytes(32).hex()
REJECTION_SEED = "01" * 32
LOCAL_SEED = bytes(range(32)).hex()
UNEXPECTED_SIZE = {"status": "error", "kind": "Value", "code": "UnexpectedSize"}
INVALID_RANGE = {"status": "error", "kind": "Value", "code": "InvalidInput"}


def ok_vec(values):
    return {"status": "ok", "type": "vec", "value": values}


def run_cases(oracle, lean, wasm):
    total = 0

    def compare(export, *args, seed=ZERO_SEED, expected=None):
        nonlocal total
        wire = ("--prng", seed, wasm.resolve(), export, *args)
        native = run_json(oracle, *wire)
        if expected is not None and native != expected:
            raise ValueError(f"oracle {export}{args}: expected {expected!r}, got {native!r}")
        if lean is not None:
            observed = run_json(lean, *wire)
            if observed != native:
                raise ValueError(f"Lean {export}{args}: expected {native!r}, got {observed!r}")
        total += 1
        return native

    def draw(length, seed=ZERO_SEED, expected=None):
        return compare("draw_bytes", typed("u32", length), seed=seed, expected=expected)

    def bounds(export, low, high, **kwargs):
        return compare(export, typed("u64", low), typed("u64", high), **kwargs)

    def require(condition, message):
        if not condition:
            raise ValueError(message)

    baseline = bytes.fromhex(draw(320)["value"])
    require(len(baseline) == 320, "oracle returned the wrong baseline byte count")
    for length in (0, 1, 3, 4, 5, 63, 64, 65, 255, 256, 257):
        draw(length, expected=ok("bytes", baseline[:length].hex()))

    # A byte request consumes whole u32 words. Empty draws consume nothing.
    def word(stream, offset):
        return str(int.from_bytes(stream[offset:offset + 8], "little"))

    def value(kind, payload):
        return {"type": kind, "value": payload}

    compare("mixed", expected=ok_vec([
        value("bytes", baseline[:1].hex()), value("bytes", ""),
        value("u64", word(baseline, 4)), value("bytes", baseline[12:65].hex()),
        value("u64", word(baseline, 68)),
    ]))

    local_args = (typed("bytes", LOCAL_SEED), typed("u32", 65))
    reseeded = compare("reseed", *local_args)
    require(reseeded != ok("bytes", baseline[:65].hex()), "reseed left the base stream intact")
    compare("reseed", *local_args, seed=REJECTION_SEED, expected=reseeded)
    compare("reset", local_args[0], expected=ok_vec([
        value("bytes", reseeded["value"]), value("bytes", reseeded["value"]),
    ]))
    for length in (0, 31, 33):
        compare("reseed", typed("bytes", "ab" * length), typed("u32", 1),
                expected=UNEXPECTED_SIZE)

    bounds("range", 0, MAX_U64, expected=ok("u64", word(baseline, 0)))
    for endpoint in (0, 19, MAX_U64):
        bounds("range", endpoint, endpoint, expected=ok("u64", endpoint))
    bounds("range_then_word", MAX_U64, MAX_U64, expected=ok_vec([
        value("u64", str(MAX_U64)), value("u64", word(baseline, 8)),
    ]))
    bounds("range", 8, 7, expected=INVALID_RANGE)

    # This seed rejects the first two draws for 0..=2**63. The following raw
    # draw must start at byte 24, after two rejections and one accepted sample.
    rejection_stream = bytes.fromhex(draw(32, seed=REJECTION_SEED)["value"])
    require(rejection_stream != baseline[:32], "distinct base seeds produced the same stream")
    bounds("range_then_word", 0, 1 << 63, seed=REJECTION_SEED, expected=ok_vec([
        value("u64", "5177761192556750855"), value("u64", word(rejection_stream, 24)),
    ]))

    nested = [
        ("u32:3", value("u32", "3")),
        ('vec:["symbol:item","bytes:00ff"]',
         value("vec", [value("symbol", "item"), value("bytes", "00ff")])),
        ("bool:false", value("bool", "false")),
        ("u32:3", value("u32", "3")),
    ]
    large = [(typed("u32", index), value("u32", str(index))) for index in range(260)]
    for items in ([], nested[:1], nested, large):
        shuffled = compare("shuffle", typed("vec", json.dumps([wire for wire, _ in items])))
        original, permuted, next_word = shuffled["value"]
        expected = [item for _, item in items]
        require(original == value("vec", expected), "shuffle changed its input vector")
        require(
            Counter(map(json.dumps, permuted["value"])) == Counter(map(json.dumps, expected)),
            "shuffle changed the input values or their multiplicities",
        )
        if len(items) <= 1:
            require(permuted == original and next_word == value("u64", word(baseline, 0)),
                    "empty or singleton shuffle changed the vector or consumed PRNG output")
        else:
            require(permuted != original, f"fixture shuffle did not reorder {len(items)} items")

    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled SDK PRNG fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    expected_version = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != expected_version:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        imports = run_json(args.lean, "--inspect", args.wasm.resolve())["imports"]
        actual = {(entry["module"], entry["field"]) for entry in imports}
        prng_imports = (target for target in inventory["targets"]
                        if target.get("module") == "prng" and target["eligible"])
        for target in prng_imports:
            if tuple(target["import"]) not in actual:
                raise ValueError(f"fixture does not import {target['id']}")
        count = run_cases(args.oracle, args.lean, args.wasm)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {count} SDK PRNG cases")


if __name__ == "__main__":
    main()
