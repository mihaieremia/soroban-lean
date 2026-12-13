"""Fresh enforcing-host calls and decoded Lean observations of persistent structured maps."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GUEST = HERE.parent / "ledger-reference"
HOST = HERE.parent / "wasm" / "host30"
ARTIFACT = "75386c456b1d74a04316fcb262f30f59d34d9cae6854af681e79cb0f8e4ff06f"
CALLS = ["edit 4 7", "read 4 -", "edit 9 2", "reject 4 99", "read 4 -",
         "edit 4 4294967295", "read 9 -", "erase 9 -", "read 9 -", "read 4 -",
         "erase 4 -", "read 4 -"]


def require(cond, reason):
    if not cond:
        raise ValueError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decode(raw):
    header, *rows = raw.splitlines()
    require(header == "30.0.1 30 " + ARTIFACT and len(rows) == len(CALLS), "host, artifact or count changed")
    result = []
    for expected, line in zip(CALLS, rows):
        name, key, count, value, stored, ttl = line.split()
        require(f"{name} {key} {count}" == expected, "different invocation")
        if name == "reject":
            require((value, stored, ttl) == ("rejected", "-", "-"), "expected rollback")
            result.append(([], []))
        else:
            require(ttl == "4195" and (stored == "-") == (name == "read"), "unexpected write or TTL")
            result.append((list(bytes.fromhex(value)), [] if stored == "-" else list(bytes.fromhex(stored))))
    return result


def compare(rows):
    proof = (HERE / "Observe.lean").read_text()
    data = ",\n".join(f"({ret}, {cell})" for ret, cell in rows)
    return proof + f"\nopen Registry\ndef observed : List Row := [\n{data}]\n" + (
        "#guard trace initial calls == some observed\n")


def check(out):
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="4", LEAN_NUM_THREADS="3")
    for key in ("CARGO_TARGET_DIR", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "LEAN_PATH"):
        env.pop(key, None)

    def run(cwd, *args, reject=False):
        result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, timeout=600)
        with (out / "replay.log").open("a") as log:
            print(*args, file=log)
            print(result.stdout, file=log)
        require((result.returncode != 0) == reject, f"unexpected exit from {args[0]}, see replay.log")
        return result.stdout.strip()

    guest, host = out / "guest", out / "host"
    (guest / "src").mkdir(parents=True)
    host.mkdir()
    for src, dst in [(GUEST / "guest.toml", guest / "Cargo.toml"), (GUEST / "guest.lock", guest / "Cargo.lock"),
                     (HERE / "Fixture.rs", guest / "src/lib.rs"), (HERE / "main.rs", host / "main.rs"),
                     (HOST / "Cargo.toml", host / "Cargo.toml"), (HOST / "host.lock", host / "Cargo.lock")]:
        shutil.copyfile(src, dst)
    run(guest, "stellar", "contract", "build", "--locked", "--optimize=false", "--out-dir", "wasm")
    wasm = guest / "wasm/inventory.wasm"
    require(digest(wasm) == ARTIFACT, "unexpected artifact")
    run(out, "wasm-tools", "validate", wasm)
    run(host, "cargo", "build", "--offline", "--locked")
    raw = run(host, "target/debug/srbl-host30", wasm)
    rows = decode(raw)
    (out / "observed.txt").write_text(raw + "\n")
    run(ROOT, "lake", "build", "SorobanLean.SDK.StoredMap", "SorobanLean.SDK.StructCodec",
        "SorobanLean.Host.ScValEncode")
    src = out / "Observed.lean"
    src.write_text(compare(rows))
    run(ROOT, "lake", "env", "lean", "--root", out, src)
    for label, i, j in [("cell", 2, 1), ("read_after_rollback", 4, 0)]:
        rows[i][j][-1] ^= 1
        control = out / (label + ".lean")
        control.write_text(compare(rows))
        message = run(ROOT, "lake", "env", "lean", "--root", out, control, reject=True)
        require("trace initial calls == some observed" in message and "did not evaluate to" in message, "unexpected negative control failure")
        rows[i][j][-1] ^= 1
    require(digest(wasm) == ARTIFACT, "artifact changed")
    result = dict(status="sampled_agreement", correspondence="open", wasm_sha256=ARTIFACT,
                  host="30.0.1", sdk="30.0.0", calls=len(rows), writes=sum(bool(m) for _, m in rows),
                  rejected_calls=1, controls=2, evidence_sha256=digest(src),
                  assumptions=["Single fixed ledger sequence and footprint", "Decoded map and record operations",
                               "The invocation driver and Lean trace represent the same fixed calls"])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
