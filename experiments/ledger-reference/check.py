"""Rebuild the SDK guest and compare typed XDR results on the enforcing Rust host."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HOST = HERE.parent / "wasm" / "host30"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(value, message):
    if not value:
        raise ValueError(message)


def runner(out):
    """Reuse the pinned read-only footprint, budget, event and TTL checks."""
    out.mkdir()
    require(digest(HOST / "main.rs") == "8282c51614877cd652a3c97539fc0c9ffa6d431746cc6e7e9d6450869d011c33",
            "host runner changed")
    source = (HOST / "main.rs").read_text()
    for old, new in [
        ('"split"', '"remaining"'),
        ("vec![ScVal::U32(amount), ScVal::U32(requested)]", "Vec::<ScVal>::new()"),
        ("sequence_number: 100,", "sequence_number: amount,"),
        ("max_entry_ttl: 100000,", "max_entry_ttl: requested,"),
        ("min_persistent_entry_ttl: 4096,", "min_persistent_entry_ttl: 16,"),
    ]:
        require(source.count(old) == 1, "unexpected host runner template")
        source = source.replace(old, new)
    (out / "main.rs").write_text(source)
    shutil.copyfile(HOST / "Cargo.toml", out / "Cargo.toml")
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")


def check(out):
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="4", LEAN_NUM_THREADS="3")
    for key in ("CARGO_TARGET_DIR", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "LEAN_PATH", "SRBL_WASM"):
        env.pop(key, None)

    def run(cwd, *args, reject=False):
        result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, timeout=600)
        with (out / "replay.log").open("a") as log:
            print(*args, file=log)
            print(result.stdout, file=log)
        require((result.returncode != 0) == reject, f"unexpected exit from {args[0]}, see replay.log")
        return result.stdout.strip()

    guest = out / "guest"
    (guest / "src").mkdir(parents=True)
    for src, dst in [("guest.toml", "Cargo.toml"), ("guest.lock", "Cargo.lock"), ("Fixture.rs", "src/lib.rs")]:
        shutil.copyfile(HERE / src, guest / dst)
    run(guest, "stellar", "contract", "build", "--locked", "--optimize=false", "--out-dir", "wasm")
    wasm = guest / "wasm/inventory.wasm"
    pin = digest(wasm)
    require(pin == "757fc2ec5ca9b9bdb8fcead1aaa549668eec791f108c29447e3e52270bfb7368", "guest rebuild differs")
    run(out, "wasm-tools", "validate", wasm)
    run(ROOT, "lake", "build", "SorobanLean.Host.LedgerImport", "SorobanLean.Wasm.CheckedArithmetic")
    env["SRBL_WASM"] = str(wasm)
    proof = HERE / "Remaining.lean"
    run(ROOT, "lake", "env", "lean", proof)

    # A well-typed i32.add in place of i32.sub must break the compiled proof.
    changed = bytearray(wasm.read_bytes())
    require(changed[115] == 107, "unexpected subtraction offset")
    changed[115] = 106
    control = out / "changed.wasm"
    control.write_bytes(changed)
    run(out, "wasm-tools", "validate", control)
    env["SRBL_WASM"] = str(control)
    rejected = run(ROOT, "lake", "env", "lean", proof, reject=True)
    require("definitional" in rejected or "definitionally" in rejected, "unexpected control diagnostic")
    del env["SRBL_WASM"]

    host = out / "host"
    runner(host)
    run(host, "cargo", "build", "--offline", "--locked")
    rows = []
    for sequence in [1, 100, 9999]:
        for ttl in [10000, 10001, 100000, 2**32 - sequence]:
            raw = run(host, "target/debug/srbl-host30", wasm, str(sequence), str(ttl))
            version, protocol, subject, seq, limit, xdr, cpu, memory = raw.split()
            require([version, protocol, subject, seq, limit] ==
                    ["30.0.1", "30", pin, str(sequence), str(ttl)], "wrong host or subject")
            require(xdr == f"00000003{ttl-1:08x}", "unexpected ScVal U32")
            rows.append(dict(sequence=sequence, ttl=ttl, xdr=xdr, cpu=int(cpu), memory=int(memory)))
    require(digest(wasm) == pin, "guest changed")
    result = dict(status="checked_under_assumptions", production_correspondence="open",
                  wasm_sha256=pin, proof_sha256=digest(proof), rust_sha256=digest(guest / "src/lib.rs"),
                  import_order=["x.3", "x.8"], export="remaining", changed_subtraction="rejected",
                  observations=rows, host="30.0.1", sdk="30.0.0")
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
