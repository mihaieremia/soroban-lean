"""Fresh offline storage proof and enforcing protocol-30 host replay of its exact artifact."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROJECT = ROOT / "examples/storage-contract"
HOST = HERE.parent / "host30"
VALUES = (10, 20, 0, 2**32 - 1)
WASM = "contract/target/wasm32v1-none/release/storage_contract.wasm"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def read(path):
    return json.loads(path.read_bytes())


def write(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def parse(raw, digest):
    header, *lines = raw.splitlines()
    require(header.split() == ["30.0.1", "30", digest], "wrong host or Wasm bytes")
    void = struct.pack(">I", 1).hex()

    def word(v):
        return struct.pack(">II", 3, v).hex()

    # ContractEvent(V0, Some(07...07), Contract, V0([Symbol(LIMIT)], U32(42))).
    event = (struct.pack(">II", 0, 1) + bytes([7] * 32) + struct.pack(">IIIII", 1, 0, 1, 15, 5)
             + b"LIMIT\0\0\0").hex() + word(42)
    expected = [f"get_limit - {void} - 0 -"]
    for v in VALUES:
        expected += [f"set_limit {v} {void} {word(v)} 4195 -", f"get_limit - {word(v)} - 4195 -"]
    expected += ["announce_limit 42 denied - - -", f"announce_limit 42 {void} - - {event}",
                 f"get_limit - {word(VALUES[-1])} - 4195 -"]
    require(lines == expected, "different call sequence, return, stored value, TTL, authorization or event")
    return [dict(zip(("endpoint", "input", "return_xdr", "stored_xdr", "live_until", "event_xdr"),
                     line.split(), strict=True)) for line in lines]


def compare_trace(rows, trace):
    calls = []
    for row in rows[:5]:
        raw = bytes.fromhex(row["return_xdr"])
        result = None if len(raw) == 4 else int.from_bytes(raw[4:], "big")
        args = [] if row["input"] == "-" else [int(row["input"])]
        calls.append(dict(endpoint=row["endpoint"], args=args, result=result))
    require(json.dumps(calls, sort_keys=True) == json.dumps(trace, sort_keys=True),
            "different SDK 28 Wasm test trace")


def observations(rows, *, control=False):
    samples = []
    for i in range(len(VALUES)):
        put, get = rows[1 + 2*i:3 + 2*i]
        status = list(bytes.fromhex(put["return_xdr"]))
        stored = list(bytes.fromhex(put["stored_xdr"]))
        read_back = list(bytes.fromhex(get["return_xdr"]))
        if control and not i:
            read_back[-1] ^= 1
        samples.append(f'({int(put["input"])}#u32, {status}, {stored}, {read_back})')
    return """import Correspondence
open Aeneas Aeneas.Std SorobanLeanAeneas Storage30

set_option maxRecDepth 4096 in
theorem storage_trace (s : EnvState)
    (writable : ∀ slot, s.ctx.storage.footprint slot = some .readWrite) :
    Matches s [""" + ",\n      ".join(samples) + """] := by
  apply match_of_bytes _ _ s writable
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  unfold Encoded wire
  simp only [SorobanLean.Host.ScValEncode.encode, SorobanLean.Host.ScValEncode.appendValue]
  repeat' apply And.intro
  all_goals rfl

#emit_soroban_theorem_type storage_trace
#assert_module_standard_axioms
"""


def check(out, cli):
    env = dict(os.environ, CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "CARGO_TARGET_DIR", "PYTHONPATH"):
        env.pop(key, None)

    def run(label, cmd, cwd=ROOT, *, negative=False, **extra):
        log = out / (label + ".log")
        with log.open("w") as stream:
            result = subprocess.run(cmd, cwd=cwd, env={**env, **extra}, stdout=stream, stderr=subprocess.STDOUT,
                                    timeout=900)
        if negative:
            require(result.returncode == 1 and "error:" in log.read_text(), "altered readback control failed")
        else:
            require(result.returncode == 0, f"{label} failed, inspect {log}")
        return log

    pins = read(HERE / "pins.json")
    for path, digest in pins["inputs"].items():
        require(sha(ROOT / path) == digest, f"changed replay input {path}")
    demo = out / "demo"
    run("demo", [cli, "demo", "storage", "--soroban-lean", ROOT, "--out", demo])
    project, verification = demo / "storage", demo / "verification"
    report = read(verification / "report.json")
    require(report["status"] == "passed" and not report["unmapped_endpoints"], "incomplete example")
    for name in ("contract/src/lib.rs", "contract/Cargo.toml", "contract/tests/wasm_endpoint.rs",
                 "srbl.json", "theorems.lock.json", "lean/StorageContractProof.lean"):
        require(sha(project / name) == sha(PROJECT / name), f"checkout differs from installed demo in {name}")
    require(report["theorem_type_sha256"] == read(PROJECT / "theorems.lock.json")["sha256"],
            "storage theorem types changed")
    artifact = project / WASM
    digest = sha(artifact)
    require(report["wasm_sha256"] == digest == pins["artifact"], "different verified artifact")
    require(sha(project / "contract/Cargo.lock") == pins["contract_lock"], "different SDK dependency lock")
    trace = verification / "wasm-trace.json"
    require(sha(trace) == report["wasm_trace"]["sha256"], "changed trace")
    with tempfile.TemporaryDirectory(prefix="storage-host30-") as work:
        crate = Path(work)
        for src, dst in [(HOST / "Cargo.toml", "Cargo.toml"), (HOST / "host.lock", "Cargo.lock"),
                         (HERE / "main.rs", "main.rs")]:
            shutil.copyfile(src, crate / dst)
        run("cargo", ["cargo", "build", "--frozen"], crate)
        binary = crate / "target/debug/srbl-host30"
        raw = run("host", [binary, artifact], crate)
        rows = parse(raw.read_text(), digest)
        binary_sha = sha(binary)
    compare_trace(rows, read(trace))
    write(out / "observations.json", rows)
    lean = project / "lean"
    source = out / "Observed.lean"
    altered = out / "Altered.lean"
    source.write_text(observations(rows))
    altered.write_text(observations(rows, control=True))
    compiler = ["lake", "env", "lean", "-s", "65536"]
    run("base", [*compiler, "-o", out / "StorageContractProof.olean", "StorageContractProof.lean"], lean)
    bridge = run("bridge", [*compiler, "--root", HERE, "-o", out / "Correspondence.olean",
                            HERE / "Correspondence.lean"], lean, LEAN_PATH=str(out))
    proof = run("checked", [*compiler, "--root", out, source], lean, LEAN_PATH=str(out))
    bad = run("altered", [*compiler, "--root", out, altered], lean, negative=True, LEAN_PATH=str(out))
    require("Tactic `rfl` failed" in bad.read_text(), "unrelated error in altered readback")
    types = [json.loads(line.split(" ", 1)[1]) for log in (bridge, proof)
             for line in log.read_text().splitlines() if line.startswith("SRBL_THEOREM_TYPE ")]
    require([entry["name"] for entry in types] == ["Storage30.match_of_bytes", "storage_trace"],
            "expected both statement checks")
    statements = {entry["name"]: hashlib.sha256(entry["type"].encode()).hexdigest() for entry in types}
    require(statements == pins["statements"], "different replay statement types")
    return dict(status="sampled_agreement", artifact=digest, host="30.0.1", protocol=30, calls=len(rows),
                writes=len(VALUES), sdk_trace_calls=5, altered_read="rejected",
                observations_sha256=sha(out / "observations.json"), host_binary_sha256=binary_sha,
                statements=statements, pins_sha256=sha(HERE / "pins.json"), checker_sha256=sha(Path(__file__)),
                verification="demo/verification/report.json",
                assumptions=report["assumptions"] + [
                    "Trust the pinned Rust host, synthetic ledger, observer, installed CLI, tools and caches.",
                    "The Lean trace matches four write/read pairs on the writable model. TTL and event XDR are sampled.",
                    "No general compiler, host, deployment or resource correspondence."])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    folder = args.out.resolve()
    folder.mkdir(parents=True)
    try:
        result = check(folder, os.environ.get("SRBL_BIN", "srbl"))
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        result = dict(status="incomplete", error=str(error))
    write(folder / "report.json", result)
    print(json.dumps(result))
    raise SystemExit(0 if result["status"] == "sampled_agreement" else 3)
