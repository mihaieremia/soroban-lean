"""Observe the pinned fee artifact in the enforcing protocol-30 host and compare XDR in Lean."""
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
FEE = Path("examples/fee-split/lean")
MAX = 2**32 - 1
CASES = [(0, 0), (0, MAX), (7, 9), (20, 3), (42, 42), (MAX, 0), (MAX, MAX), (MAX, 2**31)]
HOST = "30.0.1"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def parse(line, pair, expected):
    version, protocol, digest, a, b, raw, cpu, memory = line.split()
    require((version, protocol) == (HOST, "30"), "wrong host version")
    require(digest == expected, "different host input bytes")
    require((int(a), int(b)) == pair, "wrong call arguments")
    # Check the result independently of the Lean encoder before proof generation.
    amount, requested = pair
    charged = min(amount, requested)
    expected_xdr = struct.pack(">7I", 16, 1, 2, 3, amount - charged, 3, charged)
    require(bytes.fromhex(raw) == expected_xdr, "unexpected fee vector XDR")
    return dict(amount=amount, requested=requested, xdr=raw, cpu=int(cpu), memory=int(memory))


def statements(rows, *, control=False):
    require([(r["amount"], r["requested"]) for r in rows] == CASES, "missing or reordered calls")
    lines = ["import Correspondence", "open Aeneas Aeneas.Std SorobanLean.Host"]
    for i, row in enumerate(rows[:1] if control else rows):
        # Only numeric literals enter Lean. The harness never supplies proof terms.
        observed = list(bytes.fromhex(row["xdr"]))
        if control:
            observed[-1] ^= 1
        lines.append(f"""
theorem sample_{i} : Host30.Matches {row['amount']}#u32 {row['requested']}#u32 {observed} := by
  apply Host30.match_of_bytes
  unfold Host30.wire
  rw [ScValEncode.encode_vector]
  simp only [ScValEncode.appendVector, ScValEncode.appendValue]
  rfl
#emit_soroban_theorem_type sample_{i}""")
    return "\n".join(lines + ["#assert_module_standard_axioms", ""])


def stage(root, pins, fee):
    for name, digest in {**fee["sources"], **pins["sources"]}.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, path)
        require(sha(path) == digest, f"source changed: {name}")
    cache = (ROOT / FEE / ".lake/packages").resolve()
    for spec in json.loads((root / FEE / "lake-manifest.json").read_bytes())["packages"]:
        if spec["type"] == "git":
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=cache / spec["name"], text=True).strip()
            require(git("rev-parse", "HEAD") == spec["rev"] and not git("status", "--porcelain", "-uno"),
                    f"wrong Lake dependency: {spec['name']}")
    packages = root / FEE / ".lake/packages"
    packages.parent.mkdir()
    packages.symlink_to(cache)


def host(root, artifact, out, env, digest):
    crate = root / "experiments/wasm/host30"
    (crate / "host.lock").rename(crate / "Cargo.lock")
    tree = subprocess.check_output(["cargo", "tree", "--frozen", "--depth", "1", "--prefix", "none"],
                                   cwd=crate, env=env, text=True, timeout=60)
    require(f"soroban-env-host v{HOST}" in tree.splitlines(), "wrong host dependency")
    cargo = ["cargo", "build", "--frozen", "--target-dir", str(root / "target")]
    with (out / "cargo.log").open("w") as log:
        subprocess.run(cargo, cwd=crate, env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=600)
    binary = root / "target/debug/srbl-host30"
    rows = []
    with (out / "host.log").open("w") as log:
        for pair in CASES:
            line = subprocess.check_output([binary, artifact, *map(str, pair)], cwd=root, env=env,
                                           stderr=log, text=True, timeout=30)
            log.write(line)
            rows.append(parse(line, pair, digest))
    (out / "observations.json").write_text(json.dumps(rows, indent=2) + "\n")
    return rows, sha(binary)


def check(artifact, out):
    lock = HERE / "pins.json"
    pins = json.loads(lock.read_bytes())
    original = HERE.parent / "certificate.json"
    require(sha(original) == pins["fee_certificate"], "changed fee certificate")
    fee = json.loads(original.read_bytes())
    require(sha(artifact) == fee["artifact"], "artifact changed")
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true",
               MATHLIB_NO_CACHE_ON_UPDATE="1")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_TOOLCHAIN", "ELAN_TOOLCHAIN",
                "CARGO_TARGET_DIR"):
        env.pop(key, None)
    with tempfile.TemporaryDirectory(prefix="fee-host30-") as work:
        root = Path(work)
        stage(root, pins, fee)
        module = root / "fee.wasm"
        shutil.copyfile(artifact, module)
        require(sha(module) == fee["artifact"], "artifact changed during staging")
        rows, binary = host(root, module, out, env, fee["artifact"])
        for control, name in [(False, "Observed.lean"), (True, "Altered.lean")]:
            (root / name).write_text(statements(rows, control=control))
            shutil.copyfile(root / name, out / name)
        # Source the original driver so its private fee oleans survive until these checks finish.
        command = """
source "$0"
lake build SorobanLean.Host.ScValEncode
lake env lean -s 65536 --root "$dir/host30" -o "$scratch/Correspondence.olean" "$dir/host30/Correspondence.lean"
lake env lean -s 65536 --root "$SRBL_OBS" "$SRBL_OBS/Observed.lean"
if lake env lean -s 65536 --root "$SRBL_OBS" "$SRBL_OBS/Altered.lean" > "$SRBL_BAD_LOG" 2>&1; then
    echo "unexpected acceptance of changed XDR" >&2
    exit 1
fi
"""
        with (out / "lean.log").open("w") as log:
            subprocess.run(["bash", "-c", command, root / "experiments/wasm/check-export.sh", module],
                           cwd=root, env=dict(env, SRBL_OBS=str(root), SRBL_BAD_LOG=str(out / "altered.log")),
                           stdout=log, stderr=subprocess.STDOUT,
                           check=True, timeout=900)
    require("error: Tactic `rfl` failed" in (out / "altered.log").read_text(), "wrong byte control failure")
    log = (out / "lean.log").read_text()
    emitted = [json.loads(line.split(" ", 1)[1]) for line in log.splitlines()
               if line.startswith("SRBL_THEOREM_TYPE ")]
    types = {e["name"]: hashlib.sha256(e["type"].encode()).hexdigest() for e in emitted}
    require(len(types) == len(emitted) == len(CASES) + 2, "wrong theorem count")
    require(types == {"fee_export_observation": fee["statement"], **pins["statements"]},
            "observation statements changed")
    require(all(f"{name}:" in log for name in ("FeeGoal", "Correspondence", "Observed")), "missing audit")
    return dict(status="sampled_agreement", artifact=fee["artifact"], host=HOST, protocol=30,
                guest_protocol=28, export="split", cases=len(rows), pins_sha256=sha(lock),
                observations_sha256=sha(out / "observations.json"), host_binary_sha256=binary,
                lean_log_sha256=sha(out / "lean.log"), statements=types, checker_sha256=sha(Path(__file__)),
                altered_xdr="rejected", events=0, read_only_entries=2, ttl="unchanged",
                assumptions=pins["assumptions"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    try:
        report = check(args.artifact.resolve(), args.out.resolve())
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        report = dict(status="incomplete", error=str(error))
    (args.out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))
    raise SystemExit(0 if report["status"] == "sampled_agreement" else 3)
