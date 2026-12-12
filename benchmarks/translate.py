"""Measure translation on pinned local checkouts. Never edits the supplied projects."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
PINS = {"openzeppelin": "1f88887cacd8b4788226db406dbee32527293858",
        "stellar": "53536cff84f45f2a436f00afd3a9e7eb208cc783"}
OZ = ["fungible-capped-example", "timelock-controller-example", "fungible-vault-example",
      "nft-enumerable-example", "compliance-max-balance", "multisig-ed25519-verifier-example",
      "fungible-governor-contract", "fee-forwarder-permissionless-example",
      "multisig-account-example", "vesting-wallet-linear-example"]
STELLAR = ["atomic_swap", "auth", "events", "increment", "liquidity_pool",
           "merkle_distribution", "simple_account", "timelock", "token"]


def measure(binary, root, label, packages, output, target):
    destination = output / label
    command = [binary, "scan", "--workspace", root, "--soroban-lean", ROOT, "--out", destination, "--json"]
    for package in packages:
        command.extend(["--package", package])
    start = time.monotonic()
    with (output / (label + ".log")).open("w") as log:
        proc = subprocess.run(command, env={**os.environ, "CARGO_TARGET_DIR": str(target)},
                              stderr=log, stdout=log)
    data = destination / "report.json"
    result = {"seconds": round(time.monotonic() - start, 2), "exit": proc.returncode}
    if not data.exists():
        return dict(result, status="no_report")
    report = json.loads(data.read_text())
    rows = [e for p in report["packages"].values() for e in p["endpoints"]]
    return dict(result, status=report["status"], counts=report["counts"],
                endpoints=len(rows), with_opaque_calls=sum(any(ev["opaque_functions"]
                for ev in row["evidence"]) for row in rows),
                packages={name: p["status"] for name, p in report["packages"].items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in (*PINS, "out"):
        parser.add_argument("--" + key, required=True, type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    for project, revision in PINS.items():
        dest = out / project
        subprocess.run(["git", "clone", "--no-local", "--no-checkout", getattr(args, project).resolve(), dest],
                       check=True)
        subprocess.run(["git", "checkout", "--detach", revision], cwd=dest, check=True)
    binary = os.environ.get("SRBL_BIN", "srbl")
    results = {"pins": PINS, "toolchain": json.loads(subprocess.check_output([binary, "doctor", "--json"])),
               "scope": "Translation only. No reviewed proofs measured."}
    for mode in ("cold", "warm"):
        directory = out / mode
        directory.mkdir()
        runs = results[mode] = {}
        for label in ["openzeppelin", *STELLAR]:
            oz = label == "openzeppelin"
            workspace = out / "openzeppelin" if oz else out / "stellar" / label
            runs[label] = measure(binary, workspace, label, OZ if oz else [], directory,
                                  out / ("oz-target" if oz else "stellar-target"))
            print(mode, label, runs[label]["status"], flush=True)
            (out / "summary.json").write_text(json.dumps(results, indent=2) + "\n")
    if any(run["exit"] for mode in ("cold", "warm") for run in results[mode].values()):
        raise SystemExit("Some inventories failed. See summary.json and per-run logs.")


if __name__ == "__main__":
    main()
