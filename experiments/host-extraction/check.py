"""Re-extract LedgerInfo from the pinned production dependency, then check Lean."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BRIDGE = ROOT / "aeneas-bridge"
HOST30 = HERE.parent / "wasm" / "host30"
LEDGER = "soroban-env-host-30.0.1/src/ledger_info.rs"
XDR = "stellar-xdr-30.0.0/src/generated/contract_data_durability.rs"
METHODS = {"min_live_until_ledger_checked": 16, "max_live_until_ledger_checked": 25}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pins():
    return json.loads((HERE / "pins.json").read_text())


def verify_sources(locked):
    for name, digest in locked["sources"].items():
        require(sha((ROOT / name).read_bytes()) == digest, f"source changed: {name}")


def verify_mir(data):
    translated = data["translated"]
    files = {f["id"]: f for f in translated["files"] if f}
    found = {}
    for decl in filter(None, translated["fun_decls"]):
        meta = decl["item_meta"]
        name = meta["name"][-1].get("Ident", [""])[0]
        if name not in METHODS:
            continue
        span = meta["span"]["Untagged"]["data"]
        source = files[span["file_id"]]
        require(not meta["is_local"] and source["crate_name"] == "soroban_env_host"
                and source["name"]["Local"].endswith("/" + LEDGER)
                and span["beg"]["line"] == METHODS[name] and name not in found,
                f"unexpected source for {name}")
        require(isinstance(decl["body"], dict) and "Structured" in decl["body"],
                f"missing body for {name}")
        found[name] = span["beg"]["line"]
    require(found == METHODS, "missing production methods")
    return found


def mir_digest(data):
    # Only the absolute output directory and filename vary across clean runs.
    options = dict(data["translated"]["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(data["translated"], options=options))
    return sha(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode())


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = sha(row["type"].encode())
    return result


def check(out):
    locked = pins()
    verify_sources(locked)
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="4",
               CARGO_TARGET_DIR=str(out / "target"), LEAN_NUM_THREADS="3")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)

    def run(label, args, cwd=out):
        log = out / (label + ".log")
        # Cargo can print cache-lock progress on stderr during parallel replays.
        with log.open("w") as stream, log.with_suffix(".stderr").open("w") as diagnostics:
            result = subprocess.run(args, cwd=cwd, env=env, stdout=stream,
                                    stderr=diagnostics if label == "metadata" else subprocess.STDOUT,
                                    timeout=900)
        require(result.returncode == 0, f"{label} failed, see {log}")
        return log.read_text()

    tool = Path(os.environ["AENEAS_HOME"]).expanduser().resolve()
    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name + "-version", [tool / name, flag]).strip() == locked[name],
                f"unexpected {name} version")
    manifest = (HOST30 / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "ledger.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HOST30 / "host.lock", out / "Cargo.lock")
    shutil.copyfile(HERE / "ledger.rs", out / "ledger.rs")
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked",
                                          "--filter-platform", "x86_64-unknown-linux-gnu",
                                          "--format-version", "1"]))
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in metadata["packages"]}

    def check_crates():
        for key in (LEDGER, XDR):
            package, path = key.split("/", 1)
            require(sha((crates[package] / path).read_bytes()) == locked["crates"][key],
                    f"crate source changed: {key}")

    check_crates()
    llbc = out / "ledger.llbc"
    run("charon", [tool / "charon", "cargo", "--preset=aeneas",
                   "--include", "soroban_env_host::ledger_info",
                   "--include", "stellar_xdr::generated::ContractDataDurability",
                   "--dest-file", llbc, "--", "--locked", "--lib"])
    check_crates()
    mir = json.loads(llbc.read_text())
    methods = verify_mir(mir)
    require(mir_digest(mir) == locked["mir"], "translated MIR changed")
    run("aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false",
                   "-dest", out, "ledger.llbc"])
    generated = out / "Ledger.lean"
    require(sha(generated.read_bytes()) == locked["generated"], "extracted Lean changed")
    run("build", ["lake", "build", "SorobanLean.Host.LedgerImport", "SorobanLean.ProofAudit"], ROOT)
    run("generated", ["lake", "env", "lean", "--root=" + str(out), "-o", out / "Ledger.olean",
                      generated], BRIDGE)
    env["LEAN_PATH"] = str(out)
    proof = run("proof", ["lake", "env", "lean", HERE / "Deadline.lean"], BRIDGE)
    require(statements(proof) == locked["statements"], "theorems changed")
    verify_sources(locked)
    report = {"format": "srbl-host-deadline-v1", "status": "proved_under_extraction_assumptions",
              "methods": methods, "pins": locked, "normalized_llbc_sha256": mir_digest(mir),
              "scope": "LedgerInfo deadline methods, all U32 fields and both durability variants",
              "assumptions": ["trusted Charon, Aeneas and scalar models",
                              "getter uses matching sequence and TTL and modeled overflow mapping",
                              "modeled charges, budget, SDK and guest encoding for x.8"],
              "production_import_equivalence": "open"}
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
