"""Recheck the private production dimension and cost evaluator from pinned files."""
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
BRIDGE = ROOT / "aeneas-bridge"
COST = HERE.parent / "budget-reference" / "Cost.lean"
METHODS = {"get_cost_model": 105, "get_remaining": 141, "refund": 160,
           "check_budget_limit": 164, "charge": 184, "evaluate": 117}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pins():
    return json.loads((HERE / "pins.json").read_text())


def verify(folder, hashes):
    for filename, pin in hashes.items():
        require(sha((folder / filename).read_bytes()) == pin, "changed input " + filename)


def mir_hash(data):
    options = dict(data["translated"]["options"])
    del options["dest_dir"], options["dest_file"]
    normalized = dict(data, translated=dict(data["translated"], options=options))
    return sha(json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode())


def verify_mir(data, locked):
    crate = data["translated"]
    require(not data["has_errors"] and mir_hash(data) == locked["mir"], "MIR changed")
    files = {f["id"]: f for f in crate["files"] if f}
    found = {}
    for decl in filter(None, crate["fun_decls"]):
        meta = decl["item_meta"]
        name = meta["name"][-1].get("Ident", [""])[0]
        if name not in METHODS or not meta["is_local"]:
            continue
        span = meta["span"]["Untagged"]["data"]
        source = files[span["file_id"]]
        file = source["name"]["Local"]
        if file == "main.rs":
            continue
        require(file == ("model.rs" if name == "evaluate" else "dimension.rs")
                and sha(source["contents"].encode()) == locked["crate"][file]
                and name not in found, "unexpected Rust source " + name)
        body = decl["body"]["Structured"]
        if name == "check_budget_limit":
            variable, = [v for v in body["locals"]["locals"] if v["name"] == "over_limit"]
            require(variable["ty"] == {"Deduplicated": 14}
                    and '"Value": [14, {"Scalar": "Bool"}]' in json.dumps(crate),
                    "unexpected over_limit type")
        found[name] = span["beg"]["line"]
    require(found == METHODS, "missing or changed extracted methods")
    return found


def annotate(generated):
    original = "let over_limit ←"
    require(generated.count(original) == 1, "unexpected over_limit binding")
    return generated.replace(original, "let over_limit : Bool ←")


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
    verify(ROOT, locked["sources"])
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
    for source, name in [(HOST / "Cargo.toml", "Cargo.toml"), (HOST / "host.lock", "Cargo.lock"),
                         (HERE / "main.rs", "main.rs")]:
        shutil.copyfile(source, out / name)
    metadata = json.loads(run("metadata", ["cargo", "metadata", "--quiet", "--offline", "--locked",
                                          "--filter-platform", "x86_64-unknown-linux-gnu",
                                          "--format-version", "1"]))
    host, = [Path(p["manifest_path"]).parent for p in metadata["packages"]
             if p["name"] == "soroban-env-host" and p["version"] == "30.0.1"]
    for file in locked["crate"]:
        shutil.copyfile(host / "src/budget" / file, out / file)
    verify(out, locked["crate"])
    run("charon", [tool / "charon", "cargo", "--preset=aeneas", "--dest-file", "contract.llbc",
                   "--start-from", "srbl_host30::charge", "--start-from", "srbl_host30::debit",
                   "--start-from", "srbl_host30::refund", "--start-from", "srbl_host30::remaining",
                   "--start-from", "srbl_host30::check", "--opaque", "soroban_env_host::host::error::HostError",
                   "--include", "stellar_xdr::generated::contract_cost_type::ContractCostType",
                   "--opaque", "soroban_env_common::error::Error", "--", "--locked"])
    methods = verify_mir(json.loads((out / "contract.llbc").read_text()), locked)
    run("aeneas", [tool / "aeneas", "-abort-on-error", "-backend", "lean", "-use-lean-modules", "false",
                   "-dest", "lean", "-subdir", "EndpointScan", "-split-files", "contract.llbc"])
    lean = out / "lean"
    modules = lean / "EndpointScan"
    require({p.name for p in modules.iterdir()} == set(locked["generated"]), "unexpected translation files")
    verify(modules, locked["generated"])
    raw = modules / "Funs.lean"
    raw.rename(out / "Funs.original")
    raw.write_text(annotate((out / "Funs.original").read_text()))
    for name in ("TypesExternal", "FunsExternal"):
        (modules / (name + "_Template.lean")).rename(out / (name + "_Template.lean"))
        shutil.copyfile(HERE / (name + ".lean"), modules / (name + ".lean"))
    (lean / "EndpointScan.lean").write_text("import EndpointScan.Funs\n")
    run("build", ["lake", "build", "SorobanLean.Host.Budget"], ROOT)
    env["LEAN_PATH"] = str(lean)

    def compile_lean(src, dest):
        return run(src.stem, ["lake", "env", "lean", "--root=" + str(src.parent if dest.parent == lean else lean),
                              "-o", dest, src], BRIDGE)

    for name in ("TypesExternal", "Types", "FunsExternal", "Funs"):
        compile_lean(modules / (name + ".lean"), modules / (name + ".olean"))
    compile_lean(lean / "EndpointScan.lean", lean / "EndpointScan.olean")
    proof = compile_lean(COST, lean / "Cost.olean")
    proof += compile_lean(HERE / "Dimension.lean", lean / "Dimension.olean")
    proof += compile_lean(HERE / "Composition.lean", lean / "Composition.olean")
    require(statements(proof) == locked["statements"], "theorems changed")
    verify(ROOT, locked["sources"])
    verify(out, locked["crate"])
    report = dict(format="srbl-budget-extraction-v1", status="proved_under_extraction_assumptions",
                  host="30.0.1", methods=methods, pins=locked, production_correspondence="open",
                  assumptions=["Unchanged private modules compiled in a local wrapper without tracy.",
                               "Trusted Charon, Aeneas, scalar operations and explicit external definitions.",
                               "Decoded XDR errors without diagnostics. The caller supplies tracker shape and availability.",
                               "The outer dispatch order is modeled. Production VM trace completeness remains open."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
