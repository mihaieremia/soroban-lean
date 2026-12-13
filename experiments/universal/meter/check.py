"""Re-extract and replay the x.3 budget and Wasmi fuel components offline."""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
EXTERNAL = ROOT / "experiments/budget-extraction/TypesExternal.lean"
COUNTER = ROOT / "experiments/ledger-reference/FuelCounter.lean"
PROOFS = ("ProofFuel", "ProofCharge", "ProofBoundary", "ProofTracker")
GENERATED = ("Funs.lean", "Types.lean", "FunsExternal_Template.lean", "TypesExternal_Template.lean")
WASMI = "soroban-wasmi-29.0.0/src/store.rs"
BUDGET = "soroban-env-host-30.0.1/src/budget.rs"
DIMENSION = "soroban-env-host-30.0.1/src/budget/dimension.rs"
BODIES = {
    WASMI: {"fuel_consumed": 235, "reset_fuel": 261, "add_fuel": 223},
    BUDGET: {"charge": 246, "get_wasmi_fuel_remaining": 297},
    DIMENSION: {"charge": 184, "check_budget_limit": 164, "get_remaining": 141,
                "get_cost_model": 105},
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def mir_digest(data):
    translated = data["translated"]
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    fixed = dict(data, translated=dict(translated, options=options))
    return hashlib.sha256(json.dumps(fixed, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def localize(data):
    """Emit the structured dependency bodies by changing only extraction metadata."""
    modified = deepcopy(data)
    translated = modified["translated"]
    files = {f["id"]: f for f in translated["files"] if f}
    pending = {(path, name, line) for path, methods in BODIES.items() for name, line in methods.items()}
    for decl in filter(None, translated["fun_decls"]):
        if not isinstance(decl["body"], dict):
            continue
        meta = decl["item_meta"]
        require(not meta["is_local"] and "Structured" in decl["body"], "unexpected function body")
        span = meta["span"]["Untagged"]["data"]
        source = files[span["file_id"]]
        for path in BODIES:
            if source["name"]["Local"].endswith("/" + path):
                expected = "soroban_wasmi" if path == WASMI else "soroban_env_host"
                require(source["crate_name"] == expected, "wrong crate")
                name = meta["name"][-1].get("Ident", [""])[0]
                pending.discard((path, name, span["beg"]["line"]))
        meta["is_local"] = True
    require(not pending, f"missing production bodies {pending}")
    return modified


def adapt(text):
    """Repair two generic mutable-result call sites, retaining the forward calls."""
    for before, after in (
        ("let over_limit ←", "let over_limit : Bool ←"),
        ("let (r, ok_or_else_back) ←", "let r ←"),
        ("let (cf, branch_back) ← core.result.Result.Insts.CoreOpsTry.branch r",
         (HERE / "writeback.lean.in").read_text().rstrip()),
    ):
        require(text.count(before) == 1, f"unexpected adapter site {before}")
        text = text.replace(before, after)
    return text


def statements(log):
    result = {}
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            require(row["name"] not in result, "duplicate theorem")
            result[row["name"]] = hashlib.sha256(row["type"].encode()).hexdigest()
    return result


def verify(base, hashes):
    for name, digest in hashes.items():
        require(sha(base / name) == digest, f"changed input {name}")


def check(out):
    pins = json.loads((HERE / "pins.json").read_text())
    verify(ROOT, pins["sources"])
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2",
               CARGO_TARGET_DIR=str(out / "target"))
    for name in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER",
                 "RUSTC_WORKSPACE_WRAPPER", "LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(name, None)

    def run(name, args, cwd=out):
        log = out / (name + ".log")
        with log.open("w") as stream:
            subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           check=True, timeout=1200)
        return log.read_text()

    tool = Path(env["AENEAS_HOME"]).expanduser().resolve()
    for name, flag in (("charon", "version"), ("aeneas", "-version")):
        require(run(name + "-version", [tool / name, flag]).strip() == pins[name], f"wrong {name}")
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "fuel.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    (out / "fuel.rs").write_text("extern crate soroban_env_host;\n")
    meta = subprocess.check_output(["cargo", "metadata", "--offline", "--locked", "--format-version",
                                    "1", "--filter-platform", "x86_64-unknown-linux-gnu"],
                                   cwd=out, env=env, text=True, timeout=120)
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in json.loads(meta)["packages"]}

    def check_crates():
        for path, digest in pins["crates"].items():
            crate, suffix = path.split("/", 1)
            require(sha(crates[crate] / suffix) == digest, f"crate changed {path}")

    check_crates()
    llbc = out / "meter.llbc"
    run("charon", [tool / "charon", "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
                   *(v for name in BODIES[WASMI] for v in ("--start-from", "soroban_wasmi::store::Fuel::" + name)),
                   "--include", "soroban_wasmi::store", "--include", "soroban_wasmi::engine::config::FuelCosts",
                   *(v for name in BODIES[BUDGET] for v in ("--start-from", "soroban_env_host::budget::BudgetImpl::" + name)),
                   "--include", "soroban_env_host::budget", "--include",
                   "stellar_xdr::generated::contract_cost_type::ContractCostType",
                   "--opaque", "soroban_env_common::error::Error", "--include", "core::option",
                   "--dest-file", llbc, "--", "--locked", "--lib"])
    data = json.loads(llbc.read_text())
    require(mir_digest(data) == pins["original"], "production MIR changed")
    modified = localize(data)
    require(mir_digest(modified) == pins["localized"], "changed extraction roots")
    (out / "meterRaw.llbc").write_text(json.dumps(modified))
    run("aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false",
                   "-dest", "lean", "-subdir", "Meter", "-split-files", "meterRaw.llbc"])
    lean = out / "lean"
    module = lean / "Meter"
    require(set(p.name for p in module.iterdir()) == set(GENERATED), "translation layout changed")
    verify(module, pins["generated"])
    raw = module / "Funs.lean"
    raw.rename(out / "Funs.original")
    raw.write_text(adapt((out / "Funs.original").read_text()))
    require(sha(raw) == pins["adapted"], "unexpected writeback lowering")
    shutil.copyfile(EXTERNAL, module / "TypesExternal.lean")
    shutil.copyfile(HERE / "FunsExternal.lean", module / "FunsExternal.lean")
    run("build", ["lake", "build", "SorobanLean.Host.Meter", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(lean)

    def compile_lean(src, dest, root):
        return run(src.stem, ["lake", "env", "lean", "--root=" + str(root), "-o", dest, src],
                   ROOT / "aeneas-bridge")

    for name in ("TypesExternal", "Types", "FunsExternal", "Funs"):
        compile_lean(module / (name + ".lean"), module / (name + ".olean"), lean)
    compile_lean(COUNTER, lean / "FuelCounter.olean", COUNTER.parent)
    logs = [compile_lean(HERE / (p + ".lean"), lean / (p + ".olean"), HERE) for p in PROOFS]
    require(statements("\n".join(logs)) == pins["statements"], "theorems changed")
    require(sha(raw) == pins["adapted"], "translation changed during replay")
    verify(ROOT, pins["sources"])
    check_crates()
    report = dict(format="srbl-x3-meter-v1", status="proved_under_extraction_assumptions",
                  pins=pins, methods=BODIES, production_import_equivalence="open",
                  assumptions=["Trusted Charon, Aeneas, scalar and collection primitives.",
                               "Option/Result inverse writeback adapters and Boolean annotation.",
                               "Saturating multiplication and XDR error projections supplied.",
                               "Hand composition of getter charge sites, enabled store and available borrows.",
                               "Dispatch completeness, diagnostics, tracker initialization and rollback remain open."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
