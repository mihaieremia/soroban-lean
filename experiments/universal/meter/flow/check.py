"""Re-extract the FuelRefillable defaults and replay against the pinned meter bundle."""
import argparse
from copy import deepcopy
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import shutil
import subprocess

from lower import lower

HERE = Path(__file__).resolve().parent
METER = HERE.parent
spec = spec_from_file_location("meter_component", METER / "check.py")
meter = module_from_spec(spec)
spec.loader.exec_module(meter)
ROOT, require = meter.ROOT, meter.require
FUEL = "soroban-env-host-30.0.1/src/vm/fuel_refillable.rs"
METHODS = {
    FUEL: [(18, "is_clean"), (22, "add_fuel_to_vm"), (35, "return_fuel_to_host")],
    meter.BUDGET: [(246, "charge"), (297, "get_wasmi_fuel_remaining"), (1331, "as_budget"),
                   (1388, "bulk_charge"), (1404, "charge"), (1528, "get_wasmi_fuel_remaining")],
}
PROOFS = ("Access", "Transfer", "Aligned")


def localize(data):
    modified = deepcopy(data)
    translated = modified["translated"]
    files = {f["id"]: f for f in translated["files"] if f}
    pending = {(path, line, name) for path, methods in METHODS.items() for line, name in methods}
    for decl in filter(None, translated["fun_decls"]):
        if not isinstance(decl["body"], dict):
            continue
        meta = decl["item_meta"]
        require(not meta["is_local"] and "Structured" in decl["body"], "unexpected function body")
        span = meta["span"]["Untagged"]["data"]
        source = files[span["file_id"]]
        for path in METHODS:
            if source["name"]["Local"].endswith("/" + path):
                require(source["crate_name"] == "soroban_env_host", "wrong crate")
                name = meta["name"][-1].get("Ident", [""])[0]
                pending.discard((path, span["beg"]["line"], name))
        meta["is_local"] = True
    require(not pending, f"missing production bodies {pending}")
    return modified


def agree(flow, budget):
    def body(src, name):
        key = "def soroban_env_host.budget.BudgetImpl." + name + "\n"
        require(src.count(key) == 1, "ambiguous method")
        start = src.index(key)
        return src[start:src.index("\n\n", start)]

    for name in ("charge", "get_wasmi_fuel_remaining"):
        require(body(flow, name) == body(budget, name), f"BudgetImpl::{name} translations differ")


def check(base, out):
    pins = json.loads((HERE / "pins.json").read_text())
    meter.verify(ROOT, pins["sources"])
    parent = json.loads((METER / "pins.json").read_text())
    meter.verify(ROOT, parent["sources"])
    report = json.loads((base / "report.json").read_text())
    require(report["format"] == "srbl-x3-meter-v1" and report["pins"] == parent and
            report["status"] == "proved_under_extraction_assumptions", "stale meter bundle")
    require(meter.sha(base / "Funs.original") == parent["generated"]["Funs.lean"],
            "stale upstream translation")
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
        require(run(name + "-version", [tool / name, flag]).strip() == parent[name], f"wrong {name}")
    manifest = (meter.HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "fuel.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(meter.HOST / "host.lock", out / "Cargo.lock")
    (out / "fuel.rs").write_text("extern crate soroban_env_host;\n")
    meta = subprocess.check_output(["cargo", "metadata", "--offline", "--locked", "--format-version",
                                    "1", "--filter-platform", "x86_64-unknown-linux-gnu"],
                                   cwd=out, env=env, text=True, timeout=120)
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in json.loads(meta)["packages"]}
    for path, digest in parent["crates"].items():
        crate, suffix = path.split("/", 1)
        require(meter.sha(crates[crate] / suffix) == digest, f"crate changed {path}")

    llbc = out / "flow.llbc"
    run("charon", [tool / "charon", "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
                   "--start-from", "soroban_env_host::vm::fuel_refillable::FuelRefillable::return_fuel_to_host",
                   "--start-from", "soroban_env_host::vm::fuel_refillable::FuelRefillable::add_fuel_to_vm",
                   "--start-from", "soroban_env_host::budget::Budget::charge",
                   "--include", "soroban_env_host::budget", "--include", "soroban_env_host::vm::fuel_refillable",
                   "--include", "stellar_xdr::generated::contract_cost_type::ContractCostType",
                   "--dest-file", llbc, "--", "--locked", "--lib"])
    data = json.loads(llbc.read_text())
    require(meter.mir_digest(data) == pins["original"], "production MIR changed")
    modified = localize(data)
    require(meter.mir_digest(modified) == pins["localized"], "changed extraction roots")
    (out / "flowRaw.llbc").write_text(json.dumps(modified))
    run("aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false", "flowRaw.llbc"])
    raw = out / "FlowRaw.lean"
    require(meter.sha(raw) == pins["raw"], "raw translation changed")
    original = (base / "Funs.original").read_text()
    agree(raw.read_text(), original)
    lean = out / "lean"
    module = lean / "Meter"
    module.mkdir(parents=True)
    default = lean / "DefaultMethods.lean"
    default.write_text(lower(raw.read_text()))
    require(meter.sha(default) == pins["adapted"], "unexpected access adapters")
    # Rebuild the parent from checked source rather than trusting supplied oleans.
    shutil.copyfile(base / "lean/Meter/Types.lean", module / "Types.lean")
    require(meter.sha(module / "Types.lean") == parent["generated"]["Types.lean"], "changed parent types")
    (module / "Funs.lean").write_text(meter.adapt(original))
    require(meter.sha(module / "Funs.lean") == parent["adapted"], "changed parent functions")
    shutil.copyfile(meter.EXTERNAL, module / "TypesExternal.lean")
    shutil.copyfile(METER / "FunsExternal.lean", module / "FunsExternal.lean")
    run("build", ["lake", "build", "SorobanLean.Host.Meter", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(lean)

    def compile_lean(src, dest, root):
        return run(src.stem, ["lake", "env", "lean", "--root=" + str(root), "-o", dest, src],
                   ROOT / "aeneas-bridge")

    for name in ("TypesExternal", "Types", "FunsExternal", "Funs"):
        compile_lean(module / (name + ".lean"), module / (name + ".olean"), lean)
    compile_lean(meter.COUNTER, lean / "FuelCounter.olean", meter.COUNTER.parent)
    logs = [compile_lean(METER / (p + ".lean"), lean / (p + ".olean"), METER) for p in meter.PROOFS]
    require(meter.statements("\n".join(logs)) == parent["statements"], "parent theorems changed")
    compile_lean(HERE / "Adapters.lean", lean / "Adapters.olean", HERE)
    compile_lean(default, lean / "DefaultMethods.olean", lean)
    logs = [compile_lean(HERE / (p + ".lean"), lean / (p + ".olean"), HERE) for p in PROOFS]
    require(meter.statements("\n".join(logs)) == pins["statements"], "theorems changed")
    meter.verify(ROOT, pins["sources"])
    meter.verify(ROOT, parent["sources"])
    summary = dict(format="srbl-x3-fuel-flow-v1", status="conditional_segment", pins=pins,
                   methods=METHODS, production_import_equivalence="open",
                   assumptions=report["assumptions"] + [
                       "Host budget pointer, RefCell availability and enabled/disabled store adapter supplied.",
                       "The state witnesses are mutable BudgetImpl outputs. The shared Rc store is not reconstructed.",
                       "XDR error pairs only. Diagnostics and disabled-meter error conversion remain open."])
    (out / "report.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return summary["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--meter", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.meter.resolve(), args.out.resolve()))
