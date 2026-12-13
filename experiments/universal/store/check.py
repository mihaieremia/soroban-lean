"""Rebuild concrete Caller/Store bindings and compare them to the fuel flow projections."""
import argparse
from copy import deepcopy
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import shutil
import subprocess

from lower import host_methods, lower

HERE = Path(__file__).resolve().parent
METER = HERE.parent / "meter"
FLOW = METER / "flow"
spec = spec_from_file_location("meter_component", METER / "check.py")
meter = module_from_spec(spec)
spec.loader.exec_module(meter)
ROOT, require = meter.ROOT, meter.require
WASMI = "soroban-wasmi-29.0.0/src/"
HOST_METHODS = "soroban-env-host-30.0.1/src/vm/fuel_refillable.rs"
CALLER = "soroban_wasmi::func::caller::Caller"
TRAIT = "soroban_env_host::vm::fuel_refillable"
METHODS = ("add_fuel", "reset_fuel", "fuel_consumed", "fuel_total")
EXPECTED = {
    WASMI + "func/caller.rs": [(61, "add_fuel"), (100, "reset_fuel"),
                               (68, "fuel_consumed"), (75, "fuel_total")],
    WASMI + "store.rs": [(193, "fuel_metering_disabled"), (223, "add_fuel"),
                         (235, "fuel_consumed"), (261, "reset_fuel"), (286, "engine"),
                         (742, "engine"), (821, "is_fuel_metering_enabled"),
                         (828, "check_fuel_metering_enabled"), (844, "add_fuel"),
                         (853, "fuel_consumed"), (861, "fuel_total"), (891, "reset_fuel")],
    WASMI + "engine/mod.rs": [(128, "config"), (387, "config")],
    WASMI + "engine/config.rs": [(372, "get_consume_fuel")],
}
MACROS = [(58, "add_fuel"), (63, "reset_fuel"), (46, "fuel_consumed"),
          (52, "fuel_total"), (60, "call_once"), (65, "call_once"),
          (47, "call_once"), (53, "call_once")]
MODULES = ("StoreAdapters", "StoreCore", "Caller", "Projection", "HostMethods", "Alignment", "Defaults")


def roots(mode):
    base = CALLER if mode == "store" else "{impl " + TRAIT + "::FuelRefillable for " + CALLER + "}"
    return [base + "::" + name for name in METHODS]


def localize(data, mode):
    modified = deepcopy(data)
    tr = modified["translated"]
    require(tr["options"]["start_from"] == roots(mode), "wrong Wasmi or host roots")
    files = {f["id"]: f for f in tr["files"] if f}
    pending = {(path, line, name) for path, methods in EXPECTED.items() for line, name in methods}
    macros = set(MACROS) if mode == "refill" else set()
    for decl in filter(None, tr["fun_decls"]):
        if not isinstance(decl["body"], dict):
            continue
        meta = decl["item_meta"]
        require(not meta["is_local"] and "Structured" in decl["body"], "unexpected body")
        span = meta["span"]["Untagged"]
        source = files[span["data"]["file_id"]]
        path = source["name"]["Local"]
        line = span["data"]["beg"]["line"]
        name = meta["name"][-1].get("Ident", [""])[0]
        if source["crate_name"] == "soroban_wasmi":
            for suffix in EXPECTED:
                if path.endswith("/" + suffix):
                    pending.discard((suffix, line, name))
        if path.endswith("/" + HOST_METHODS) and line == 71 and (name in METHODS or name == "call_once"):
            origin = span["generated_from_span"]
            require(source["crate_name"] == "soroban_env_host" and origin and
                    origin["file_id"] == span["data"]["file_id"], "wrong macro origin")
            require((origin["beg"]["line"], name) in macros, "wrong or duplicate macro site")
            macros.remove((origin["beg"]["line"], name))
        meta["is_local"] = True
    require(not pending and not macros, f"missing methods {pending} or macros {macros}")
    return modified


def check(flow, out):
    pins = json.loads((HERE / "pins.json").read_text())
    parent = json.loads((METER / "pins.json").read_text())
    upstream = json.loads((FLOW / "pins.json").read_text())
    report = json.loads((flow / "report.json").read_text())
    require(report["format"] == "srbl-x3-fuel-flow-v1" and report["pins"] == upstream and
            report["status"] == "conditional_segment", "wrong fuel flow bundle")
    for group in (pins, parent, upstream):
        meter.verify(ROOT, group["sources"])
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
    for path, digest in pins["crates"].items():
        crate, suffix = path.split("/", 1)
        require(meter.sha(crates[crate] / suffix) == digest, f"crate changed {path}")

    for mode in ("store", "refill"):
        pin = pins[mode]
        llbc = out / (mode + ".llbc")
        extra = (["--include", "soroban_wasmi::engine::config::{_}::get_consume_fuel"]
                 if mode == "store" else [])
        run(mode + "-charon", [tool / "charon", "cargo", "--preset=aeneas",
            "--duplicate-defaulted-methods", *(flag for target in roots(mode) for flag in ("--start-from", target)),
            *(["--include", TRAIT] if mode == "refill" else []),
            "--include", "soroban_wasmi::store", "--include", "soroban_wasmi::func::caller", *extra,
            "--opaque", "soroban_wasmi::store::ResourceLimiterQuery", "--include", "soroban_wasmi::engine",
            "--opaque", "soroban_wasmi::engine::EngineResources", "--opaque", "soroban_wasmi::engine::EngineStacks",
            "--include", "core::option", "--dest-file", llbc, "--", "--locked", "--lib"])
        data = json.loads(llbc.read_text())
        require(meter.mir_digest(data) == pin["original"], "production MIR changed")
        modified = localize(data, mode)
        require(meter.mir_digest(modified) == pin["localized"], "changed extraction roots")
        (out / (mode + "Raw.llbc")).write_text(json.dumps(modified))
        run(mode + "-aeneas", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false",
                                mode + "Raw.llbc"])
        raw = out / (mode.capitalize() + "Raw.lean")
        require(meter.sha(raw) == pin["raw"], "raw translation changed")

    lean = out / "lean"
    module = lean / "Meter"
    module.mkdir(parents=True)
    for name, expected in (("Meter/Types", parent["generated"]["Types.lean"]),
                           ("Meter/Funs", parent["adapted"]), ("DefaultMethods", upstream["adapted"])):
        dest = lean / (name + ".lean")
        shutil.copyfile(flow / "lean" / (name + ".lean"), dest)
        require(meter.sha(dest) == expected, "changed upstream source " + name)
    shutil.copyfile(meter.EXTERNAL, module / "TypesExternal.lean")
    shutil.copyfile(METER / "FunsExternal.lean", module / "FunsExternal.lean")
    shared = (module / "Funs.lean").read_text() + (module / "Types.lean").read_text()
    caller = (out / "StoreRaw.lean").read_text()
    host = (out / "RefillRaw.lean").read_text()
    (lean / "StoreCore.lean").write_text(lower(caller, shared))
    (lean / "HostMethods.lean").write_text(host_methods(host, caller, shared))
    for name, expected in pins["adapted"].items():
        require(meter.sha(lean / name) == expected, "unexpected adapter " + name)
    run("build", ["lake", "build", "SorobanLean.Host.Meter", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(lean)

    def compile_lean(name, root):
        src = root / (name + ".lean")
        return run(src.stem, ["lake", "env", "lean", "--root=" + str(root),
                              "-o", lean / (name + ".olean"), src], ROOT / "aeneas-bridge")

    for name in ("TypesExternal", "Types", "FunsExternal", "Funs"):
        compile_lean("Meter/" + name, lean)
    compile_lean("FuelCounter", meter.COUNTER.parent)
    logs = [compile_lean(p, METER) for p in meter.PROOFS]
    require(meter.statements("\n".join(logs)) == parent["statements"], "parent theorems changed")
    compile_lean("Adapters", FLOW)
    compile_lean("DefaultMethods", lean)
    logs = [compile_lean(p, FLOW) for p in ("Access", "Transfer", "Aligned")]
    require(meter.statements("\n".join(logs)) == upstream["statements"], "flow theorems changed")
    logs = [compile_lean(p, lean if p in ("StoreCore", "HostMethods") else HERE) for p in MODULES]
    require(meter.statements("\n".join(logs)) == pins["statements"], "store theorems changed")
    for group in (pins, parent, upstream):
        meter.verify(ROOT, group["sources"])
    result = dict(format="srbl-x3-store-v1", status="conditional_segment", pins=pins,
                  methods=EXPECTED, macros=MACROS, production_import_equivalence="open",
                  assumptions=["Trusted extraction, Rust scalar and ownership semantics.",
                               "Engine Arc projects immutable value and opaque metadata.",
                               "Untouched external fields carry arbitrary bitstreams. Result::ok adapter.",
                               "Disabled meter error projection supplied only in disabled mode.",
                               "No proof of shared budget mutation, diagnostics or full dispatch."])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--flow", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.flow.resolve(), args.out.resolve()))
