"""Recheck the disabled Wasmi meter branch offline against the pinned Store proof."""
import argparse
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import shutil
import subprocess

from disabled_lower import emit, specialize

HERE = Path(__file__).resolve().parent
STORE = HERE.parent / "store"
METER = HERE.parent / "meter"
FLOW = METER / "flow"
spec = spec_from_file_location("meter_component", METER / "check.py")
meter = module_from_spec(spec)
spec.loader.exec_module(meter)
ROOT, require = meter.ROOT, meter.require
MODULES = ("StoreAdapters", "StoreCore", "Caller", "Projection", "HostMethods", "Alignment", "Defaults")


def check(store, out):
    pins = json.loads((HERE / "pins.json").read_text())
    parent, upstream, caller = (json.loads((d / "pins.json").read_text()) for d in (METER, FLOW, STORE))
    report = json.loads((store / "report.json").read_text())
    require(report["format"] == "srbl-x3-store-v1" and report["pins"] == caller and
            report["status"] == "conditional_segment", "wrong Store bundle")
    for group in (pins, parent, upstream, caller):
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
    for path, digest in (caller["crates"] | pins["crates"]).items():
        crate, suffix = path.split("/", 1)
        require(meter.sha(crates[crate] / suffix) == digest, f"crate changed {path}")

    llbc = out / "disabled.llbc"
    includes = ("soroban_env_host::vm::fuel_refillable::{_}::fuel_consumed",
                "soroban_env_host::host::error::{_}::from", "soroban_env_common::error",
                "soroban_env_common::val", "core::convert", "stellar_xdr::generated::sc_error_type",
                "stellar_xdr::generated::sc_error_code", "soroban_env_host::host::error::HostError")
    run("extract", [tool / "charon", "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
        "--start-from", "{impl soroban_env_host::vm::fuel_refillable::FuelRefillable for "
        "soroban_wasmi::func::caller::Caller}::fuel_consumed",
        *(arg for target in includes for arg in ("--include", target)),
        "--no-dedup-serialized-ast", "--dest-file", llbc, "--", "--locked", "--lib"])
    data = json.loads(llbc.read_text())
    require(meter.mir_digest(data) == pins["original"], "production MIR changed")
    restricted = specialize(data)
    require(meter.mir_digest(restricted) == pins["restricted"], "restricted MIR changed")
    (out / "slice.llbc").write_text(json.dumps(restricted))
    run("translate", [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false", "slice.llbc"])
    raw = out / "Slice.lean"
    require(meter.sha(raw) == pins["raw"], "raw translation changed")
    lean = out / "lean"
    module = lean / "Meter"
    module.mkdir(parents=True)
    for name, expected in (("Meter/Types", parent["generated"]["Types.lean"]),
                           ("Meter/Funs", parent["adapted"]), ("DefaultMethods", upstream["adapted"])):
        dest = lean / (name + ".lean")
        shutil.copyfile(store / "lean" / (name + ".lean"), dest)
        require(meter.sha(dest) == expected, "changed upstream source " + name)
    shutil.copyfile(meter.EXTERNAL, module / "TypesExternal.lean")
    shutil.copyfile(METER / "FunsExternal.lean", module / "FunsExternal.lean")
    for name, digest in caller["adapted"].items():
        shutil.copyfile(store / "lean" / name, lean / name)
        require(meter.sha(lean / name) == digest, "changed upstream adapter " + name)
    path = lean / "DisabledPath.lean"
    path.write_text(emit(raw.read_text()))
    require(meter.sha(path) == pins["adapted"], "changed adapter")
    run("build", ["lake", "build", "SorobanLean.Host.Meter", "SorobanLean.ProofAudit",
                  "SorobanLean.Host.GuestAbi"], ROOT)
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
    logs = [compile_lean(p, lean if p in ("StoreCore", "HostMethods") else STORE) for p in MODULES]
    require(meter.statements("\n".join(logs)) == caller["statements"], "store theorems changed")
    compile_lean("DisabledPath", lean)
    log = compile_lean("Conversion", HERE)
    require(meter.statements(log) == pins["statements"], "changed disabled meter statement")
    for group in (pins, parent, upstream, caller):
        meter.verify(ROOT, group["sources"])
    result = dict(format="srbl-x3-disabled-v1", status="conditional_segment", pins=pins,
                  production_import_equivalence="open", projected_error=[1, 6], word=25769804035,
                  assumptions=["Trusted extraction, Rust scalar and ownership semantics.",
                               "Path specialization assumes Store discriminant after payload move.",
                               "Inherited Store adapters. DebugInfo generalized because absent.",
                               "No other Wasmi errors, budget, diagnostics or full dispatch."])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--store", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.store.resolve(), args.out.resolve()))
