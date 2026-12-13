"""Re-extract the budget Rc path and check writeback against the meter proof."""
import argparse
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import shutil
import subprocess

from lower import EXECUTED, EXTERNAL, lower, require

HERE = Path(__file__).resolve().parent
METER = HERE.parent / "meter"
FLOW = METER / "flow"
spec = spec_from_file_location("meter_component", METER / "check.py")
meter = module_from_spec(spec)
spec.loader.exec_module(meter)
ROOT = meter.ROOT
MODULES = ("LiveHeap", "LiveFlow", "LiveProof")
HOST_ERR = "soroban-env-host-30.0.1/src/host/error.rs"
INCLUDES = (
    "soroban_env_host::budget", "soroban_env_host::host::error::_::try_borrow_mut_or_err",
    "core::cell::_::try_borrow_mut", "core::cell::_::new", "core::cell::is_writing",
    "core::cell::RefCell", "core::cell::Cell", "core::cell::BorrowRefMut", "core::cell::RefMut",
    "core::cell::BorrowMutError", "core::cell::_::drop", "core::cell::_::deref_mut",
    "core::result::_::map_err", "core::result::_::branch", "core::result::_::from_residual",
    "core::cell::UNUSED", "alloc::rc::_::deref", "alloc::rc::Rc", "alloc::rc::_::inner",
    "alloc::rc::RcInner", "soroban_env_host::host::error::_::from",
    "core::ptr::non_null::_::as_mut", "core::ptr::non_null::_::as_ref")


def origins(doc):
    data = doc["translated"]
    target, = data["target_information"]
    require(target["key"] == "x86_64-unknown-linux-gnu" and target["value"]["target_pointer_size"] == 8,
            "unexpected host platform")
    files = {f["id"]: f for f in data["files"] if f}
    rows = {}
    for i in sorted(EXECUTED | EXTERNAL):
        f = data["fun_decls"][i]
        meta = f["item_meta"]
        name = next(iter(meta["name"][-1].values()))[0]
        span = meta["span"]["Untagged"]["data"]
        source = files[span["file_id"]]
        path = source["name"]["Local"]
        require(not meta["is_local"] and f["def_id"] == i, "expected a dependency body")
        if i in EXECUTED or i == 26:
            require(isinstance(f["body"], dict) and "Structured" in f["body"], f"opaque body {i}")
        row = dict(name=name, file=path, line=span["beg"]["line"],
                   role="executed" if i in EXECUTED else "meter" if i == 26 else "primitive")
        if i in (11, 12, 26):
            require(path.endswith("/" + meter.BUDGET) and
                    (name, row["line"]) == {11: ("charge", 1404), 12: ("bulk_charge", 1388),
                                             26: ("charge", 246)}[i], "wrong charge body")
        rows[str(i)] = row
    return rows


def check(base, out):
    pins = json.loads((HERE / "pins.json").read_text())
    flow = json.loads((FLOW / "pins.json").read_text())
    parent = json.loads((METER / "pins.json").read_text())

    def sources():
        for pin in (pins, flow, parent):
            meter.verify(ROOT, pin["sources"])

    sources()
    report = json.loads((base / "report.json").read_text())
    require(report["format"] == "srbl-x3-fuel-flow-v1" and report["pins"] == flow and
            report["status"] == "conditional_segment", "wrong flow bundle")
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2",
               CARGO_TARGET_DIR=str(out / "target"))
    for name in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER",
                 "RUSTC_WORKSPACE_WRAPPER", "LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(name, None)

    def run(label, args, cwd=out):
        log = out / (label + ".log")
        with log.open("w") as stream:
            subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           check=True, timeout=1200)
        return log.read_text()

    tool = Path(env["AENEAS_HOME"]).expanduser().resolve() / "charon"
    require(run("charon-version", [tool, "version"]).strip() == parent["charon"], "toolchain changed")
    manifest = (meter.HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "fuel.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(meter.HOST / "host.lock", out / "Cargo.lock")
    (out / "fuel.rs").write_text("extern crate soroban_env_host;\n")
    meta = json.loads(run("metadata", ["cargo", "metadata", "--offline", "--locked", "--format-version",
                                      "1", "--filter-platform", "x86_64-unknown-linux-gnu"]))
    crates = {p["name"] + "-" + p["version"]: Path(p["manifest_path"]).parent
              for p in meta["packages"]}
    for path, digest in {**parent["crates"], **pins["crates"]}.items():
        crate, suffix = path.split("/", 1)
        require(meter.sha(crates[crate] / suffix) == digest, f"crate changed {path}")
    llbc = out / "live.llbc"
    run("charon", [tool, "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
                   "--start-from", "soroban_env_host::budget::Budget::charge",
                   "--start-from", "soroban_env_host::budget::Budget::bulk_charge",
                   *(part for path in INCLUDES for part in ("--include", path)),
                   "--dest-file", llbc, "--", "--locked", "--lib"])
    data = json.loads(llbc.read_text())
    require(meter.mir_digest(data) == pins["mir"] and origins(data) == pins["origins"], "MIR changed")
    generated, visits = lower(data)
    require(visits == pins["visits"], "unexpected call traces")
    lean = out / "lean"
    module = lean / "Meter"
    module.mkdir(parents=True)
    live = lean / "LiveFlow.lean"
    live.write_text(generated)
    require(meter.sha(live) == pins["generated"], "live place program changed")
    # Only import pinned source from the flow bundle, never an existing olean.
    for path, digest in (("Meter/Types.lean", parent["generated"]["Types.lean"]),
                         ("Meter/Funs.lean", parent["adapted"]),
                         ("DefaultMethods.lean", flow["adapted"])):
        shutil.copyfile(base / "lean" / path, lean / path)
        require(meter.sha(lean / path) == digest, f"wrong dependency {path}")
    shutil.copyfile(meter.EXTERNAL, module / "TypesExternal.lean")
    shutil.copyfile(METER / "FunsExternal.lean", module / "FunsExternal.lean")
    run("build", ["lake", "build", "SorobanLean.Host.Meter", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(lean)

    def compile_lean(src, dest, root):
        return run(src.stem, ["lake", "env", "lean", "--root=" + str(root), "-o", dest, src],
                   ROOT / "aeneas-bridge")

    def proofs(src, names, expected):
        logs = []
        for name in names:
            folder = lean if name == "LiveFlow" else src
            logs.append(compile_lean(folder / (name + ".lean"), lean / (name + ".olean"), folder))
        require(meter.statements("\n".join(logs)) == expected, f"changed statements in {src}")

    for name in ("TypesExternal", "Types", "FunsExternal", "Funs"):
        compile_lean(module / (name + ".lean"), module / (name + ".olean"), lean)
    compile_lean(meter.COUNTER, lean / "FuelCounter.olean", meter.COUNTER.parent)
    proofs(METER, meter.PROOFS, parent["statements"])
    compile_lean(FLOW / "Adapters.lean", lean / "Adapters.olean", FLOW)
    compile_lean(lean / "DefaultMethods.lean", lean / "DefaultMethods.olean", lean)
    proofs(FLOW, ("Access", "Transfer", "Aligned"), flow["statements"])
    proofs(HERE, MODULES, pins["statements"])
    sources()
    require(meter.sha(live) == pins["generated"], "changed generated program")
    summary = dict(format="srbl-x3-live-writeback-v1", status="conditional_segment", pins=pins,
                   production_import_equivalence="open", parent="srbl-x3-fuel-flow-v1",
                   assumptions=[
                       "Trusted Charon, LLBC specialization, scalar model and parent meter adapters.",
                       "Live valid Rc allocation and projections. Primitive pointer casts preserve addresses.",
                       "UnsafeCell and Cell get/replace operate on their designated fields.",
                       "No-input charges, projected XDR errors, no panic/unwind. No diagnostics modeled.",
                       "Shared implementation at budget.rs:246 linked by pinned source and call target.",
                       "Enabled-store prefix assumes VM access and matching host budget pointer."])
    (out / "report.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return summary["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--flow", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.flow.resolve(), args.out.resolve()))
