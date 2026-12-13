"""Re-extract meter error constructors and specialize the projected evaluation offline."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from meter import check as meter
from metererror.lower import dirty_localize, localize, select
from evaluation.check import DEPS as EVALUATION_DEPS

ROOT, require = meter.ROOT, meter.require
DEPS = ("evaluation", *EVALUATION_DEPS)
MODULES = ("MeterDomain", "MeterFrom", "Pack", "ChargeError", "Bound")


def check(bundle, out):
    pins = json.loads((HERE / "pins.json").read_text())
    parent = json.loads((HERE.parent / "meter/pins.json").read_text())
    for dep in DEPS:
        report = json.loads((bundle / dep / "report.json").read_text())
        frozen = HERE.parent / dep / "pins.json"
        require(report["pins"] == json.loads(frozen.read_text()) and
                meter.sha(frozen) == pins["imports"][dep] and
                report["production_import_equivalence"] == "open", "stale " + dep)
    meter.verify(ROOT, pins["sources"])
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

    budget = "soroban_env_host::budget"
    refill = "soroban_env_host::vm::fuel_refillable"
    cases = (
        ("errors", "raw", [budget+"::Budget::"+name for name in
         ("charge", "bulk_charge", "get_wasmi_fuel_remaining")],
         (budget, "soroban_env_host::host::error"), localize),
        ("dirty", "dirtyRaw", [refill+"::FuelRefillable::add_fuel_to_vm"],
         (refill, "soroban_env_host::host::error::_::err"), dirty_localize))
    for mode, name, roots, includes, transform in cases:
        target = out / (mode + ".llbc")
        includes += ("soroban_env_common::error", "soroban_env_common::val", "core::convert",
                     "stellar_xdr::generated::sc_error_type", "stellar_xdr::generated::sc_error_code",
                     "stellar_xdr::generated::contract_cost_type::ContractCostType")
        run(mode, [tool / "charon", "cargo", "--preset=aeneas", "--duplicate-defaulted-methods",
                   *(part for root in roots for part in ("--start-from", root)),
                   *(part for item in includes for part in ("--include", item)),
                   "--dest-file", target, "--", "--locked", "--lib"])
        data = json.loads(target.read_text())
        require(meter.mir_digest(data) == pins[mode]["original"], "changed production MIR")
        modified = transform(data)
        require(meter.mir_digest(modified) == pins[mode]["localized"], "changed localized MIR")
        (out / (name + ".llbc")).write_text(json.dumps(modified))
        run(name, [tool / "aeneas", "-backend", "lean", "-use-lean-modules", "false", name + ".llbc"])
        lean = out / (name[0].upper() + name[1:] + ".lean")
        require(meter.sha(lean) == pins[mode]["translation"], "changed raw translation")

    shared = bundle / "delivery/Meter/Types.lean"
    require(meter.sha(shared) == pins["shared"], "changed meter enums")
    generated = out / "MeterFrom.lean"
    generated.write_text(select((out / "Raw.lean").read_text(), shared.read_text(),
                                (out / "DirtyRaw.lean").read_text()))
    require(meter.sha(generated) == pins["adapted"], "selected constructors changed")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *(bundle / dep for dep in DEPS)]))

    def build(name, contents, expected=0, directory=out):
        src = directory / (name + ".lean")
        src.write_text(contents)
        log = directory / (name + ".log")
        with log.open("w") as stream:
            run_env = dict(env, LEAN_PATH=str(directory) + os.pathsep + env["LEAN_PATH"])
            result = subprocess.run(["lake", "env", "lean", "--root=" + str(directory),
                "-o", directory / (name + ".olean"), src], cwd=ROOT / "aeneas-bridge",
                env=run_env, stdout=stream, stderr=subprocess.STDOUT, timeout=600)
        require(result.returncode == expected, f"unexpected status, see {log}")
        return log.read_text()

    sources = {n: (generated if n == "MeterFrom" else HERE / (n+".lean")).read_text() for n in MODULES}
    logs = [build(n, code) for n, code in sources.items()]
    require(meter.statements("\n".join(logs)) == pins["statements"], "theorem drift")
    bad = out / "wrongCode"
    bad.mkdir()
    build("MeterFrom", sources["MeterFrom"].replace("MeterScErrorCode.InternalError",
          "MeterScErrorCode.InvalidInput", 1), directory=bad)
    log = build("Pack", sources["Pack"], 1, bad)
    require("MeterError.packed" in log and "Tactic `rfl` failed" in log, "wrong code rejection")
    log = build("Lost", sources["ChargeError"].replace("Escalation.construct h (payload dirty) message s",
        "(⟨payload dirty, none⟩, s)", 1), 1)
    require("MeterError.diagnostics" in log and "error:" in log and "timeout" not in log,
            "diagnostic effect control failed")
    meter.verify(ROOT, pins["sources"])
    result = dict(format="srbl-x3-metererror-v1", status="conditional_composition", pins=pins,
                  production_import_equivalence="open",
                  assumptions=["Trusted extraction and dependency-closed declaration selection.",
                               "Uses projected charge, trap transport, diagnostics and evaluator.",
                               "Diagnostic hooks respect both state projections.",
                               "Remaining callback and cleanup simulations from evaluation."])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.bundle.resolve(), args.out.resolve()))
