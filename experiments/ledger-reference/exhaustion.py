"""Exercise the prepaid threshold on two separate builds using a public budget debit."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from check import ROOT, digest, require, runner
from observe import build


def limited(work):
    path = work / "main.rs"
    text = path.read_text()
    for marker, changed in [
        ("let budget = Budget::default();", """let budget = Budget::default();
    let prepay: u64 = args.next().unwrap().parse().unwrap();
    budget.bulk_charge(ContractCostType::WasmInsnExec, prepay, None).unwrap();"""),
        ("""    )
    .unwrap();
    let encoded = output.encoded_invoke_result.unwrap();""", """    );
    let error = match output {
        Err(err) => err,
        Ok(v) => v.encoded_invoke_result.unwrap_err(),
    };
    assert!(error.error.is_type(ScErrorType::Budget));
    assert!(error.error.is_code(ScErrorCode::ExceededLimit));
    let meter = budget.get_tracker(ContractCostType::WasmInsnExec).unwrap();
    println!("{} {} {} {}", meter.iterations - prepay,
        budget.get_tracker(ContractCostType::DispatchHostFunction).unwrap().iterations,
        budget.get_cpu_insns_consumed().unwrap(), budget.get_mem_bytes_consumed().unwrap());
}""")
    ]:
        require(text.count(marker) == 1, "changed template")
        if marker.startswith("    )"):
            text = text.split(marker)[0] + changed + "\n"
        else:
            text = text.replace(marker, changed)
    path.write_text(text)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="4")
    for key in ("CARGO_TARGET_DIR", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
        env.pop(key, None)
    with (work / "limited.log").open("w") as log:
        subprocess.run(["cargo", "build", "--locked", "--offline"], cwd=work, env=env, check=True,
                       stdout=log, stderr=subprocess.STDOUT, timeout=600)
    return work / "target/debug/srbl-host30"


def trials(evidence, out):
    observer = build(evidence, out)
    plain = out / "original"
    runner(plain)
    a = limited(observer)
    b = limited(plain)
    require(digest(observer / "main.rs") == digest(plain / "main.rs"), "different harnesses")
    verify(evidence, out, a, b)


def verify(evidence, out, a, b):
    rows = []
    lean = """import Prepaid
open SorobanLean.Host LedgerIntegration
set_option maxRecDepth 8192
def ctx : LedgerContext.Info := ⟨30, 100, 0, Vector.replicate 32 0, 10000⟩
def atEntry (cpu : UInt64) : Budget.State :=
  ⟨⟨100000000, cpu, cpu⟩, ⟨41943040, 1278723, 1278723⟩⟩
"""
    wasm = evidence / "ledger/execution/guest/wasm/inventory.wasm"
    pin = json.loads((evidence / "report.json").read_text())["wasm_sha256"]
    require(digest(wasm) == pin, "different subject")
    for fuel in (156, 157, 230, 231, 304, 305):
        args = [wasm, "100", "10000", str(24797692 - fuel)]
        def run(exe):
            return subprocess.run([exe, *args], text=True, capture_output=True, timeout=30, check=True)
        measured = run(a)
        ref = run(b)
        require(measured.stdout == ref.stdout, "host results differ")
        paid, dispatch, cpu, peak = map(int, ref.stdout.split())
        phases = []
        for line in measured.stderr.splitlines():
            tag, phase, *values = line.split()
            require(tag == "SRBL_PHASE" and len(values) == 6, "malformed observation")
            phases.append((phase, *map(int, values)))
        require(phases[0][1] == fuel and phases[0][2] == 100000000 - 4 * fuel, "different starting fuel")
        require(paid == (157 if fuel >= 157 else 0) and peak == 1278723, "unexpected host usage")
        require(dispatch == (0 if fuel < 157 else 1 if fuel < 231 else 2), "unexpected dispatch count")
        after_guest = fuel == 305
        require([p[0] for p in phases] == ["supply", "return"] * (1 + int(fuel >= 231) + int(after_guest)),
                "wrong fuel boundary count")
        require([p[1] for p in phases[1::2]] == [paid] + [0] * (len(phases)//2 - 1), "wrong fuel returns")
        result = ".error (.hostError 7 5)"
        end = cpu
        if after_guest:
            end = phases[-1][2]
            require(end <= 100000000 < cpu, "missing post-guest exhaustion")
            result = ".ok (some (Value.fromU32 9999))"
        lean += f"""theorem budget_{fuel} : modeled ctx Meter.defaults (atEntry {phases[0][2]}) =
    ({result}, atEntry {end}) := by rfl
"""
        rows.append(dict(fuel=fuel, charged=paid, dispatch=dispatch, host_cpu=cpu, guest_boundary_cpu=end,
                         phases=phases, exhausted_after_guest=after_guest))
    source = out / "Threshold.lean"
    source.write_text(lean + "#assert_module_standard_axioms\n")
    env = dict(os.environ, LEAN_NUM_THREADS="3")
    paths = [evidence, evidence / "ledger", evidence / "ledger/extraction",
             evidence / "abi/30.0.1", evidence / "budget/lean"]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    with (out / "Threshold.log").open("w") as log:
        subprocess.run(["lake", "--dir", ROOT / "aeneas-bridge", "env", "lean",
                        "--root=" + str(out), source], cwd=ROOT, env=env, stdout=log,
                       stderr=subprocess.STDOUT, check=True, timeout=300)
    report = dict(status="observed_and_replayed", production_import_equivalence="open",
                  wasm_sha256=pin, theorem_source_sha256=digest(source), trials=rows,
                  outer_result="Budget/ExceededLimit", scope="guest and fuel settlement only")
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["status"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    trials(args.evidence.resolve(), args.out.resolve())
