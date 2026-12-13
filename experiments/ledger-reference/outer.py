"""Compare complete ordinary budget traces with the unmodified enforcing host."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess

from check import HERE, ROOT, digest, require, runner
from observe import build
import tracker


def instrument(work):
    path = work / "host/src/budget.rs"
    require(digest(path) == tracker.PIN, "different budget module")
    source = path.read_text()
    for marker, log in [
        ("// update tracker for reporting", '''eprintln!("CHARGE {:?} {} {}", ty, iterations,
                input.map_or_else(|| "-".to_owned(), |v| v.to_string()));'''),
        ("self.0.try_borrow_mut_or_err()?.mem_bytes.refund(amount);",
         '''eprintln!("REFUND {}", amount);''')
    ]:
        require(source.count(marker) == 1, "changed charge site")
        source = source.replace(marker, log + "\n        " + marker)
    path.write_text(source)


def compile_runner(work):
    path = work / "main.rs"
    source = path.read_text()
    marker = "let budget = Budget::default();"
    source = source.replace(marker, marker + '''
    let reserve: u64 = args.next().unwrap().parse().unwrap();
    let padding: u64 = args.next().unwrap().parse().unwrap();
    if padding > 0 {
        budget.bulk_charge(ContractCostType::MemCpy, 1, Some(padding)).unwrap();
    }
    if reserve > 0 {
        budget.bulk_charge(ContractCostType::WasmInsnExec, reserve, None).unwrap();
    }''')
    marker = """    )
    .unwrap();
    let encoded = output.encoded_invoke_result.unwrap();"""
    require(source.count(marker) == 1, "changed runner")
    source = source.replace(marker, '''    );
    let error = match &output {
        Err(err) => Some(err),
        Ok(v) => v.encoded_invoke_result.as_ref().err(),
    };
    if let Some(err) = error {
        assert!(err.error.is_type(ScErrorType::Budget));
        assert!(err.error.is_code(ScErrorCode::ExceededLimit));
        println!("budget {} {} {}", 41943040 - budget.get_mem_bytes_remaining().unwrap(),
                 budget.get_cpu_insns_consumed().unwrap(),
                 budget.get_mem_bytes_consumed().unwrap());
        return;
    }
    let output = output.unwrap();
    let encoded = output.encoded_invoke_result.unwrap();''')
    source = source.replace('{requested} {hex} {} {}",', '{requested} {hex} {} {} {}",')
    source = source.replace('        digest,\n', '        digest,\n        41943040 - budget.get_mem_bytes_remaining().unwrap(),\n')
    path.write_text(source)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="4")
    for key in ("CARGO_TARGET_DIR", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
        env.pop(key, None)
    with (work / "outer.log").open("w") as log:
        subprocess.run(["cargo", "build", "--locked", "--offline"], cwd=work, env=env, check=True,
                       stdout=log, stderr=subprocess.STDOUT, timeout=600)
    return work / "target/debug/srbl-host30"


def prepare(evidence, out):
    observer = build(evidence, out)
    original = out / "original"
    runner(original)
    instrument(observer)
    with ThreadPoolExecutor(max_workers=2) as pool:
        binaries = list(pool.map(compile_runner, (original, observer)))
    require(digest(original / "main.rs") == digest(observer / "main.rs"), "different harnesses")
    return binaries


def reference(evidence, binaries, out):
    wasm = evidence / "ledger/execution/guest/wasm/inventory.wasm"
    pin = digest(wasm)
    require(pin == json.loads((evidence / "report.json").read_text())["wasm_sha256"],
            "different ledger guest")

    def sample(available):
        initial = 100000000 - available
        # A single MemCpy costs 42 + floor(bytes / 8) and no memory.
        padding = (0, 24, 32, 8)[initial % 4]
        reserve = (initial - (42 + padding // 8 if padding else 0)) // 4
        def call(binary):
            return subprocess.run([binary, wasm, "100", "10000", str(reserve), str(padding)], check=True,
                                  text=True, capture_output=True, timeout=30)
        plain, observed = map(call, binaries)
        require(plain.stdout == observed.stdout, "host results differ")
        *result, net, cpu, peak = plain.stdout.split()
        require(result in (["budget"], ["30.0.1", "30", pin, "100", "10000", "000000030000270f"]),
                "unexpected host result")
        actions = [line for line in observed.stderr.splitlines() if not line.startswith("SRBL_PHASE ")]
        if padding:
            require(actions.pop(0) == f"CHARGE MemCpy 1 {padding}", "wrong CPU adjustment")
        if reserve:
            require(actions.pop(0) == f"CHARGE WasmInsnExec {reserve} -", "wrong precharge")
        return dict(available=available, initial=initial, cpu=int(cpu), net=int(net), peak=int(peak),
                    success=result != ["budget"]), actions

    baseline, full = sample(100000000)
    path = out / "actions.txt"
    path.write_text("\n".join(full) + "\n")
    require(baseline["success"] and digest(path) ==
            "d9a27ac2b4cb0ea9c6f326cd196d01335453c5d999d934e71a22b9737bbacfce",
            "different ordinary charge sequence")
    require(full[137] == "REFUND 1048592", "unexpected teardown")
    trials = [baseline]
    # Walk the first failure of every charge. The CPU count includes the
    # failed debit. A four-unit granularity comes from the public precharge.
    units = 0
    for i in range(170):
        row, actions = sample(4 * units)
        if i < 132:
            expected = full[:i + 1] + (full[137:138] if i >= 128 else [])
        elif i < 135:
            expected = full[:132 + (i - 132) * 2] + full[136:138]
        else:
            expected = full[:min(138 + i - 134, len(full))]
        require(actions == expected and row["success"] == (i == 169), f"unexpected stop at {i}")
        row["actions"] = len(actions)
        trials.append(row)
        if i == 132:
            require(row["cpu"] == 100000000, "wrong entry balance")
            units += 157
        elif i < 169:
            require(row["cpu"] > 100000000, "missing exhaustion")
            units += (row["cpu"] - 100000000 + 3) // 4
    for fuel in (156, 230, 304, 4355):
        row, _ = sample(809232 + 4 * fuel)
        require(not row["success"], "unexpected boundary success")
        trials.append(row)
    for available in (809231, 809859, 810154, 810155, 810449, 810450, 826654, 826655, 826657):
        row, _ = sample(available)
        require(row["success"] == (available >= 826655), "wrong exact CPU cutoff")
        trials.append(row)
    require(digest(wasm) == pin, "guest changed")
    return full, trials


BOUND_TYPES = {
    "Witness.concrete": "8cec582a183f481ef92c81988119e5c8cdef6e8e8d885ba5ce4fd3d4cf24e1d1",
    "artifact_cutoff": "01a66a7792194d752307370dda576751d2f19452c9b013d4963161476b774a25",
    "extracted_cutoff": "2090dd3d61b5a5f0f25490fdce6fe7506f97fe680f6394e93f12fe3a934f6848"
}


def events(lines, *, actions=True):
    values = []
    for line in lines:
        _, cost, n, arg = line.split()
        inp = "none" if arg == "-" else "some " + str(int(arg))
        event = f"⟨.{cost}, {inp}, {int(n)}⟩"
        values.append(".charge " + event if actions else event)
    return "[\n  " + ",\n  ".join(values) + "]"


def bound_source(full):
    return f"""import Cutoff
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
open LedgerPhase LedgerRates
def install : List Event := {events(full[:128], actions=False)}
def prepare : List Event := {events(full[128:132], actions=False)}
def post : List Event := {events(full[138:], actions=False)}

""" + (HERE / "Bound.lean.in").read_text()


def lean_source(full, trials):
    source = f"""import Outer
import SorobanLean.Host.ScValEncode
open SorobanLean.Host LedgerIntegration LedgerActions
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def output : Answer → Option (List UInt8)
  | .ok (some word) => (Value.tryU32 word).map (fun n => (ScValEncode.encode (.u32 n)).data.toList)
  | _ => none
theorem encoded : output (.ok (some (Value.fromU32 9999))) = some [0,0,0,3,0,0,39,15] := by
  simp only [output, Value.tryU32_fromU32, Option.map_some, ScValEncode.encode, ScValEncode.appendValue]
  rfl
def ctx : LedgerContext.Info := ⟨30,100,0,Vector.replicate 32 0,10000⟩
def install : List Action := {events(full[:128])}
def prepare : List Action := {events(full[128:132])}
def post : Answer → List Action
  | .error _ => []
  | .ok _ => {events(full[138:])}
def projected (n : UInt64) :=
  let initial := {{Meter.initial with cpu := {{Meter.initial.cpu with net := n, peak := n}}}}
  let b := LedgerOuter.frameModel ctx Meter.defaults initial install prepare 1048592 post
  (b.1, b.2.cpu.net, b.2.memory.net, b.2.memory.peak)
"""
    for row in trials:
        result = ".ok (some (Value.fromU32 9999))" if row["success"] else ".error (.hostError 7 5)"
        source += f"""theorem trial_{row['available']} : projected {row['initial']} =
    ({result}, {row['cpu']}, {row['net']}, {row['peak']}) := by rfl
"""
    return source + "#assert_module_standard_axioms\n"


def replay(evidence, out, binaries):
    full, rows = reference(evidence, binaries, out)
    env = dict(os.environ, LEAN_NUM_THREADS="3")
    paths = [evidence, evidence / "ledger", evidence / "ledger/extraction",
             evidence / "abi/30.0.1", evidence / "budget/lean"]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))

    def lean(label, source, reject=False):
        file = out / (label + ".lean")
        log = out / (label + ".log")
        file.write_text(source)
        with log.open("w") as stream:
            result = subprocess.run(["lake", "--dir", ROOT / "aeneas-bridge", "env", "lean",
                                     "--root=" + str(out), file], cwd=ROOT, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=600)
        text = log.read_text()
        if reject == "profile":
            require(result.returncode != 0 and "decide" in text and "artifact_cutoff uses [sorryAx]" in text,
                    f"unexpected profile control result in {log}")
        elif reject:
            require(result.returncode != 0 and "Tactic `rfl` failed" in text
                    and "trial_100000000 uses [sorryAx]" in text, f"unexpected control result in {log}")
        else:
            require(result.returncode == 0 and "declarations audited" in text, f"replay failed in {log}")
        return digest(file)

    bound = lean("Bound", bound_source(full))
    emitted = [json.loads(line.split(" ", 1)[1]) for line in (out / "Bound.log").read_text().splitlines()
               if line.startswith("SRBL_THEOREM_TYPE ")]
    require(len(emitted) == len(BOUND_TYPES) and {
        r["name"]: hashlib.sha256(r["type"].encode()).hexdigest() for r in emitted
    } == BOUND_TYPES, "universal cutoff statement changed")
    changed = full.copy()
    changed[138] = "CHARGE ValSer 2 4"
    lean("ChangedCharge", bound_source(changed), "profile")
    checked = lean("OuterReplay", lean_source(full, rows))
    original = lean_source(full, rows[:1])
    lean("ChangedRefund", original.replace("prepare 1048592 post", "prepare 1048591 post"), True)
    lean("MissingSerialization", lean_source(full[:138] + full[139:], rows[:1]), True)
    report = dict(status="observed_and_replayed", production_import_equivalence="open",
                  assumptions=["Single pinned fixture with sequence 100, TTL 10000 and default host rates.",
                               "Setup, refundable lifetime and successful postprocessing order are supplied.",
                               "Guest encoding and Budget/ExceededLimit error mapping are modeled."],
                  actions_sha256=digest(out / "actions.txt"), reference_sha256=digest(evidence / "report.json"),
                  observer_sha256=digest(out / "observer/host/src/budget.rs"),
                  harness_sha256=digest(out / "original/main.rs"), replay_sha256=checked,
                  cutoff=dict(status="proved_under_assumptions", available_cpu=826655,
                              initial_cpu_limit=100000000, starting_counts="all_uint64",
                              memory_limit=41943040, initial_memory=0,
                              source_sha256=bound, statement_types=BOUND_TYPES),
                  controls=["changed charge rejected", "changed refund rejected", "missing serialization rejected"],
                  trials=rows, successes=sum(r["success"] for r in rows), count=len(rows))
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["status"], len(rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    evidence, out = args.evidence.resolve(), args.out.resolve()
    require((evidence / "report.json").is_file(), "complete the integrated build first")
    replay(evidence, out, prepare(evidence, out))
