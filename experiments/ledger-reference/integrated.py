"""Rebuild the linked guest, ABI conversions and budget extraction in fresh directories."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

import fuel_cost
import tracker
from check import HERE, ROOT, digest, require

ABI = HERE.parent / "abi-extraction"
BUDGET = HERE.parent / "budget-extraction"
STATEMENT = "578f13910244f538b096e3bbbb9199154306ae65dc456ecc4150d1f7892db056"

TYPES = {
    "LedgerCutoff.cutoff": "d333c4120644ed96dc7ae747f60004958704beeb7e9c90bec43729376f7e8a65",
    "GuestBound.cutoff": "127a5cf44d9997e4e80782b101e1c9359c3431364d21b58e539444d391982f5c",
    "LedgerPhase.phase": "a6f3cf34ea2abf9c32be413c02560dee97ea2f9f114a9b90c2450bc0cfbe5d0e",
    "LedgerOuter.framed_agrees": "c746704eb95e7db80383e8b90d3a2c3db55eae19d3f5474016574d705dae2ed2",
    "LedgerOuter.agrees": "acd6fb5d35d32d2f60fdbfcf8eb7dfad8b3f97c50b1a0ffd7f8b3c8191cd18b9",
    "LedgerActions.peak_monotone": "fef1f1d40382bc3f9eb9780112311548ac2b6423e9be09b91fcf866d11db9747",
    "LedgerActions.sequence": "e94ab81518dd82782d1afd1c3dc382a3c85173f95922e12484f1203b6d958001",
    "LedgerActions.single": "94c286939fe75a2c11c5fc0bb8b3421438f95ad5b14f416375ed21839dec3aa1",
    "LedgerIntegration.metered_agrees": "5bbd2d513b6e1fb0677b94047c33a1c578f368f265fb6180ef852200b37ed4f7",
    "LedgerIntegration.prepaid": "ec86d07bc6b13221c2c2c1d3ac0393357c060dd11e00f0223674e749253d5a32",
    "FuelCounter.settle_exact": "0dc4777ff579aa0ed5e0ed67b1a54a8437c09d29c97f995d58273572553295cb",
    "FuelCounter.cpu_bound": "29d3a078d8a9afaa1a79b78c03f038daf06094a6e5662a657075637bae4f2b06",
    "FuelCounter.fresh_failure": "428282077832286e5fb4b864e5a98dca0edf0402a88af998f8aaa2ebef81f79d",
    "FuelCounter.fresh_success": "d135e42ea2389a12c7ec3e9880ba0e70d290b1609c6bced64108299a758a2680",
    "LedgerIntegration.settled_agrees": "c9fa2b6391d1c85d3354c958177d6247f88fe179efcdeb7aec0923f35b8a9dba",
    "LedgerIntegration.refill_agrees": "700bb014a3d56a7f67fee8039e815fafa31bf5ea15a43e2a55858029327ad3af",
    "LedgerIntegration.guest_agrees": "f0aacfb2787b0cef35b38b5a4de7f5ed68e70598537099cdff5a46aa16a7ca75",
    "LedgerIntegration.outcome": "1df037821daa5be71e44e418fb7b968254732d0f15ea8b680027c999d98254dd",
    "LedgerRates.aligned": "313b9dab166145c1338e159e480009d82345c42f4079ac889948c13407d280d9",
    "LedgerRates.sequence": "f46b6ccf66da557a3cffcd6607f30c1d9e6c61bc796368a67651a5336bc93e29",
    "LedgerRates.stable": "fba5a5062dba4726df22d2ce6c14930e49c155ff3623fcee65559995b5debe97",
    "LedgerIntegration.fromTables": "07ed16f483f7b95ae055f90098bd5caa36caf519cd38b132e048b5b27610af70"
}


def integrated(out):
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="3")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "SRBL_WASM", "PYTHONPATH", "CARGO_TARGET_DIR"):
        env.pop(key, None)

    def run(label, *cmd):
        with (out / f"{label}.log").open("w") as stream:
            subprocess.run(cmd, check=True, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           timeout=2400)

    jobs = {"abi": ABI / "check.py", "budget": BUDGET / "check.py", "ledger": HERE / "link.py"}
    with ThreadPoolExecutor(max_workers=3) as pool:
        futures = [pool.submit(run, k, sys.executable, v, "--out", out / k) for k, v in jobs.items()]
        for future in futures:
            future.result()
    reports = {k: json.loads((out / k / "report.json").read_text()) for k in jobs}
    ledger = out / "ledger"
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, ledger, ledger / "extraction",
                                                 out / "abi/30.0.1", out / "budget/lean"]))
    generated = out / "Tracker.lean"
    metadata = out / "budget/metadata.log"
    generated.write_text(tracker.generate(metadata))
    tracker.verify_vm_sources(metadata)
    prediction = fuel_cost.predict(metadata, ledger / "execution/guest/wasm/inventory.wasm")
    require(prediction["fuel"] == [157, 0, 0] and prediction["wasm_sha256"] == reports["ledger"]["wasm_sha256"],
            "fuel prediction differs from prepaid guest")
    sources = (ABI / "Conversion.lean", HERE / "Integrated.lean", generated,
               HERE / "Rates.lean", HERE / "FromTables.lean", HERE / "Outcome.lean",
               HERE / "GuestOutcome.lean", HERE / "Settlement.lean",
               HERE / "FuelCounter.lean", HERE / "Prepaid.lean",
               HERE / "Actions.lean", HERE / "Outer.lean",
               HERE / "Phase.lean", HERE / "GuestBound.lean", HERE / "Cutoff.lean")
    for src in sources:
        run(src.stem, "lake", "--dir", ROOT / "aeneas-bridge", "env", "lean",
            "--root=" + str(src.parent), "-o", out / (src.stem + ".olean"), src)
    rows = [json.loads(line.split(" ", 1)[1]) for line in (out / "Integrated.log").read_text().splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    require(len(rows) == 1 and rows[0]["name"] == "LedgerIntegration.linked"
            and hashlib.sha256(rows[0]["type"].encode()).hexdigest() == STATEMENT, "statement changed")
    rows = [json.loads(line.split(" ", 1)[1]) for module in (src.stem for src in sources[3:])
            for line in (out / (module + ".log")).read_text().splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    require(len(rows) == len(TYPES) and
            {r["name"]: hashlib.sha256(r["type"].encode()).hexdigest() for r in rows} == TYPES,
            "cost table statements changed")
    result = dict(status="proved_under_assumptions", production_import_equivalence="open",
                  assumptions=[s for report in reports.values() for s in report["assumptions"]] +
                              prediction["assumptions"] + ["Ordinary tracker initialization and VM dispatch order are modeled.",
                                                           "Outer setup, release and postprocessing traces are supplied."],
                  fuel_prediction=prediction,
                  vm_sources=tracker.VM, tracker_source_sha256=tracker.PIN, cost_categories=95, table_statements=TYPES,
                  sources={src.name: digest(src) for src in (*sources, HERE / "tracker.py", HERE / "fuel_cost.py")},
                  evidence={k: digest(out / k / "report.json") for k in jobs},
                  wasm_sha256=reports["ledger"]["wasm_sha256"], statement_sha256=STATEMENT,
                  proof_sha256=digest(HERE / "Integrated.lean"))
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(integrated(parser.parse_args().out.resolve()))
