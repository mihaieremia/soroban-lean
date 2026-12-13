"""Rebuild the linked guest, ABI conversions and budget extraction in fresh directories."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from check import HERE, ROOT, digest, require

ABI = HERE.parent / "abi-extraction"
BUDGET = HERE.parent / "budget-extraction"
STATEMENT = "578f13910244f538b096e3bbbb9199154306ae65dc456ecc4150d1f7892db056"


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
    for src in (ABI / "Conversion.lean", HERE / "Integrated.lean"):
        run(src.stem, "lake", "--dir", ROOT / "aeneas-bridge", "env", "lean",
            "--root=" + str(src.parent), "-o", out / (src.stem + ".olean"), src)
    rows = [json.loads(line.split(" ", 1)[1]) for line in (out / "Integrated.log").read_text().splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    require(len(rows) == 1 and rows[0]["name"] == "LedgerIntegration.linked"
            and hashlib.sha256(rows[0]["type"].encode()).hexdigest() == STATEMENT, "statement changed")
    result = dict(status="proved_under_assumptions", production_import_equivalence="open",
                  assumptions=[s for report in reports.values() for s in report["assumptions"]] +
                              ["The two supplied charge traces match the modeled imports."],
                  evidence={k: digest(out / k / "report.json") for k in jobs},
                  wasm_sha256=reports["ledger"]["wasm_sha256"], statement_sha256=STATEMENT,
                  proof_sha256=digest(HERE / "Integrated.lean"))
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(integrated(parser.parse_args().out.resolve()))
