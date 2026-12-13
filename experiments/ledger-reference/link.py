"""Fresh production deadline extraction, compiled guest, enforcing host and composed Lean proof."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from check import HERE, ROOT, digest, require

EXTRACTION = HERE.parent / "host-extraction"
STATEMENT = "fa0d7e8e408ccc012a777df881d437525d6fc86c4ed6a49189c8e35758545808"


def link(out):
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="3")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "SRBL_WASM", "PYTHONPATH"):
        env.pop(key, None)

    def run(label, *cmd):
        with (out / f"{label}.log").open("w") as stream:
            subprocess.run(cmd, check=True, cwd=ROOT / "aeneas-bridge", env=env,
                           stdout=stream, stderr=subprocess.STDOUT, timeout=1800)

    host, guest = out / "extraction", out / "execution"
    with ThreadPoolExecutor(max_workers=2) as pool:
        a = pool.submit(run, "host", sys.executable, EXTRACTION / "check.py", "--out", host)
        b = pool.submit(run, "guest", sys.executable, HERE / "check.py", "--out", guest)
        a.result()
        b.result()
    wasm = guest / "guest/wasm/inventory.wasm"
    evidence = json.loads((guest / "report.json").read_text())
    extraction = json.loads((host / "report.json").read_text())
    env.update(SRBL_WASM=str(wasm), LEAN_PATH=os.pathsep.join(map(str, (out, host))))
    files = [EXTRACTION / "Deadline.lean", HERE / "Remaining.lean", HERE / "Link.lean"]
    inputs = {path.name: digest(path) for path in files}
    require(inputs["Deadline.lean"] == extraction["pins"]["sources"]["experiments/host-extraction/Deadline.lean"]
            and inputs["Remaining.lean"] == evidence["proof_sha256"], "proof inputs differ")
    for path in files:
        run(path.stem, "lake", "env", "lean", "--root=" + str(path.parent),
            "-o", out / (path.stem + ".olean"), path)
    rows = [json.loads(line.split(" ", 1)[1]) for line in (out / "Link.log").read_text().splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    require(len(rows) == 1 and rows[0]["name"] == "LedgerLink.linked"
            and hashlib.sha256(rows[0]["type"].encode()).hexdigest() == STATEMENT, "linked statement drift")
    require(digest(wasm) == evidence["wasm_sha256"] and inputs == {p.name: digest(p) for p in files},
            "subject changed during replay")
    report = dict(status="proved_under_assumptions", production_import_equivalence="open",
                  assumptions=extraction["assumptions"] + [
                      "Successful instantiation, dispatch, both imports and sufficient execution resources.",
                      "Validated fixed guest layout and restricted instruction semantics."],
                  sources=inputs, statement_sha256=STATEMENT, wasm_sha256=digest(wasm),
                  extraction_sha256=digest(host / "report.json"), execution_sha256=digest(guest / "report.json"))
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(link(parser.parse_args().out.resolve()))
