"""Re-run a prepared suite from the shared locked descriptions alone."""
import argparse
import json
import os
from pathlib import Path
import subprocess


def check(condition, message):
    if not condition:
        raise ValueError(message)


def verify(suite, out):
    out.mkdir(parents=True)
    inputs = json.loads((suite / "lusterna.json").read_text())
    lines = []
    for prop in inputs["properties"]:
        method, = prop["kind"]["Rule"]["fns"]
        name = method.split("::")[-1]
        text = prop["natspec"]
        check(prop["locked"] is True and len(text.splitlines()) == 1, "Expected one locked sentence")
        lines.append(f"{name}: {text}")
    document = out / "requirements.md"
    document.write_text("\n".join(lines) + "\n")
    with (out / "command.log").open("w") as log:
        proc = subprocess.run([os.environ.get("SRBL_BIN", "srbl"), "verify", "--auto",
                               "--workspace", suite / "contract", "--design", document,
                               "--jobs", "4", "--require-coverage", "--out", out / "proofs", "--json"],
                              stdout=log, stderr=subprocess.STDOUT, timeout=1800)
    # Read the expected outcomes only after the verifier has finished.
    cases = json.loads((suite / "manifest.json").read_text())["cases"]
    expected = {"Proven": "proved_under_assumptions", "Refuted": "refuted"}
    code = int(any(c["expected"] == "Refuted" for c in cases))
    check(proc.returncode == code, f"Unexpected verifier exit {proc.returncode}. See {out}/command.log")
    report = json.loads((out / "proofs/source.json").read_text())
    rows = {(p, e): row for p, package in report["packages"].items()
            for e, row in package["endpoints"].items()}
    check(len(rows) == len(cases) == len(lines) > 0, "Incomplete benchmark")
    results = {}
    for case in cases:
        key = case["endpoint"]
        item = rows.pop((case["package"], key))
        check(f"{key}: {case['description']}" in lines and
              item["status"] == expected[case["expected"]] and item["replay"] == "passed" and
              item["translation_review"]["status"] == "matched" and item["statement_sha256"],
              f"Missing or unexpected evidence for {key}")
        results[case["id"]] = {k: item[k] for k in ("status", "statement_sha256", "replay")}
    (out / "outcomes.json").write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    print(f"{len(results)} expected outcomes replayed in {out}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path, help="Prepared directory created by run.py")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    verify(args.suite.resolve(), args.out.resolve())
