"""Compare two local srbl bench directories. This provides no approval."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

PANEL = Path(__file__).resolve().parents[1] / "panel.lock.json"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def subject(folder, case, row):
    key = case["id"]
    require(row["id"] == key and row["status"] == "checked", f"{key} incomplete")
    root = folder / key
    path = root / "summary.json"
    require(digest(path) == row["summary_sha256"], f"{key} summary changed")
    data = json.loads(path.read_bytes())
    governor = key == "script3-governor"
    require(data["status"] == "checked" and data["review"] == row["review"] == "required"
            and data["wasm_export"] == "open" and row["exit"] == 0
            and row["summary"] == f"{key}/summary.json", f"{key} inconsistent evidence tier")
    if governor:
        require(data["id"] == key and data["revision"] == case["revision"]
                and data["proof_sha256"] == digest(root / "Governor.lean"), "Governor proof changed")
        for name, expected in case["wasm_sha256"].items():
            path = root / "source/target" / case["target"] / "release" / name
            require(digest(path) == expected, f"Governor build input changed: {name}")
    else:
        require(data["case"] == case and data["panel_sha256"] == digest(PANEL), f"{key} inputs changed")
    scan = json.loads((root / "scan.json").read_bytes())
    inventory = scan["packages"][case["package"]] if "packages" in scan else scan
    names = [entry["name"] for entry in inventory["endpoints"]]
    require(len(names) == len(set(names)) == row["exports"] and case["endpoint"] in names
            and sorted(set(names) - {case["endpoint"]}) == row["excluded"], f"{key} inventory differs")
    proof = root / ("lean.log" if governor else "proof.log")
    observation = root / ("observe.log" if governor else "wasm.log")
    require("test result: ok. 1 passed" in observation.read_text(), f"{key} observation missing")
    records = [json.loads(line.split(" ", 1)[1]) for line in proof.read_text().splitlines()
               if line.startswith("SRBL_THEOREM_TYPE ")]
    types = {x["name"]: sha256(x["type"].encode()).hexdigest() for x in records}
    adapter = PANEL.parent / "external" / key.split("-")[-1]
    if governor:
        expected = json.loads((adapter / "types.json").read_bytes())
    else:
        locked = json.loads((adapter / "subject.json").read_bytes())
        require(data["subject"] == locked and locked["review_id"] == case["review_id"],
                f"{key} review subject changed")
        expected = locked["theorem_type_sha256"]
    require(len(records) == len(expected) and types == expected == row["theorems"] == data["theorems"],
            f"{key} statements differ")
    for rel, value in data.get("files", {}).items():
        target = (root / rel).resolve()
        require(target.is_relative_to(root) and digest(target) == value, f"{key} changed file {rel}")
    files = ("Governor.lean", "mapping.json", "harness/src/lib.rs") if governor else ("Root.lean", "Proof.lean", "slice.txt")
    wasm = {"stellar-increment": "observe/increment.wasm", "script3-governor": "harness/governor.wasm",
            "oz-capped": "source/examples/fungible-capped/capped.wasm"}[key]
    artifact = root / wasm
    require(digest(artifact) == data["wasm_sha256"] == row["wasm_sha256"] ==
            case["wasm_sha256"][case["package"].replace("-", "_") + ".wasm"], f"{key} artifact differs")
    require(data.get("subject", data)["assumptions"] == row["assumptions"], f"{key} assumptions differ")
    require(row["revision"] == case["revision"] and row["endpoint"] == case["endpoint"]
            and data["wasm_test"] == row["wasm_test"] == "passed"
            and data["extracted_source"] == row["extracted_source"] == "proved_under_assumptions",
            f"{key} scope differs")
    return dict(id=key, revision=row["revision"], endpoint=row["endpoint"], types=types,
                assumptions=row["assumptions"], exports=row["exports"], excluded=row["excluded"],
                wasm_bytes=artifact.stat().st_size, wasm_sha256=digest(artifact),
                files={name: digest(root / name) for name in files})


def check_scorecard(folder, report, cases):
    require(report["panel_sha256"] == digest(PANEL), "panel changed")
    require(report["format"] == "srbl-panel-result-v1" and report["exit_code"] == 3
            and report["attempted"] == report["checked"] == len(cases)
            and report["blocked"] == report["reviewed"] == report["independently_accepted"] == 0
            and report["production"] == "pending", "expected a complete unsigned technical panel")
    rows = report["rows"]
    return [subject(folder, case, row) for case, row in zip(cases, rows, strict=True)]


def compare(first, second):
    require(not first.samefile(second), "supply two different runs")
    cases = json.loads(PANEL.read_bytes())["cases"]
    runs = []
    for folder in (first, second):
        report = json.loads((folder / "scorecard.json").read_bytes())
        subjects = check_scorecard(folder, report, cases)
        rows = report["rows"]
        runs.append((subjects, [row["seconds"] for row in rows], digest(folder / "scorecard.json")))
    require(runs[0][0] == runs[1][0], "properties, extraction, assumptions or artifacts differ")
    return dict(format="srbl-panel-comparison-v1", panel_sha256=digest(PANEL), review="required",
                scores=[r[2] for r in runs], seconds=[r[1] for r in runs], cases=runs[0][0])


def recheck_increment(first, second, out):
    """Run the pinned checker twice on the actual binaries from the observers."""
    checker = PANEL.parents[1] / "experiments/wasm/increment/recheck.py"
    out.mkdir(parents=True)
    reports = []
    for label, folder in (("first", first), ("second", second)):
        wasm = folder / "stellar-increment/observe/increment.wasm"
        dest = out / label
        subprocess.run([sys.executable, "-I", checker, wasm, "--out", dest],
                       check=True, stdout=subprocess.DEVNULL)
        report = json.loads((dest / "report.json").read_bytes())
        require(report["artifact"] == digest(wasm) and report["status"] == "proved_under_assumptions"
                and report["review"] == "required" and report["export"] == "increment"
                and report["lean_log_sha256"] == digest(dest / "lean.log"), "incomplete Increment replay")
        reports.append(report)
    timings = [report.pop("seconds") for report in reports]
    logs = [report.pop("lean_log_sha256") for report in reports]
    require(reports[0] == reports[1], "Increment certificate subjects differ")
    return dict(certificate=reports[0], seconds=timings, lean_logs=logs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    parser.add_argument("--increment-out", type=Path, help="recheck both observed Increment artifacts")
    args = parser.parse_args()
    result = compare(args.first.resolve(), args.second.resolve())
    if args.increment_out:
        result["increment_export"] = recheck_increment(args.first, args.second, args.increment_out)
    print(json.dumps(result, indent=2))
