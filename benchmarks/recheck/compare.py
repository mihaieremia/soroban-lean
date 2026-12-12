"""Compare two local srbl bench directories. This provides no approval."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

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
    proof = root / ("lean.log" if governor else "proof.log")
    observation = root / ("observe.log" if governor else "wasm.log")
    require("test result: ok. 1 passed" in observation.read_text(), f"{key} observation missing")
    records = [json.loads(line.split(" ", 1)[1]) for line in proof.read_text().splitlines()
               if line.startswith("SRBL_THEOREM_TYPE ")]
    types = {x["name"]: sha256(x["type"].encode()).hexdigest() for x in records}
    adapter = PANEL.parent / "external" / key.split("-")[-1]
    expected = (json.loads((adapter / "types.json").read_bytes()) if governor else
                json.loads((adapter / "subject.json").read_bytes())["theorem_type_sha256"])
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


def compare(first, second):
    require(first != second, "supply two different runs")
    cases = json.loads(PANEL.read_bytes())["cases"]
    runs = []
    for folder in (first, second):
        report = json.loads((folder / "scorecard.json").read_bytes())
        require(report["panel_sha256"] == digest(PANEL), "panel changed")
        rows = report["rows"]
        subjects = [subject(folder, case, row) for case, row in zip(cases, rows, strict=True)]
        runs.append((subjects, [row["seconds"] for row in rows], digest(folder / "scorecard.json")))
    require(runs[0][0] == runs[1][0], "properties, extraction, assumptions or artifacts differ")
    return dict(format="srbl-panel-comparison-v1", panel_sha256=digest(PANEL), review="required",
                scores=[r[2] for r in runs], seconds=[r[1] for r in runs], cases=runs[0][0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=Path)
    parser.add_argument("second", type=Path)
    args = parser.parse_args()
    print(json.dumps(compare(args.first.resolve(), args.second.resolve()), indent=2))
