"""Fresh installed checks retain the same source theorem across policies."""
import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def exercise(out):
    out.mkdir(parents=True)
    records = []
    for scope, code in [("extracted_source", 0), ("wasm_export", 3)]:
        cmd = [os.environ["SRBL_BIN"], "check", "--manifest", ROOT / "examples/fee-split/exact-fee.json",
               "--goals", ROOT / "examples/verification/fee.goals.json", "--require", scope, "--offline",
               "--technical", "--json", "--out", scope]
        p = subprocess.run(cmd, text=True, capture_output=True, cwd=out)
        (out / f"{scope}.json").write_text(p.stdout)
        (out / f"{scope}.log").write_text(p.stderr)
        assert p.returncode == code, (p.returncode, p.stdout, p.stderr)
        result = json.loads(p.stdout)
        assert result["exit_code"] == code
        claim, = result["claims"]
        assert claim["review"] == "required"
        assert claim["evidence"]["extracted_source"] == "proved_under_assumptions"
        assert claim["evidence"]["wasm_test"] == "passed"
        assert claim["evidence"]["wasm_export"] == "open"
        assert ("whole_export_correspondence" in claim["missing"]) == (code == 3)
        records.append(claim["subject"])
    assert records[0] == records[1]
    print(json.dumps(records[0]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    exercise(parser.parse_args().out.resolve())
