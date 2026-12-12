"""Recheck one bounded local repair against the independent fee proposition."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

FEE = Path(__file__).resolve().parents[2] / "examples/fee-split"


def exercise(out, packet):
    out.mkdir(parents=True)
    source = FEE / "additional/ExactFee.lean"
    template = out / "hole.lean"
    template.write_text(source.read_text().replace("\n  omega\n", "\n  srbl_hole\n", 1))
    args = [os.environ["SRBL_BIN"], "prove", "--manifest", FEE / "exact-fee.json",
            "--signatures", FEE / "additional/Signatures.lean", "--frozen", packet,
            "--property", "exact-fee", "--template", template, "--out", out / "trial",
            "--attempts", "4", "--json"]
    for index, tactic in enumerate(["sorry", "axiom unrelated : False", "exact True.intro", "omega"]):
        path = out / f"candidate-{index}.json"
        path.write_text(json.dumps([tactic]))
        args.extend(["--candidate", path])
    data = json.loads(subprocess.check_output(args, cwd=out))
    assert [a["status"] for a in data["attempts"]] == ["rejected"] * 3 + ["candidate_checked"]
    assert data["independent"]["proof_sha256"] == sha256(source.read_bytes()).hexdigest()
    assert data["independent"]["review"] == "required"
    print(json.dumps(data["independent"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--packet", type=Path, required=True)
    args = parser.parse_args()
    exercise(args.out.resolve(), args.packet.resolve())
