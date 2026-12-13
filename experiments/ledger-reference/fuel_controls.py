"""Reject displaced prepayment and an incorrect intermediate memory observation."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from check import digest, require
from observe import replay


def controls(evidence, observations, out):
    out.mkdir(parents=True)
    data = observations / "observations.json"
    baseline = json.loads((observations / "report.json").read_text())
    require(digest(data) == baseline["observations_sha256"] and
            digest(evidence / "report.json") == baseline["reference_report_sha256"],
            "different observations or reference")
    traces = json.loads(data.read_text())
    (out / "observations.json").write_bytes(data.read_bytes())
    (out / "observer").symlink_to(observations / "observer", target_is_directory=True)
    replay(evidence, out, traces)
    shifted = deepcopy(traces)
    steps = shifted[0]["steps"]
    steps[1]["fuel"], steps[3]["fuel"] = steps[3]["fuel"], steps[1]["fuel"]
    try:
        replay(evidence, out, shifted)
    except ValueError as err:
        require(str(err) == "fuel boundary drift", "wrong fuel rejection")
    else:
        raise ValueError("accepted displaced prepayment")
    wrong = deepcopy(traces)
    wrong[0]["steps"][2]["net"] -= 1
    changed = out / "changed"
    changed.mkdir()
    try:
        replay(evidence, changed, wrong)
    except subprocess.CalledProcessError:
        log = (changed / "Replay.log").read_text()
        require("rfl" in log and "observation_" in log and "sorryAx" in log, "wrong Lean rejection")
    else:
        raise ValueError("accepted changed memory observation")
    print("baseline matched, shifted fuel and incorrect memory rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("evidence", "observations", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    controls(args.evidence.resolve(), args.observations.resolve(), args.out.resolve())
