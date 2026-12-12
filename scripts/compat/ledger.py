"""Verify retained evidence references and dependency states against the frozen task registry."""
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
DOCS = ROOT / "docs/verification"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    registry = json.loads((DOCS / "backlog.json").read_bytes())["tasks"]
    ledger = json.loads((DOCS / "ledger.json").read_bytes())
    rows = ledger["tasks"]
    require(len(registry) == len(rows) and set(rows) == {case["id"] for case in registry}, "task set changed")
    states = {}
    seen = set()
    for case in registry:
        key = case["id"]
        row = rows[key]
        require(all(row[k] == case[k] for k in ("owner", "paths", "depends")), f"{key} assignment mismatch")
        require(set(row["depends"]) <= seen, f"{key} registry out of order")
        seen.add(key)
        state = row["state"]
        require(state in ("planned", "active", "review", "blocked", "accepted"), f"{key} state")
        states.setdefault(state, []).append(key)
        require(row["next"] and row["base"] and row["tests"], f"{key} missing run details")
        if state == "accepted":
            require(all(rows[d]["state"] == "accepted" for d in row["depends"]), f"{key} dependency incomplete")
        if state == "blocked":
            require(row["blockers"], f"{key} missing blocker")
        require(row["evidence"] and set(row["evidence"]) == set(row["sha256"]), f"{key} missing evidence")
        for name, digest in row["sha256"].items():
            file = (ROOT / name).resolve()
            require(file.is_relative_to(ROOT) and file.is_file(), f"{key} missing {name}")
            require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, f"{key} stale evidence {name}")
    subprocess.run(["git", "ls-files", "--error-unmatch", "--",
                    *sorted({f for r in rows.values() for f in r["evidence"]})],
                   cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    print(json.dumps(states))


if __name__ == "__main__":
    main()
