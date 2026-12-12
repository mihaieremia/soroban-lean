"""Check both Lean libraries. Run --snapshot to inspect current API fingerprints."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
BRIDGE = ROOT / "aeneas-bridge"
FIXTURE = Path(__file__).with_name("lean_api.lean").resolve()
BASELINE = ROOT / "baseline/lean.json"


def snapshot(output):
    """Fingerprint name/type pairs per module, excluding internal compiler details."""
    libraries, modules = {}, {}
    for line in output.splitlines():
        audit = re.fullmatch(r"(SorobanLean(?:Aeneas)?): (\d+) declarations audited; axioms used: \[(.*)\]", line)
        if audit:
            libraries[audit[1]] = {"audited": int(audit[2]), "axioms": sorted(audit[3].split(", "))}
        if line.startswith("IMPORTS "):
            name, imports = json.loads(line[8:])
            modules[name] = {"imports": sorted(set(imports) - {"Init"}), "signatures": []}
        if line.startswith("TYPE "):
            modules[name]["signatures"].append(line[5:])
    if set(libraries) != {"SorobanLean", "SorobanLeanAeneas"} or not modules:
        raise ValueError("Missing Lean API or axiom audit")
    for record in modules.values():
        signatures = sorted(record.pop("signatures"))
        record["exports"] = len(signatures)
        record["sha256"] = hashlib.sha256("\n".join(signatures).encode()).hexdigest()
    return {"libraries": libraries, "modules": modules}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", action="store_true", help="print JSON without modifying the baseline")
    args = parser.parse_args()
    for cwd in (ROOT, BRIDGE):
        subprocess.run(["lake", "build"], cwd=cwd, check=True, stdout=sys.stderr)
    storage = FIXTURE.with_name("lean_storage.lean")
    subprocess.run(["lake", "env", "lean", "--root", storage.parent, storage],
                   cwd=BRIDGE, check=True, stdout=sys.stderr)
    run = subprocess.run(["lake", "env", "lean", "--root", FIXTURE.parent, FIXTURE],
                         cwd=BRIDGE, text=True, stdout=subprocess.PIPE)
    if run.returncode:
        sys.exit("\n".join(s for s in run.stdout.splitlines() if not s.startswith(("TYPE ", "IMPORTS "))))
    current = snapshot(run.stdout)
    if args.snapshot:
        print(json.dumps(current, sort_keys=True, indent=2))
        return
    old = json.loads(BASELINE.read_text())
    for name, info in current["libraries"].items():
        if info["axioms"] != old["libraries"][name]["axioms"]:
            sys.exit(f"{name} axiom set changed: {info['axioms']}")
        print(name, info)
    failed = []
    for name, expected in old["modules"].items():
        actual = current["modules"].get(name, {})
        if actual.get("sha256") != expected["sha256"]:
            failed.append(name)
        if actual.get("imports") != expected["imports"]:
            print(f"{name} imports changed: {actual.get('imports')}")
    if failed:
        sys.exit("Review missing or changed exports: " + ", ".join(failed))
    print("Lean API and tactic compatibility passed")


if __name__ == "__main__":
    main()
