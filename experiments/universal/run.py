"""Rebuild the production certificate registry and independent x.3 component proofs."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# A component's status never changes the independently computed certificate count.
COMPONENTS = {
    "arg": ("srbl-x3-validation-v1", "component_proved"),
    "dispatch": ("srbl-x3-dispatch-v1", "component_proved"),
    "failure": ("srbl-x3-failure-v1", "conditional"),
    "flow": ("srbl-x3-fuel-flow-v1", "conditional_segment"),
    "meter": ("srbl-x3-meter-v1", "proved_under_extraction_assumptions"),
    "family": ("srbl-ledger-family-v1", "dependency_inventory_only"),
    "diagnostics": ("srbl-x3-diagnostic-v1", "conditional"),
    "journal": ("srbl-event-rollback-v1", "conditional"),
    "composition": ("srbl-x3-return-composition-v1", "conditional_composition"),
    "joint": ("srbl-x3-checked-result-v1", "conditional_segment"),
}


PIN_PATH = {
    "flow": "meter/flow/pins.json",
    "journal": "failure/journal-pins.json",
    "diagnostics": "failure/diagnostic-pins.json",
    "joint": "arg/joint_pins.json",
    "composition": "arg/compose_pins.json",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def assemble(out):
    registry = read(out / "replay/report.json")
    require(registry["format"] == "srbl-universal-replay-v1", "wrong registry")
    rows = registry["imports"]
    require(len({row["id"] for row in rows}) == len(rows) == 200, "bad import inventory")
    duties = {"body", "core", "state", "dispatch_abi", "metering", "errors", "rollback"}
    require(registry["registry"] == read(HERE / "replay/pins.json"), "registry drift")
    index = read(ROOT / "cli/srbl_core/host30.json")
    require(set(index) == {row["id"] for row in rows}, "changed import keys")
    for row in rows:
        signature = [row["name"], [arg["type"] for arg in row["args"]], row["return"], row["model_reference"]]
        require(signature == index[row["id"]], "changed signature")
        require(set(row["duties"]) == duties, "incomplete duties")
        require(row["status"] in ("proved", "open"), "unknown disposition")
        if row["status"] == "proved":
            require(row["certificate"] and row["certificate"] in registry["registry"]["linked"]
                    and registry["registry"]["linked"][row["certificate"]]["import"] == row["id"]
                    and all(v == "proved" for v in row["duties"].values()), "unlinked certificate")
    proved = sum(row["status"] == "proved" for row in rows)
    require(registry["coverage"] == dict(proved=proved, total=200, open=200-proved),
            "coverage mismatch")
    require(registry["status"] == ("open" if proved < 200 else "complete"), "registry disposition")
    evidence = {}
    for key, (fmt, status) in COMPONENTS.items():
        path = out / key / "report.json"
        report = read(path)
        require(report["format"] == fmt and report["status"] == status and
                report["production_import_equivalence"] == "open", f"unexpected {key} evidence")
        pins = read(HERE / PIN_PATH.get(key, key + "/pins.json"))
        require(report["pins"] == pins, f"stale {key} evidence")
        evidence[key] = dict(status=status, sha256=digest(path), statements=sorted(pins.get("statements", {})),
                             assumptions=report.get("assumptions", []), open=report.get("open", []))
    row, = [r for r in rows if r["id"] == "x.3"]
    return dict(format="srbl-x3-integrated-v1", status=registry["status"],
                coverage=registry["coverage"], target=row, components=evidence,
                registry_sha256=digest(out / "replay/report.json"),
                boundary_sha256=digest(HERE / "BOUNDARY.md"))


def run(out):
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="2", CARGO_BUILD_JOBS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_TARGET_DIR"):
        env.pop(key, None)

    def invoke(label, script, args, expected=(0,)):
        log = out / (label + ".log")
        with log.open("w") as stream:
            result = subprocess.run([sys.executable, "-B", HERE / script, *args], env=env,
                                    cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, timeout=3600)
        require(result.returncode in expected, f"unexpected {label} status, see {log}")
        return result.returncode

    def component(name):
        script = ("failure/" + name + ".py" if name in ("diagnostics", "journal")
                  else name + "/check.py")
        code = invoke(name, script, ["--out", out / name],
                      (0, 3) if name == "replay" else (0,))
        if name == "replay":
            require(code == (3 if read(out / name / "report.json")["coverage"]["open"] else 0),
                    "registry disposition disagrees with exit code")
            for child in ("body", "state", "refinement"):
                invoke(child + "-controls", child + "/controls.py", [out / name / child])
        elif name in ("dispatch", "failure", "family", "meter"):
            invoke(name + "-controls", name + "/controls.py", [out / name])
        if name == "meter":
            invoke("flow", "meter/flow/check.py", ["--meter", out / "meter", "--out", out / "flow"])
            invoke("flow-controls", "meter/flow/controls.py", [out / "flow"])
        print(name, "replayed", flush=True)

    with ThreadPoolExecutor(max_workers=3) as pool:
        jobs = [pool.submit(component, name) for name in ("replay", "arg", "dispatch",
                                                          "meter", "failure", "family",
                                                          "diagnostics", "journal")]
        for job in as_completed(jobs):
            job.result()
    invoke("effect-controls", "failure/effect_controls.py", [out / "diagnostics", out / "journal"])
    invoke("joint", "arg/joint.py", ["--arg", out / "arg", "--body", out / "replay/body",
        "--state", out / "replay/state", "--dispatch", out / "dispatch", "--out", out / "joint"])
    invoke("composition", "arg/compose.py", ["--replay", out / "replay", "--failure", out / "failure",
            "--joint", out / "joint", "--out", out / "composition"])
    report = assemble(out)
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["coverage"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    result = run(parser.parse_args().out.resolve())
    print(json.dumps(result, sort_keys=True))
    sys.exit(3 if result["open"] else 0)
