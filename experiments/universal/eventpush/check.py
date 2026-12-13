"""Rebuild event buffer evidence using independently replayed upstream inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from lower import controls, project, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
PINS = HERE / "pins.json"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def mir(doc):
    options = doc["translated"]["options"]
    del options["dest_file"], options["dest_dir"]
    return digest(json.dumps(doc, sort_keys=True, separators=(",", ":")).encode())


def generate(out, bundle):
    doc = json.loads((out / "live.llbc").read_bytes())
    d = doc["translated"]
    require(d["target_information"][0]["key"] == "x86_64-unknown-linux-gnu", "platform")
    schedule, text = project(d)
    controls(d)
    flow = (bundle / "writeback/lean/LiveFlow.lean").read_text()
    single = flow[flow.index("def single "):flow.index("end BudgetWriteback")]
    require(single.count("1#u64 none") == 1, "single-charge input")
    live = single.replace("def single ", "def live ").replace(
        "(ty : ContractCostType)", "(ty : ContractCostType) (i : U64)").replace(
        "1#u64 none", "1#u64 (some i)")
    text = text.replace("end EventPush", "\nopen Aeneas ProductionMeter BudgetWriteback\n"
                        + live + "end EventPush")
    (out / "EventMeter.lean").write_text(text)
    parents = {}
    for parent in ("escalation", "writeback"):
        pin = HERE.parent / parent / "pins.json"
        report = json.loads((bundle / parent / "report.json").read_bytes())
        require(report["pins"] == json.loads(pin.read_bytes()), "upstream pin mismatch")
        parents[parent] = digest(pin.read_bytes())
    files = [HERE / name for name in ("InputCost.lean", "EventPushProof.lean", "lower.py",
                                       "extract.sh", "check.py")]
    files += [out / name for name in ("Cargo.lock", "Cargo.toml", "fuel.rs", "EventMeter.lean")]
    meta = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--offline", "--locked", "--format-version", "1"], cwd=out))
    host, = [Path(p["manifest_path"]).parent / "src" for p in meta["packages"]
             if p["name"] == "soroban-env-host" and p["version"] == "30.0.1"]
    files += [host / name for name in ("events/internal.rs", "host/declared_size.rs",
                                       "host/metered_clone.rs", "budget.rs")]
    return dict(mir=mir(doc), parents=parents, sources={p.name: digest(p.read_bytes()) for p in files},
                charon=digest((Path(os.environ["AENEAS_HOME"]) / "charon").read_bytes())), schedule


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--bundle", required=True, type=Path)
    opt = parser.parse_args()
    bundle, out = opt.bundle.resolve(), opt.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    (out / "report.json").unlink(missing_ok=True)
    for name in ("InputCost", "EventPushProof", "EventMeter"):
        (out / (name + ".olean")).unlink(missing_ok=True)
    manifest = (HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "fuel.rs"')
    (out / "Cargo.toml").write_text(manifest)
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    (out / "fuel.rs").write_text("extern crate soroban_env_host;\n")
    (out / "live.llbc").unlink(missing_ok=True)
    subprocess.run(["bash", HERE / "extract.sh"], cwd=out, check=True)
    pins, schedule = generate(out, bundle)
    require(pins == json.loads(PINS.read_bytes()), "pin mismatch")
    env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=os.pathsep.join(map(str, [
        out, bundle / "escalation", bundle / "delivery", bundle / "writeback/lean"])))
    types = {}

    def compile_lean(name, negative=False):
        file = out / (name + ".lean")
        cmd = ["lake", "--dir", ROOT / "aeneas-bridge", "env", "lean", "--root=" + str(out)]
        if not negative:
            cmd += ["-o", file.with_suffix(".olean")]
        result = subprocess.run(cmd + [file], env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        file.with_suffix(".log").write_text(result.stdout)
        if negative:
            require(result.returncode != 0 and "error" in result.stdout, "accepted mutation")
            return
        require(result.returncode == 0 and "sorry" not in result.stdout, f"see {file.stem}.log")
        for line in result.stdout.splitlines():
            if line.startswith("SRBL_THEOREM_TYPE "):
                entry = json.loads(line.split(" ", 1)[1])
                types[entry["name"]] = digest(entry["type"].encode())

    for module in ("InputCost", "EventMeter", "EventPushProof"):
        if module != "EventMeter":
            shutil.copyfile(HERE / (module + ".lean"), out / (module + ".lean"))
        compile_lean(module)
    require(len(types) == 7, "theorem inventory")
    for name, claim in [("WrongBytes", "requests = [(.MemCpy, 24#u64), (.MemAlloc, 48#u64), (.MemCpy, 49#u64)]"),
                        ("LostPrior", "append [1] 2 = [2]")]:
        (out / (name + ".lean")).write_text("import EventPushProof\nopen EventPush Aeneas.Std\n"
                                              + "example : " + claim + " := by rfl\n")
        compile_lean(name, True)
        require("rfl" in (out / (name + ".log")).read_text(), "unrelated mutation error")
    report = dict(format="srbl-x3-eventpush-v1", status="conditional_segment",
                  production_import_equivalence="open", pins=pins, requests=schedule, types=types,
                  controls=["missing push", "reordered cost", "wrong byte count", "lost prior"],
                  assumptions=["Trusted pinned LLBC projection and replayed parent modules",
                               "Normal Rust edges with valid layouts, allocation and Vec.push",
                               "Budget alias, event and sampled contract supplied by outer stages",
                               "Covers insertion only, excluding subsequent rollback or externalization"])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(report["status"], schedule, len(types), "theorems")


if __name__ == "__main__":
    main()
