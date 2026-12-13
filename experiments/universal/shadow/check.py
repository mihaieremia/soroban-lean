"""Fresh offline extraction and replay. No update mode for evidence pins."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from project import emit, require, inventory, lower

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
PARENT = HERE.parent / "delivery/pins.json"
MODULES = ("ShadowFlow", "ShadowExtract", "ShadowProof", "ShadowBridge", "ShadowResources")
INPUTS = [HOST / "host.lock", HOST / "Cargo.toml", HERE.parent / "BOUNDARY.md",
          *(HERE / name for name in ("extract.sh", "check.py", "project.py", "registers.json")),
          *(HERE / (name + ".lean") for name in MODULES if name != "ShadowExtract")]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read_pins():
    return json.loads((HERE / "pins.json").read_text())


def mir(data):
    translated = data["translated"]
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    fixed = dict(data, translated=dict(translated, options=options))
    return sha(json.dumps(fixed, sort_keys=True, separators=(",", ":")).encode())


def run(cmd, cwd=ROOT, **env):
    p = subprocess.run(cmd, cwd=cwd, env={**os.environ, "CARGO_NET_OFFLINE": "true",
                       "LEAN_NUM_THREADS": "2", "LEAN_PATH": "", **env}, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        errors = "\n".join(line for line in p.stdout.splitlines() if not line.startswith("SRBL_THEOREM_TYPE "))
        raise RuntimeError(errors[-4000:] or f"failed {cmd}, see {cwd}/charon.log")
    return p.stdout


def sources(out):
    files = {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in INPUTS}
    tool = Path(os.environ["AENEAS_HOME"])
    sysroot = Path(run(["rustc", "+nightly-2026-09-17", "--print", "sysroot"]).strip())
    library = sysroot / "lib/rustlib/src/rust/library"
    for src in ("alloc/src/rc.rs", "core/src/cell.rs"):
        files[src] = sha((library / src).read_bytes())
    crates = json.loads(run(["cargo", "metadata", "--offline", "--locked", "--format-version", "1"], out))
    host, = [Path(c["manifest_path"]).parent for c in crates["packages"]
             if c["name"] == "soroban-env-host" and c["version"] == "30.0.1"]
    for src in ("src/budget.rs", "src/budget/dimension.rs", "src/host/error.rs"):
        files[src] = sha((host / src).read_bytes())
    files["charon"] = run([tool / "charon", "version"]).strip()
    return files


def statements(log):
    require("declarations audited" in log and "warning:" not in log, "Lean audit")
    rows = [json.loads(line.split(" ", 1)[1]) for line in log.splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    result = {row["name"]: sha(row["type"].encode()) for row in rows}
    require(len(result) == len(rows), "theorem inventory")
    return result


def verify_parent(delivery, pins):
    parent = json.loads((delivery / "report.json").read_text())
    require(sha(PARENT.read_bytes()) == pins["parent"] and
            parent["pins"] == json.loads(PARENT.read_text()) and
            parent["production_import_equivalence"] == "open", "stale delivery replay")
    for name, digest in parent["pins"]["modules"].items():
        require(sha((delivery / (name + ".lean")).read_bytes()) == digest, "changed " + name)


def compile_lean(out, delivery, name, src, negative=False):
    path = out / (name + ".lean")
    path.write_text(src)
    env = dict(os.environ, LEAN_NUM_THREADS="2", CARGO_NET_OFFLINE="true",
               LEAN_PATH=os.pathsep.join(map(str, (out, delivery))))
    env.pop("LEAN_SRC_PATH", None)
    output = [] if negative else ["-o", out / (name + ".olean")]
    process = subprocess.run(["lake", "env", "lean", "--root=" + str(out), *output, path],
                             cwd=ROOT / "aeneas-bridge", env=env, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    log = process.stdout
    (out / (name + ".log")).write_text(log)
    require(process.returncode == int(negative), "unexpected status in " + name + ".log")
    if negative:
        require("ShadowBudget.enter_correct depends on unsupported axioms" in log and
                "error:" in log, "unrelated mutation failure")
        return {}
    return statements(log)


def controls(d, out, delivery):
    import copy
    # Change the memory guard to read CPU again. The register check must reject it.
    altered = copy.deepcopy(d)
    entry = altered["fun_decls"][26]["body"]["Structured"]["body"]
    a, = [s["kind"]["Assign"] for s in entry["statements"] if "Assign" in s["kind"]
          and s["kind"]["Assign"][0]["kind"] == {"Local": 18}]
    a[1]["Ref"]["place"]["kind"]["Projection"][1]["Field"][1] = 0
    try:
        emit(altered)
    except ValueError as exc:
        require(str(exc) == "shadow register flow", "unrelated register failure")
    else:
        raise ValueError("wrong guard accepted")
    # Bypass the register check deliberately. The original theorem must reject the wrong mode.
    rows = inventory(d)
    require(rows["26"][3][8] == "r7*.3=true", "mutation target")
    rows["26"][3][8] = "r7*.3=false"
    bad = out / "negative"
    bad.mkdir()
    for module in ("ShadowFlow", "ShadowProof"):
        shutil.copyfile(out / (module + ".olean"), bad / (module + ".olean"))
    compile_lean(bad, delivery, "ShadowExtract", lower(rows))
    compile_lean(bad, delivery, "ShadowBridge", (HERE / "ShadowBridge.lean").read_text(), True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--delivery", type=Path, required=True)
    args = parser.parse_args()
    out, delivery = args.out.resolve(), args.delivery.resolve()
    out.mkdir(parents=True, exist_ok=False)
    pins = read_pins()
    verify_parent(delivery, pins)
    (out / "Cargo.toml").write_text((HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"'))
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    (out / "host.rs").write_text("extern crate soroban_env_host;\n")
    require(sources(out) == pins["sources"], "inputs")
    run(["bash", HERE / "extract.sh"], out, CARGO_TARGET_DIR=str(out / "target"))
    data = json.loads((out / "shadow.llbc").read_text())
    require(mir(data) == pins["mir"], "LLBC drift")
    lean = emit(data["translated"])
    require(sha(lean.encode()) == pins["projection"], "projection drift")
    proofs = {}
    for mod in MODULES:
        code = lean if mod == "ShadowExtract" else (HERE / (mod + ".lean")).read_text()
        proofs.update(compile_lean(out, delivery, mod, code))
    require(proofs == pins["statements"], "statement drift")
    controls(data["translated"], out, delivery)
    report = dict(schema="srbl-x3-shadow-v1", status="conditional_segment", pins=pins,
                  production_import_equivalence="open", negative_controls=["cpuTwice", "modeFalse"],
                  assumptions=["Rust, Charon and checked LLBC projection",
                               "valid shared allocation, standard pointer, Result and Cell operations",
                               "normal execution with budget-neutral destructor effects",
                               "charge preservation covers no-input charges and nested compositions"])
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(proofs)} theorems, two mutations rejected, import open")


if __name__ == "__main__":
    main()
