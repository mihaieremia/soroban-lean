"""Fresh offline extraction and replay. No update mode for evidence pins."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from project import emit, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
MACHINE = HERE.parent / "representation/Machine.lean"
INPUTS = [HOST / "host.lock", HOST / "Cargo.toml", HERE.parent / "BOUNDARY.md",
          *(HERE / name for name in ("extract.sh", "check.py", "project.py", "Balance.lean",
                                     "HandleLink.lean", "controls.py"))]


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
    for src in ("src/host.rs", "src/vm/dispatch.rs"):
        files[src] = sha((host / src).read_bytes())
    files["charon"] = run([tool / "charon", "version"]).strip()
    return files


def statements(log):
    require("declarations audited" in log and "warning:" not in log, "Lean audit")
    rows = [json.loads(line.split(" ", 1)[1]) for line in log.splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    result = {row["name"]: sha(row["type"].encode()) for row in rows}
    require(rows and len(result) == len(rows), "theorem inventory")
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--machine", nargs=2, type=Path, metavar=("REPRESENTATION", "DELIVERY"))
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    pins = read_pins()
    (out / "Cargo.toml").write_text((HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"'))
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    (out / "host.rs").write_text("extern crate soroban_env_host;\n")
    require(sources(out) == pins["sources"], "inputs")
    run(["bash", HERE / "extract.sh"], out, CARGO_TARGET_DIR=str(out / "target"))
    data = json.loads((out / "handles.llbc").read_text())
    require(mir(data) == pins["mir"], "LLBC drift")
    count, lean = emit(data["translated"])
    require(sha(lean.encode()) == pins["projection"], "projection drift")
    (out / "Lifetime.lean").write_text(lean)
    run(["lake", "build", "SorobanLean.ProofAudit"])
    proofs = {}
    modules = ["Lifetime", "Balance"]
    if args.machine:
        require(sha(MACHINE.read_bytes()) == pins["Machine"], "Machine drift")
        modules.append("HandleLink")
    for mod in modules:
        src = out if mod == "Lifetime" else HERE
        lake = ["lake"]
        path = str(out)
        if mod == "HandleLink":
            lake += ["--dir", "aeneas-bridge"]
            path += "".join(os.pathsep + str(p.resolve()) for p in args.machine)
        log = run([*lake, "env", "lean", f"--root={src}", "-o", out / f"{mod}.olean",
                   src / f"{mod}.lean"], LEAN_PATH=path)
        (out / f"{mod}.log").write_text(log)
        if mod != "Lifetime":
            checked = statements(log)
            require(checked == pins[mod], mod + " statements")
            proofs.update(checked)
    report = dict(format="srbl-x3-handles-v1", pins=pins, schema="srbl-x3-handles-v1", status="conditional_segment",
                  production_import_equivalence="open", normal_paths=count, theorems=proofs,
                  machine_link=bool(args.machine), llbc=pins["mir"], projection=pins["projection"],
                  assumptions=["Rust and Charon plus checked LLBC projection",
                               "valid Rc, Global, NonNull and Cell semantics on 64-bit target",
                               "caller root retained and at least two owners before release",
                               "normal paths only, no unwinding or last-owner destruction",
                               "neutrality requires count-preserving middle, no overflow"])
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{count} normal paths, {len(proofs)} theorems, import open")


if __name__ == "__main__":
    main()
