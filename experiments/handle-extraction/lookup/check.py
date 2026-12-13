"""Rebuild HostLookup and replay the pinned production object visit projection."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from project import emit, require

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
HOST = ROOT / "experiments/wasm/host30"
VERSION = "30.0.1"
INPUTS = [*(HERE / name for name in ("Projection.lean.in", "VisitProof.lean", "project.py",
                                      "extract.sh", "host.rs", "check.py", "controls.py")),
          HERE.parent / "check.py", HERE.parent / "pins.json", HERE.parent / "Lookup.lean",
          HOST / "host.lock", HOST / "Cargo.toml",
          *(ROOT / "SorobanLean/Host" / name for name in
            ("ObjectTable.lean", "GuestAbi.lean", "Meter.lean", "Budget.lean", "Value.lean"))]


def sha(text):
    return hashlib.sha256(text).hexdigest()


def mir(data):
    translated = data["translated"]
    options = dict(translated["options"])
    del options["dest_dir"], options["dest_file"]
    fixed = dict(data, translated=dict(translated, options=options))
    return sha(json.dumps(fixed, sort_keys=True, separators=(",", ":")).encode())


def run(out, label, cmd, cwd=None, lean_path=""):
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="1",
               CARGO_BUILD_JOBS="1", LEAN_PATH=lean_path)
    for k in ("LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
              "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(k, None)
    log = out / (label + ".log")
    with log.open("w") as stream:
        result = subprocess.run(cmd, cwd=cwd or out, stdout=stream, stderr=subprocess.STDOUT,
                                env=env, timeout=3600)
    require(result.returncode == 0, f"{label} failed, see {log}")
    return log.read_text()


def sources(out):
    files = {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in INPUTS}
    data = json.loads(run(out, "metadata", ["cargo", "metadata", "--locked", "--offline",
                                           "--format-version", "1"]))
    [crate] = [Path(p["manifest_path"]).parent for p in data["packages"]
               if p["name"] == "soroban-env-host" and p["version"] == VERSION]
    for name in ["src/host.rs", "src/host_object.rs"]:
        files[name] = sha((crate / name).read_bytes())
    files["charon"] = run(out, "version", [Path(os.environ["AENEAS_HOME"]) / "charon", "version"]).strip()
    return files


def statements(log):
    require("declarations audited" in log and "warning:" not in log, "Lean audit")
    rows = [json.loads(line.split(" ", 1)[1]) for line in log.splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    result = {row["name"]: sha(row["type"].encode()) for row in rows}
    require(rows and len(result) == len(rows), "theorem inventory")
    return result


def lean(out, source, name):
    base = out / "base"
    path = os.pathsep.join(map(str, (out, base, base / "admission" / VERSION,
                                    base / "object-codec" / VERSION, ROOT / ".lake/build/lib/lean")))
    return run(out, name, ["lake", "env", "lean", "--root=" + str(source),
                           "-o", out / (name + ".olean"), source / (name + ".lean")],
               ROOT / "aeneas-bridge", path)


def verify(out, pins):
    require(sources(out) == pins["sources"], "inputs changed")
    run(out, "extract", ["bash", HERE / "extract.sh"])
    data = json.loads((out / "full.llbc").read_text())
    require(mir(data) == pins["mir"], "MIR changed")
    projection, tags = emit(data["translated"], (HERE / "Projection.lean.in").read_text())
    require(sha(projection.encode()) == pins["projection"], "projection changed")
    (out / "Projection.lean").write_text(projection)
    run(out, "build", ["lake", "build", "SorobanLean.Host.ObjectTable"], ROOT)
    log = lean(out, out, "Projection")
    require("declarations audited" in log and "warning:" not in log, "projection audit")
    require(statements(lean(out, HERE, "VisitProof")) == pins["statements"], "theorem types changed")
    require(sources(out) == pins["sources"] and sha((out / "Projection.lean").read_bytes()) == pins["projection"]
            and mir(json.loads((out / "full.llbc").read_text())) == pins["mir"], "replay inputs changed")
    report = dict(format="srbl-visit-object-v1", status="proved_under_projection_assumptions",
                  pins=pins, version=VERSION, production_import_equivalence="open", tags=tags,
                  assumptions=["Trusted compiler, Charon, structural projection, Aeneas and parent extraction.",
                               "Host borrows, normal budget charge and diagnostic payload conversion are parameters.",
                               "Vec and Slice use Aeneas semantics. Absolute slots require ObjectTable.Related.",
                               "Object conversion is identity, get_tag is projected to the raw object tag.",
                               "Error diagnostics, drops, RefCell memory, unwind and subsequent effects excluded.",
                               "Budget result covers only the VisitObject charge, not diagnostic work."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


def check(out):
    out.mkdir(parents=True, exist_ok=False)
    pins = json.loads((HERE / "pins.json").read_text())
    (out / "Cargo.toml").write_text((HOST / "Cargo.toml").read_text().replace(
        '[[bin]]\nname = "srbl-host30"\npath = "main.rs"', '[lib]\npath = "host.rs"'))
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    shutil.copyfile(HERE / "host.rs", out / "host.rs")
    require(sources(out) == pins["sources"], "inputs changed")
    run(out, "base", [sys.executable, "-B", HERE.parent / "check.py", "--out", out / "base"])
    base = json.loads((out / "base/report.json").read_text())
    require(base["status"] == "proved_under_extraction_assumptions"
            and base["pins"] == json.loads((HERE.parent / "pins.json").read_text()), "base evidence")
    return verify(out, pins)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    print(check(parser.parse_args().out.resolve()))
