"""Disposable extraction of the pinned SDK 20 Governor settings query."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def extract(out):
    from srbl_core.scan import scan_ethnum_compatibility, scan_dispatched_roots, scan_extract
    from srbl_core.execution import write_json
    from srbl_core.extraction import source_inventory
    from srbl_core.execution import binaries

    root = out / "source"
    override, data = scan_ethnum_compatibility(root, out / "compat", 120)
    write_json(out / "override.json", data)
    cargo = ["--locked", "-p", "soroban-governor", "--lib", *override]
    with (out / "dispatcher.log").open("w") as log:
        subprocess.run([binaries()[0], "cargo", "--preset=aeneas", "--dest-file", out / "dispatcher.llbc",
                        "--", *cargo], cwd=root, stdout=log, stderr=log, check=True)
    fns = source_inventory(out / "dispatcher.llbc", scan_metadata=True)
    target, = scan_dispatched_roots("settings", fns)
    opaque = sorted({f["selector"] for f in fns if f.get("selector") and
                     "governor::Governor for" in f["selector"] and f["selector"] != target["selector"]})
    attempt, translated = scan_extract("native", root, out / "typed", 360, cargo,
        start_from=target["selector"], opaque=opaque + ["soroban_governor::types"],
        includes=["soroban_governor::types::GovernorSettings"])
    write_json(out / "translation.json", attempt)
    require(attempt["status"] == "generated", "scoped extraction failed")
    entry, = [f for f in translated if f["name"] == "settings" and f["body_available"]]
    getter, = [f for f in translated if f["name"] == "get_settings" and f["body_available"]]
    require(entry["file"] == target["file"] and entry["span"] == target["span"]
            and entry["calls"] == [getter["id"]] and len(entry["lean_candidates"]) == 1, "dispatcher drift")
    write_json(out / "mapping.json", dict(original=target, generated=entry, getter=getter,
               sdk=[f["path"] for f in translated if f["id"] in getter["calls"]]))


def run(panel, out):
    start = time.monotonic()
    out.mkdir(parents=True)
    case, = [c for c in json.loads((ROOT / "benchmarks/panel.lock.json").read_bytes())["cases"]
             if c["id"] == "script3-governor"]
    folder = panel / case["id"]
    archive = folder / "source.tar"
    require(sha(archive.read_bytes()) == case["archive_sha256"], "archive changed")
    source = out / "source"
    source.mkdir()
    subprocess.run(["tar", "xf", archive, "-C", source], check=True)
    location = Path("target") / case["target"] / "release"
    (source / location).mkdir(parents=True)
    for name, expected in case["wasm_sha256"].items():
        target = source / location / name
        shutil.copyfile(folder / "source" / location / name, target)
        require(sha(target.read_bytes()) == expected, "changed artifact")
    wheel = Path(os.environ["SRBL_BIN"]).resolve()
    os.environ.update(CARGO_NET_OFFLINE="true", RUSTUP_TOOLCHAIN="stable",
                      RUSTFLAGS='--cfg curve25519_dalek_backend="serial"')
    wasm = source / location / "soroban_governor.wasm"
    inventory = json.loads(subprocess.check_output([wheel, "discover", "--wasm", wasm, "--json"]))
    (out / "scan.json").write_text(json.dumps(inventory))
    require("settings" in {e["name"] for e in inventory["endpoints"]}, "missing export")
    subprocess.run([wheel.with_name("python"), "-I", __file__, "--extract", out], check=True)
    os.environ.pop("RUSTFLAGS")
    module = out / "typed/EndpointScan"
    def declaration(path, marker, end):
        text = (module / path).read_text()
        require(text.count(marker) == 1, "ambiguous declaration")
        return text[text.index(marker):].split(end, 1)[0]
    typ = declaration("Types.lean", "structure types.GovernorSettings where", "\n\n")
    query = declaration("Funs.lean", "/-- [soroban_governor::storage::SETTINGS_KEY]", "end soroban_governor")
    code = sha((typ + query).encode())
    require(code == "18006db9865e08ba10e1b98738fa4476cb139036b03c1f474461d8d125b61733", "changed extraction")
    template = (HERE / "Bindings.lean.in").read_text()
    proof = out / "Governor.lean"
    proof.write_text(template.replace("-- EXTRACTED_TYPE", typ).replace("-- EXTRACTED_QUERY", query))
    lean = ROOT / "examples/fee-split/lean"
    with (out / "lean.log").open("w") as log:
        subprocess.run(["lake", "build", "SorobanLean.ProofAudit"], cwd=lean, stdout=log, stderr=log, check=True)
        subprocess.run(["lake", "env", "lean", "--root", out, proof], cwd=lean, stdout=log, stderr=log, check=True)
    records = [json.loads(l.split(" ", 1)[1]) for l in (out / "lean.log").read_text().splitlines()
               if l.startswith("SRBL_THEOREM_TYPE ")]
    types = {r["name"]: sha(r["type"].encode()) for r in records}
    require(len(records) == 2 and types == json.loads((HERE / "types.json").read_bytes()), "statement changed")
    harness = out / "harness"
    (harness / "src").mkdir(parents=True)
    shutil.copyfile(wasm, harness / "governor.wasm")
    shutil.copyfile(HERE / "observe.rs", harness / "src/lib.rs")
    shutil.copyfile(HERE / "observe.toml", harness / "Cargo.toml")
    subprocess.run(["patch", "-s", "-o", harness / "Cargo.lock", ROOT / "experiments/wasm/fee.lock",
                    HERE / "observe.patch"], check=True)
    with (out / "observe.log").open("w") as log:
        subprocess.run(["cargo", "test", "--locked", "--lib", "--", "--exact", "tests::initialized_query"],
                       cwd=harness, stdout=log, stderr=log, check=True)
    require("test tests::initialized_query ... ok" in (out / "observe.log").read_text(), "test did not run")
    report = dict(id=case["id"], revision=case["revision"], wasm_sha256=sha(wasm.read_bytes()),
                  theorems=types, status="checked", wasm_export="open", slice_sha256=code,
                  proof_sha256=sha(proof.read_bytes()), wasm_test="passed", review="required",
                  extracted_source="proved_under_assumptions", assumptions=["model of live read-only instance",
                  "typed field decoder replaces the opaque SDK codec", "extraction-only dependency override"],
                  seconds=round(time.monotonic()-start, 3))
    (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    if sys.argv[1:2] == ["--extract"]:
        extract(Path(sys.argv[2]))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("--out", type=Path, required=True)
        parser.add_argument("--panel", type=Path, required=True)
        args = parser.parse_args()
        run(args.panel.resolve(), args.out.resolve())
