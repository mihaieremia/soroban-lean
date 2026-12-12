"""Reproduce the external Capped rule using the installed CLI and a fresh archive."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
LOCK = HERE.parents[1] / "panel.lock.json"
LEAN = HERE.parents[2] / "examples/fee-split/lean"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def command(cwd, log, *args, env=None, reject=False):
    with log.open("w") as stream:
        run = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if reject:
        require(run.returncode == 1 and "unsolved goals" in log.read_text(), f"expected failed proof in {log}")
    else:
        require(run.returncode == 0, f"{args[0]} exited {run.returncode}, see {log}")


def run(panel, out, case, summary):
    archive = panel / case["id"] / "source.tar"
    require(digest(archive) == case["archive_sha256"], "unexpected source archive")
    project = out / "source"
    project.mkdir()
    command(project, out / "archive.log", "tar", "-xf", archive)
    srbl = Path(shutil.which(os.environ["SRBL_BIN"])).absolute()
    summary["cli"] = subprocess.check_output([srbl, "--version"], cwd=out, text=True).strip()
    for key in ("CARGO_TARGET_DIR", "PYTHONPATH", "LEAN_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
        os.environ.pop(key, None)
    os.environ.update(CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1",
                      GIT_CEILING_DIRECTORIES=str(out), CARGO_BUILD_JOBS="6", CARGO_PROFILE_TEST_DEBUG="0")
    for tool, version in case["tools"].items():
        actual = subprocess.check_output([tool, "--version"], cwd=project, text=True).strip()
        require(actual == version, f"wrong {tool} version")
    command(out, out / "doctor.json", srbl, "doctor", "--json")
    package = case["package"]
    command(out, out / "scan.json", srbl, "scan", "--workspace", project, "--package", package,
            "--out", out / "scan", "--json")
    scan = json.loads((out / "scan/report.json").read_text())
    rows = scan["packages"][package]["endpoints"]
    endpoint, = [e for e in rows if e["name"] == case["endpoint"]]
    link, = endpoint["evidence"]
    require(link["mode"] == "native" and link["file"] == "examples/fungible-capped/src/contract.rs"
            and link["lean"] == ["fungible_capped_example.contract.ExampleContract.mint"]
            and link["dispatchers"] == ["fungible_capped_example::contract::__ExampleContract__mint__invoke_raw"]
            and link["opaque_callees"] == ["stellar_tokens::fungible::extensions::capped::storage::mint"]
            and not link["unresolved_calls"] and not link["missing_function_ids"], "unexpected dispatch")
    summary.update(root=link, exports=len(rows), source_sha256=digest(project / link["file"]))
    command(project, out / "release.log", *case["commands"][0])
    wasm = project / "target/wasm32v1-none/release/fungible_capped_example.wasm"
    require(digest(wasm) == case["wasm_sha256"][wasm.name], "unexpected optimized Wasm")
    harness = project / case["path"]
    (harness / "tests").mkdir()
    shutil.copy(HERE / "observe.rs", harness / "tests")
    shutil.copy(wasm, harness / "capped.wasm")
    command(project, out / "wasm.log", "cargo", "test", "--locked", "--package", package,
            "--test", "observe", "--", "--nocapture")
    require("test initialized_supply ... ok" in (out / "wasm.log").read_text(), "missing observation")
    summary.update(wasm_sha256=digest(wasm), wasm_test="passed")
    for path, expected in case["inputs"].items():
        require(digest(project / path) == expected, f"changed source input {path}")
    command(out, out / "bridge.log", srbl.with_name("python"), HERE / "bridge.py", out)
    summary.update(json.loads((out / "bridge.json").read_text()))
    summary["status"] = "checked"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--panel", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    case, = [c for c in json.loads(LOCK.read_text())["cases"] if c["id"] == "oz-capped"]
    subject = json.loads((HERE / "subject.json").read_text())
    require(subject["review_id"] == case["review_id"], "wrong panel requirement")
    summary = dict(format="srbl-capped-v1", case=case, subject=subject, panel_sha256=digest(LOCK), status="blocked",
                   review="required", wasm_export="open", extracted_source="open", wasm_test="open")
    start = time.monotonic()
    try:
        run(args.panel.resolve(), out, case, summary)
    finally:
        for name in ("Bindings.lean.in", "Proof.lean", "observe.rs", "run.py", "bridge.py", "subject.json"):
            shutil.copy(HERE / name, out)
        summary["seconds"] = round(time.monotonic() - start, 3)
        summary["files"] = {str(f.relative_to(out)): digest(f) for f in out.rglob("*")
                            if f.is_file() and "target" not in f.relative_to(out).parts and f.suffix != ".olean"}
        (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
        print(summary["status"], out / "summary.json")


if __name__ == "__main__":
    main()
