"""Rebuild, extract, observe and check Stellar Increment in a new disposable directory."""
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
LEAN = HERE.parents[2] / "examples/storage-contract/lean"
SLICE = "ef2fe5132b0e2db9e5df5d0c0dd92286f8dbcd723ed4509d1635ada47b5d19ea"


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


def prove(out, source):
    chunks = []
    for marker in ("@[global_simps, irreducible]\ndef COUNTER.SYMBOL ",
                   "@[global_simps, irreducible]\ndef COUNTER ", "def IncrementContract.increment\n"):
        require(source.count(marker) == 1, f"ambiguous extracted declaration {marker}")
        chunks.append(source[source.index(marker):].split("\n\n", 1)[0])
    body = "\n\n".join(chunks)
    require(sha256(body.encode()).hexdigest() == SLICE, "extracted declarations changed")
    (out / "slice.txt").write_text(body)
    bindings = (HERE / "Bindings.lean.in").read_text()
    require(bindings.count("-- SRBL_ROOT") == 2, "expected return and state interpretations")
    command(LEAN, out / "imports.log", "lake", "build", "Aeneas", "SorobanLean.ProofAudit")
    for folder in (out, out / "no-write"):
        negative = folder != out
        if negative:
            folder.mkdir()
            bindings = bindings.replace("{ s with counter := some v }", "s")
        root = folder / "Root.lean"
        root.write_text(bindings.replace("-- SRBL_ROOT", body))
        proof = folder / "Proof.lean"
        shutil.copy(HERE / proof.name, proof)
        lean = ["lake", "env", "lean", "--root", folder]
        command(LEAN, folder / "root.log", *lean, "-o", folder / "Root.olean", root)
        command(LEAN, folder / "proof.log", *lean, proof,
                env={**os.environ, "LEAN_PATH": str(folder)}, reject=negative)
    types = {}
    for line in (out / "proof.log").read_text().splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            row = json.loads(line.split(" ", 1)[1])
            types[row["name"]] = sha256(row["type"].encode()).hexdigest()
    return types


def run(panel, out, case, summary):
    archive = panel / case["id"] / "source.tar"
    require(digest(archive) == case["archive_sha256"], "unexpected source archive")
    command(out, out / "archive.log", "tar", "-xf", archive, "increment")
    project = out / "increment"
    srbl = Path(shutil.which(os.environ["SRBL_BIN"])).absolute()
    summary["cli"] = subprocess.check_output([srbl, "--version"], cwd=out, text=True).strip()
    for key in ("CARGO_TARGET_DIR", "PYTHONPATH", "LEAN_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
        os.environ.pop(key, None)
    os.environ.update(CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1",
                      GIT_CEILING_DIRECTORIES=str(out))
    for tool, version in case["tools"].items():
        actual = subprocess.check_output([tool, "--version"], cwd=project, text=True).strip()
        require(actual == version, f"wrong {tool} version")
    command(out, out / "doctor.json", srbl, "doctor", "--json", "--manifest", LEAN.parent / "srbl.json")
    command(out, out / "scan.json", srbl, "scan", "--workspace", project, "--package", case["package"],
            "--out", out / "scan", "--json")
    scan = json.loads((out / "scan/report.json").read_text())
    endpoint, = scan["packages"][case["package"]]["endpoints"]
    link, = endpoint["evidence"]
    name = "soroban_increment_contract"
    require(endpoint["name"] == "increment" and link["mode"] == "native" and
            link["lean"] == [name + ".IncrementContract.increment"] and link["file"] == "src/lib.rs" and
            link["dispatchers"] == [name + "::__IncrementContract__increment__invoke_raw"] and
            not link["unresolved_calls"] and not link["missing_function_ids"], "unexpected extraction root")
    funs = out / "scan" / case["package"] / "native/EndpointScan/Funs.lean"
    require(Path(link["artifact"]) == funs, "unlinked extraction artifact")
    summary.update(root=link, generated_sha256=digest(funs), source_sha256=digest(project / "src/lib.rs"))
    command(project, out / "release.log", "stellar", "contract", "build", "--locked", "--package",
            case["package"], "--profile", "release", "--optimize=true")
    wasm = project / "target/wasm32v1-none/release/soroban_increment_contract.wasm"
    require(digest(wasm) == case["wasm_sha256"][wasm.name], "unexpected optimized Wasm")
    for path in ("increment/Cargo.toml", "increment/Cargo.lock", "increment/src/lib.rs", "increment/src/test.rs"):
        require(digest(out / path) == case["inputs"][path], f"changed source input {path}")
    harness = out / "observe"
    harness.mkdir()
    shutil.copy(project / "Cargo.lock", harness)
    shutil.copy(HERE / "observe.toml", harness / "Cargo.toml")
    shutil.copy(HERE / "observe.rs", harness)
    shutil.copy(wasm, harness / "increment.wasm")
    command(harness, out / "wasm.log", "cargo", "test", "--locked", "--lib", "--", "--nocapture")
    require("test tests::return_and_instance_value_agree ... ok" in (out / "wasm.log").read_text(),
            "missing Wasm observation")
    summary.update(wasm_sha256=digest(wasm), wasm_test="passed")
    types = prove(out, funs.read_text())
    require(types == summary["subject"]["theorem_type_sha256"], "theorem types changed")
    summary.update(theorems=types, declarations_sha256=SLICE, extracted_source="proved_under_assumptions",
                   no_write_control="rejected", status="checked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--panel", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    case, = [c for c in json.loads(LOCK.read_text())["cases"] if c["id"] == "stellar-increment"]
    subject = json.loads((HERE / "subject.json").read_text())
    require(subject["review_id"] == case["review_id"], "wrong panel requirement")
    summary = dict(format="srbl-increment-v1", case=case, subject=subject, panel_sha256=digest(LOCK), status="blocked",
                   review="required", wasm_export="open", extracted_source="open", wasm_test="open")
    for file in ("Bindings.lean.in", "run.py", "subject.json"):
        shutil.copy(HERE / file, out)
    start = time.monotonic()
    try:
        run(args.panel.resolve(), out, case, summary)
    finally:
        summary["seconds"] = round(time.monotonic() - start, 3)
        summary["files"] = {str(f.relative_to(out)): digest(f) for f in out.rglob("*")
                            if f.is_file() and "target" not in f.relative_to(out).parts and f.suffix != ".olean"}
        (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
        print(summary["status"], out / "summary.json")


if __name__ == "__main__":
    main()
