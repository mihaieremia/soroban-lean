"""Replay a two-u32 source requirement on the scanned Wasm under host 30.0.1."""
import argparse
import itertools
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "cli"))
from srbl_core import formula, hybrid, repository_report
from srbl_core.execution import CheckError, digest, require, write_json
from srbl_core.pipeline import read

HOST = ROOT / "experiments/wasm/host30"
VALUES = (0, 1, 2, 2**16 - 1, 2**31 - 1, 2**31, 2**32 - 2, 2**32 - 1)


def build(out):
    pins = read(HOST / "pins.json")["sources"]
    for name in ("Cargo.toml", "host.lock", "main.rs"):
        src = HOST / name
        require(digest(src) == pins[str(src.relative_to(ROOT))], "host harness drift")
    shutil.copyfile(HOST / "Cargo.toml", out / "Cargo.toml")
    shutil.copyfile(HOST / "host.lock", out / "Cargo.lock")
    source = (HOST / "main.rs").read_text()
    key = 'function_name: "split"'
    require(source.count(key) == 1, "unexpected host call site")
    (out / "main.rs").write_text(source.replace(key, "function_name: args.next().unwrap().as_str()"))
    subprocess.run(["cargo", "build", "--locked", "--offline", "--target-dir", "target"],
                   cwd=out, check=True, timeout=900)
    return out / "target/debug/srbl-host30"


def case(run, target, claim):
    receipt = hybrid._receipt(run)
    evidence = repository_report.assurance(receipt)
    require(claim in evidence["endpoints"][target]["source"], "requires a replayed source claim")
    row, = [r for r in receipt["obligations"] if r["id"] == claim]
    check, = [c for c in row["checks"] if c["endpoint"] == target]
    package, name = target.split("::")
    require("scan/report.json" in receipt["artifacts"], "missing pinned scan")
    project = read(run / "scan/report.json")["packages"][package]
    abi, = [item["abi"] for item in project["endpoints"] if item["name"] == name]
    require([a["type"] for a in abi["inputs"]] == ["u32", "u32"] and
            abi["outputs"] == ["u32"], "requires (u32,u32) -> u32")
    artifact = project["wasm"]
    wasm = (run / "scan" / package / Path(artifact["path"]).name).resolve()
    require(wasm.is_relative_to(run) and digest(wasm) == artifact["sha256"], "changed scanned Wasm")
    rule = row["predicate"]
    op = formula.operation(rule["operation"], rule.get("formula"), None)
    expr = formula.expression(op.split("-")[1:] if op.startswith("expr-") else [op, "x", "y"])
    return wasm, expr, dict(endpoint=target, claim=claim, expression=expr.text,
                            receipt=receipt["sha256"], frozen=check["frozen_sha256"],
                            wasm=artifact["sha256"], proof=check["proof_sha256"])


def observe(binary, wasm, expr, binding):
    samples, excluded = [], []
    for x, y in itertools.product(VALUES, repeat=2):
        try:
            expected = expr.evaluate(x, y)
        except CheckError:
            excluded.append([x, y])
            continue
        invocation = subprocess.run([binary, wasm, str(x), str(y), binding["endpoint"].split("::")[1]],
                                    capture_output=True, text=True, timeout=30)
        if invocation.returncode:
            samples.append(dict(inputs=[x, y], status="execution_failed", expected=expected,
                                error=invocation.stderr[-500:]))
            continue
        version, protocol, sha, a, b, raw, cpu, memory = invocation.stdout.split()
        require((version, protocol, sha, a, b) == ("30.0.1", "30", binding["wasm"], str(x), str(y)),
                "host observation belongs to another subject")
        samples.append(dict(inputs=[x, y], expected=expected, observed_xdr=raw,
                            status="matched" if raw == f"00000003{expected:08x}" else "mismatch",
                            cpu=int(cpu), memory=int(memory)))
    ok = bool(samples) and all(s["status"] == "matched" for s in samples)
    return dict(format="srbl-production-observations-v1", binding=binding, host="30.0.1", protocol=30,
                status="matched_samples" if ok else "incomplete", samples=samples, out_of_domain=excluded,
                universal_correspondence="open", harness=digest(binary.parent.parent.parent / "main.rs"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("run", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--endpoint", required=True)
    parser.add_argument("--claim", required=True)
    args = parser.parse_args()
    subject = case(args.run.resolve(), args.endpoint, args.claim)
    out = args.out.resolve()
    out.mkdir(parents=True)
    report = observe(build(out), *subject)
    write_json(out / "observations.json", report)
    print(report["status"], len(report["samples"]), "samples")
    sys.exit(0 if report["status"] == "matched_samples" else 3)
