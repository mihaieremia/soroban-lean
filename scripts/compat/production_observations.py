"""Replay a two-u32 source requirement on the scanned Wasm under host 30.0.1."""
import argparse
import operator
from dataclasses import dataclass
import itertools
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "cli"))
from srbl_core import formula, hybrid, repository_report, typed_rule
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
    source = source.replace(key, "function_name: args.next().unwrap().as_str()")
    result = "let encoded = output.encoded_invoke_result.unwrap();"
    require(source.count(result) == 1, "unexpected host result site")
    # Observe the public host classification independently of Aeneas's
    # more specific arithmetic failure. Harness panics never count as traps.
    source = source.replace(result, """
    let encoded = match output.encoded_invoke_result {
        Ok(value) => value,
        Err(err) if err.error.is_type(ScErrorType::WasmVm)
                    && err.error.is_code(ScErrorCode::InvalidAction) => {
            println!("{} {} {:x} {amount} {requested} WasmVm.InvalidAction {} {}",
                VERSION.pkg, VERSION.interface.protocol, digest,
                budget.get_cpu_insns_consumed().unwrap(), budget.get_mem_bytes_consumed().unwrap());
            return;
        },
        Err(err) => panic!("unexpected host error: {:?}", err),
    };""")
    (out / "main.rs").write_text(source)
    subprocess.run(["cargo", "build", "--locked", "--offline", "--target-dir", "target"],
                   cwd=out, check=True, timeout=900)
    return out / "target/debug/srbl-host30"


@dataclass(frozen=True)
class Typed:
    rule: dict
    names: tuple
    parts: dict

    def holds(self, clauses, x, y, result=None):
        """Evaluate previously type-checked two-U32 predicates over mathematical integers."""
        inputs = dict(zip(self.names, (x, y)))
        operations = dict(add=operator.add, sub=operator.sub, mul=operator.mul, div=operator.floordiv,
                          mod=operator.mod, min=min, max=max, implies=lambda a, b: not a or b,
                          **{k: getattr(operator, k) for k in ("eq", "ne", "lt", "le", "gt", "ge")})

        def evaluate(node):
            if type(node) in (int, bool):
                return node
            op, value = next(iter(node.items()))
            if op in ("arg", "old"):
                return inputs[value]
            if op in ("new", "result"):
                return result
            if op == "not":
                return not evaluate(value)
            if op in ("and", "or"):
                return (all if op == "and" else any)(map(evaluate, value))
            return operations[op](*map(evaluate, value))
        return all(map(evaluate, clauses))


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
    if "typed" in rule:
        text = rule["typed"]
        expr = Typed(text, tuple(a["name"] for a in abi["inputs"]), typed_rule.compile_parts(text, abi))
    else:
        op = formula.operation(rule["operation"], rule.get("formula"), None)
        expr = formula.expression(op.split("-")[1:] if op.startswith("expr-") else [op, "x", "y"])
        text = expr.text
    return wasm, expr, dict(endpoint=target, claim=claim, expression=text,
                            receipt=receipt["sha256"], frozen=check["frozen_sha256"],
                            wasm=artifact["sha256"], proof=check["proof_sha256"])


def observe(binary, wasm, expr, binding):
    samples, excluded = [], []
    for x, y in itertools.product(VALUES, repeat=2):
        if isinstance(expr, Typed):
            if not expr.holds(expr.rule.get("requires", []), x, y):
                excluded.append([x, y])
                continue
            expected = expr.rule
        else:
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
        if raw == "WasmVm.InvalidAction":
            expected_trap = isinstance(expr, Typed) and "fails" in expr.rule
            samples.append(dict(inputs=[x, y], expected=expected, observed_error=raw,
                                status="matched" if expected_trap else "mismatch",
                                observation_scope="host_error_class_only", cpu=int(cpu), memory=int(memory)))
            continue
        if isinstance(expr, Typed):
            matched = (len(raw) == 16 and raw.startswith("00000003") and "ensures" in expr.rule
                       and expr.holds(expr.rule["ensures"], x, y, int(raw[8:], 16)))
        else:
            matched = raw == f"00000003{expected:08x}"
        samples.append(dict(inputs=[x, y], expected=expected, observed_xdr=raw,
                            status="matched" if matched else "mismatch",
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
