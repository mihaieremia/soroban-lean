"""Offline regression panel for the bundled toy arithmetic contract."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
from string import Template
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LINE = "(amount - fee, fee)"
THEOREM = "FeeSplitProof.split_exact_fee"
LOCK = "fe614ace89c26ecf787c9b09d939ab41e09b5b6d21d9c8831fbf540aec6e70ff"

# id, guard, return pair, input amount, request, observed net, observed charge.
# Every guard is disjoint from the three original regression samples.
CASES = [
    ("original", None),
    ("unfinished-proof", None),
    ("reverse", "amount == 42", "(fee, amount - fee)", 42, 5, 5, 37),
    ("lost-charge", "amount == 15", "(amount - fee, 0)", 15, 4, 11, 0),
    ("lost-net", "requested_fee == 3", "(0, fee)", 11, 3, 0, 3),
    ("repeat-total", "amount == 17", "(amount, amount)", 17, 7, 17, 17),
    ("repeat-part", "amount == 13", "(fee, fee)", 13, 6, 6, 6),
    ("repeat-rest", "requested_fee == 8", "(amount - fee, amount - fee)", 30, 8, 22, 22),
    ("zero-request", "requested_fee == 0", "(0, amount)", 19, 0, 0, 19),
    ("equal-parts", "requested_fee == amount", "(amount, 0)", 23, 23, 23, 0),
    ("one-unit", "amount == 1", "(amount, 0)", 1, 2, 1, 0),
    ("max-amount", "amount == 4294967295", "(amount, 0)", 4294967295, 1, 4294967295, 0),
    ("max-request", "requested_fee == 4294967295", "(0, requested_fee)", 7, 4294967295, 0, 4294967295),
    ("zero-pair", "amount == 0 && requested_fee == 0", "(1, 0)", 0, 0, 1, 0),
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def refutation(case):
    _, _, _, amount, request, net, charge = case
    cap = min(amount, request)
    require((net, charge) != (amount - cap, cap), "incorrect expected witness")
    calculation = "simp [fee_split_aeneas.FeeSplitContract.split, bind_ok]"
    if "amount - fee" in case[2]:
        calculation = (f"have diff : ({amount}#u32 - {cap}#u32 : Result Std.U32) = ok {amount-cap}#u32 := by rfl\n"
                       "    simp [fee_split_aeneas.FeeSplitContract.split, bind_ok, diff]")
    return Template((HERE / "Refute.lean.in").read_text()).substitute(
        amount=amount, request=request, net=net, charge=charge, calculation=calculation)


def invoke(cmd, cwd, out, name):
    with (out / (name + ".log")).open("w") as log:
        proc = subprocess.run(cmd, cwd=cwd, stdout=log, stderr=subprocess.STDOUT, timeout=600)
    return proc.returncode


def check_case(bin_path, project, case, out, original, proof):
    name, guard, *values = case
    target = out / name
    target.mkdir()
    manifest = project / "exact-fee.json"
    code = project / "contract/src/lib.rs"
    source = original
    candidate = proof
    if guard:
        source = source.replace(LINE, f"if {guard} {{ {values[0]} }} else {{ {LINE} }}")
    if name == "unfinished-proof":
        candidate = proof.replace("  let fee :=", "  fail\n  let fee :=", 1)
    (project / "additional/ExactFee.lean").write_text(candidate)
    code.write_text(source)
    (target / "lib.rs").write_text(source)
    row = dict(id=name, expected="refuted" if guard else "open" if name == "unfinished-proof" else "proved",
               actual="error", source_sha256=digest(code))
    start = time.monotonic()
    try:
        extra = target / "extraction"
        require(invoke([bin_path, "extract", "--manifest", manifest, "--out", extra, "--json"],
                       project, target, "extract") == 0, "extraction failed")
        for file in ("Types.lean", "Funs.lean"):
            shutil.copyfile(extra / "FeeSplitAeneas" / file, project / "lean/FeeSplitAeneas" / file)
        run = target / "verification"
        row["exit"] = invoke([bin_path, "verify", "--manifest", manifest, "--require-coverage",
                              "--out", run, "--json"], project, target, "verify")
        report = json.loads((run / "report.json").read_bytes())
        stages = {s["name"]: s["status"] for s in report["stages"]}
        require(all(stages.get(k) == "passed" for k in ("native", "wasm-build", "inventory", "wasm-test",
                "charon", "aeneas", "source-inventory", "compare", "lake-build", "lean-imports")),
                "failed before the proof stage")
        for log, test in (("native", "test::endpoint_returns_conserved_split"),
                          ("wasm-test", "wasm_endpoint_returns_conserved_split")):
            require(f"test {test} ... ok" in (run / (log + ".log")).read_text().splitlines(),
                    f"{test} did not run")
        row.update(samples="passed", wasm_sha256=report["wasm_sha256"],
                   generated_sha256=report["generated_sha256"]["Funs.lean"], proof=stages["lean-proof"])
        if row["exit"] == 0:
            require(report["status"] == "passed" and stages["statement-lock"] == "passed"
                    and report["theorem_type_sha256"] == {THEOREM: LOCK}, "unlocked result")
            row["actual"] = "proved"
        else:
            require(row["exit"] == 1 and report["status"] == "failed" and stages["lean-proof"] == "failed"
                    and "statement-lock" not in stages and "error:" in (run / "lean-proof.log").read_text(),
                    "unexpected verifier failure")
            row["actual"] = "open"
            if guard:
                witness = (project / "additional/Signatures.lean").read_text() + refutation(case)
                (target / "Refute.lean").write_text(witness)
                require(invoke(["lake", "env", "lean", "--root", target, target / "Refute.lean"],
                               project / "lean", target, "refute") == 0, "negation unproved")
                log = (target / "refute.log").read_text()
                require("Refute:" in log and "declarations audited" in log and
                        'SRBL_THEOREM_TYPE {"name":"eval_refutation"' in log, "negation audit missing")
                row.update(actual="refuted", witness=values[1:], refutation_sha256=digest(target/"Refute.lean"))
    except (ValueError, KeyError, OSError, subprocess.TimeoutExpired) as exc:
        row["error"] = str(exc)
    row["seconds"] = round(time.monotonic()-start, 3)
    print(name, row["actual"], row.get("error", ""), flush=True)
    return row


def worker(args, cases):
    with tempfile.TemporaryDirectory(prefix="srbl-arithmetic-") as work:
        root = Path(work)
        for dep in ("aeneas-bridge", "SorobanLean", "SorobanLean.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
            (root / dep).symlink_to(ROOT / dep)
        project = root / "examples/fee"
        files = ("exact-fee.json", "contract", "aeneas", "additional", "lean")
        example = ROOT / "examples/fee-split"
        for name in files:
            path = project / name
            path.parent.mkdir(parents=True, exist_ok=True)
            if (example / name).is_dir():
                shutil.copytree(example / name, path, ignore=shutil.ignore_patterns(".lake", "target", "test_snapshots"))
            else:
                shutil.copyfile(example / name, path)
        shutil.copyfile(ROOT / "experiments/wasm/fee.lock", project / "contract/Cargo.lock")
        shutil.copyfile(ROOT / "tests/fixtures/baseline/fee-audit.lock", project / "aeneas/Cargo.lock")
        (project / "lean/.lake").mkdir()
        (project / "lean/.lake/packages").symlink_to(example / "lean/.lake/packages")
        original = (project / "contract/src/lib.rs").read_text()
        proof = (project / "additional/ExactFee.lean").read_text()
        require(original.count(LINE) == 1, "unexpected contract template")
        require(digest(project / "additional/Signatures.lean") ==
                "1a5b0e036b44e56d2d866ca7fcfca470e7db93db874b502ffe8f5c5edae74c56",
                "independent signature changed")
        require(json.loads((project / "additional/theorems.lock.json").read_bytes())["sha256"] == {THEOREM: LOCK},
                "statement lock changed")
        return [check_case(args.bin, project, case, args.out, original, proof) for case in cases]


def score(rows):
    require([r["id"] for r in rows] == [c[0] for c in CASES], "incomplete or reordered panel")
    unexpected = [r["id"] for r in rows if r["expected"] != r["actual"] or r.get("error")]
    negatives = [r for r in rows if r["expected"] == "refuted"]
    return dict(format="srbl-arithmetic-eval-v1", theorem=THEOREM, locked_type=LOCK,
                total=len(rows), seeded=len(negatives),
                rejected=sum(r.get("proof") == "failed" and r.get("exit") == 1 for r in negatives),
                refuted=sum(r["actual"] == "refuted" for r in negatives),
                cases=rows, unexpected=unexpected, exit_code=int(bool(unexpected)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, default=os.environ.get("SRBL_BIN", "srbl"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    args = parser.parse_args()
    args.bin = Path(shutil.which(str(args.bin)) or args.bin).absolute()
    args.out = args.out.resolve()
    args.out.mkdir(parents=True)
    os.environ.update(CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    for key in ("CARGO_TARGET_DIR", "LEAN_PATH", "PYTHONPATH"):
        os.environ.pop(key, None)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = pool.map(lambda i: worker(args, CASES[i::args.jobs]), range(args.jobs))
        lookup = {row["id"]: row for batch in results for row in batch}
    rows = [lookup[c[0]] for c in CASES]
    data = score(rows)
    print(f'{data["refuted"]}/{data["seeded"]} incorrect outputs refuted, unexpected: {data["unexpected"]}')
    (args.out / "summary.json").write_text(json.dumps(data, indent=2)+"\n")
    return data["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
