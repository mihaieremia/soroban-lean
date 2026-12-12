"""Measure Linux fee demo startup and a warm verify in the same project."""
import argparse
from hashlib import sha256
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time
import venv

ROOT = Path(__file__).resolve().parents[2]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def measure(cli, cwd, label, args):
    times = {}
    output = cwd / (label + ".json")
    start = time.monotonic()
    with output.open("w") as stream, (cwd / (label + ".log")).open("w") as log:
        with subprocess.Popen([cli, *args, "--json"], cwd=cwd, stdout=stream, stderr=subprocess.PIPE,
                              text=True) as proc:
            for line in proc.stderr:
                log.write(line)
                if line.startswith("srbl: "):
                    times[line.strip()[6:]] = time.monotonic()
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            if proc.returncode:
                raise RuntimeError(f"Failed {label}, inspect {output} and {log.name}")
    elapsed = time.monotonic() - start
    result = json.loads(output.read_bytes())
    report = Path(result["report"])
    if label == "fresh":
        if result["review"] != "required":
            raise ValueError("unexpected review status")
        report = Path(result["run"]) / report
    data = json.loads(report.read_bytes())
    if data["status"] != "passed" or any(s["status"] != "passed" for s in data["stages"]):
        raise ValueError(f"incomplete proof in {report}")
    return dict(seconds=round(elapsed, 3), proof_seconds=round(times["statement-lock"] - times["lean-proof"], 3),
                max_rss_kib=usage.ru_maxrss, report_sha256=digest(report)), data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wheel", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--pairs", type=int, default=5)
    args = parser.parse_args()
    if not sys.platform.startswith("linux") or args.pairs < 1:
        parser.error("requires Linux and at least one pair")
    out = args.out.resolve()
    out.mkdir(parents=True)
    os.environ.update(SRBL_HOME=str(ROOT), CARGO_NET_OFFLINE="true", PIP_NO_INDEX="1",
                      GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    os.environ.pop("CARGO_TARGET_DIR", None)
    start = time.monotonic()
    venv.create(out / "env", with_pip=True)
    cli = out / "env/bin/srbl"
    subprocess.run([cli.with_name("pip"), "install", "--no-deps", args.wheel.resolve()], check=True)
    rows = []
    summary = dict(wheel_sha256=digest(args.wheel), install_seconds=round(time.monotonic() - start, 3),
                   pairs=rows, scope="Linux, primed dependencies, fresh project then cached project")
    expected = json.loads((ROOT / "examples/fee-split/additional/theorems.lock.json").read_bytes())["sha256"]
    for index in range(args.pairs):
        cwd = out / f"consumer {index + 1}"
        cwd.mkdir()
        fresh, report = measure(cli, cwd, "fresh", ["demo", "fee"])
        run = Path(json.loads((cwd / "fresh.json").read_bytes())["run"])
        warm, repeat = measure(cli, cwd, "warm", ["verify", "--manifest", run / "fee/exact-fee.json",
                                                 "--require-coverage", "--out", cwd / "repeat"])
        if report["theorem_type_sha256"] != expected or any(
                report[key] != repeat[key] for key in ("theorem_type_sha256", "wasm_sha256", "generated_sha256",
                                                       "proof_sha256", "assumptions", "manifest_sha256")):
            raise ValueError("fee proof changed")
        rows.append(dict(fresh=fresh, warm=warm, wasm_sha256=report["wasm_sha256"]))
        print(rows[-1], flush=True)
    for mode in ("fresh", "warm"):
        summary[mode] = {}
        for key in ("seconds", "proof_seconds", "max_rss_kib"):
            values = sorted(row[mode][key] for row in rows)
            summary[mode][key] = dict(median=statistics.median(values), p95=values[math.ceil(.95 * len(values))-1])
    (out / "timings.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
