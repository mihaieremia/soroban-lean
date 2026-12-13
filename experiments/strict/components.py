"""Independently replay pinned SDK components twice and index conditional evidence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
FAMILIES = {"val": ("val", 36), "map": ("map", 16), "storage": ("setter", 10), "address": ("address", 12)}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def collect(out):
    crates, statements, reports = {}, {}, {}
    tools = None
    for family, (tag, count) in FAMILIES.items():
        name = f"sdk-{family}-extraction"
        first, second = [(out / stage / family / "report.json").read_bytes()
                         for stage in ("initial", "replay")]
        require(first == second, f"{family} replay changed")
        row = json.loads(first)
        pins = row["pins"]
        require(row["format"] == f"srbl-sdk-{tag}-v1" and row["sdk"] == "30.0.0" and
                row["status"] == "proved_under_extraction_assumptions" and row["assumptions"] and
                row["production_import_equivalence"] == "open", f"{family} evidence level")
        require(pins == json.loads((ROOT / "experiments" / name / "pins.json").read_text()),
                f"{family} pin mismatch")
        if family == "address":
            require(row.get("target") == "wasm32v1-none", "wrong address target")
        if family == "map":
            require(set(row["targets"]) == {"native", "wasm"}, "missing map target")
            controls = [r["negative_control"] for r in row["targets"].values()]
        else:
            controls = [row["negative_control"]]
        require(all(c == "rejected" for c in controls), f"{family} missing controls")
        pair = [pins["charon"], pins["aeneas"]]
        require(tools is None or pair == tools, "different extraction tools")
        tools = pair
        for path, digest in pins["crates"].items():
            require(crates.setdefault(path, digest) == digest, f"conflicting SDK source {path}")
        require(len(pins["statements"]) == count, f"{family} theorem inventory")
        for theorem, digest in pins["statements"].items():
            require(theorem not in statements and re.fullmatch("[a-f0-9]{64}", digest),
                    f"duplicate or invalid theorem {theorem}")
            statements[theorem] = dict(family=family, statement_sha256=digest)
        reports[family] = dict(report_sha256=hashlib.sha256(first).hexdigest(),
                               assumptions=row["assumptions"], controls=len(controls))
    return dict(format="srbl-sdk-components-v1", status="conditional", sdk="30.0.0",
                production_import_equivalence="open", reports=reports, crates=crates,
                statements=statements, charon=tools[0], aeneas=tools[1])


def main(out):
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file",
               MATHLIB_NO_CACHE_ON_UPDATE="1", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2")
    for stage in ("initial", "replay"):
        directory = out / stage
        directory.mkdir()
        for family in FAMILIES:
            checker = ROOT / "experiments" / f"sdk-{family}-extraction" / ("address_check.py" if family == "address" else "check.py")
            with (directory / f"{family}.log").open("w") as log:
                subprocess.run([sys.executable, "-B", checker, "--out", directory / family,
                                *([] if family == "address" else ["--controls"]), "--cargo-target", out / "cargo-cache"],
                               cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    evidence = collect(out)
    (out / "index.json").write_text(json.dumps(evidence, indent=2, sort_keys=True) + "\n")
    print(len(evidence["statements"]), "conditional SDK statements replayed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    main(parser.parse_args().out.resolve())
