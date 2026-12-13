"""Rebuild trusted local Lusterna results, checking positive proofs without an agent."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from benchmarks.qualification import prepare
from benchmarks.source import score as source
from srbl_core.execution import CheckError, digest, require
from srbl_core.goals import unique_object

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
LEAN_NAME = re.compile(r"[a-zA-Z_]\w*'*(?:\.[a-zA-Z_]\w*'*)*")
AXIOMS = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$", re.M)
CONFIG = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")


def read(path):
    return json.loads(path.read_text(), object_pairs_hook=unique_object)


def overview(text, cases):
    """Treat unrecognized statuses as observations. Only exact Proven is eligible."""
    require("# Lusterna Verification Report" in text and "### Overview" in text, "missing overview")
    expected = {c["lusterna_id"]: c["id"] for c in cases}
    rows = {}
    for line in text.split("### Overview", 1)[1].splitlines():
        if line.startswith("###"):
            break
        if "(#property-" not in line:
            continue
        match = source.ROW.fullmatch(line.strip())
        require(match, "malformed overview")
        number, title, status, good, total = match.groups()
        require(expected.pop(int(number), None) == title, "different or duplicate property")
        good, total = int(good), int(total)
        require(good <= total and (status != "Proven" or good == total > 0),
                "inconsistent theorem count")
        rows[title] = dict(verdict=status, count=total, audited=False, theorems={})
    require(not expected, "missing report properties")
    return rows


def labels(root, reference, project):
    output = root / "lusterna"
    spec = read(output / "lusterna.json")
    expected = read(reference / "lusterna.json")
    require(digest(root / "src/lib.rs") == digest(reference / "contract/src/lib.rs"), "changed source")
    require(spec["entrypoints"] == expected["entrypoints"] and not spec.get("infer")
            and not spec.get("add_opaque"), "changed scope")
    for props in [spec["properties"], read(output / "properties.json")]:
        require(source.index(props) == source.index(expected["properties"]), "changed locked properties")
    return overview((output / "report.md").read_text(), project["cases"])


def select_proven(submissions):
    names = {name for name, verdict in submissions.items() if verdict == "Proven"}
    require(all(LEAN_NAME.fullmatch(name) for name in names), "unexpected theorem name")
    return names


def check_dependencies(output, proven):
    found = {}
    for match in AXIOMS.finditer(output):
        name, deps = match.groups()
        require(name in proven and name not in found, f"unexpected or duplicate theorem {name}")
        axioms = sorted(dep.strip() for dep in deps.split(",")) if deps else []
        require(set(axioms) <= STANDARD, f"nonstandard axioms for {name}: {axioms}")
        found[name] = axioms
    require(found.keys() == proven, f"missing axiom reports for {sorted(proven - found.keys())}")
    return found


def check_output(output, project, rows, proven):
    """Cross-check compiled attributes, theorem targets and all positive dependencies."""
    axioms = check_dependencies(output, proven)
    seen = set()
    cases = {c["lusterna_id"]: c for c in project["cases"]}
    for line in output.splitlines():
        if not line.startswith("{"):
            continue
        tagged = json.loads(line, object_pairs_hook=unique_object)
        name = tagged["name"]
        require(name not in seen, "duplicate elaborated theorem")
        seen.add(name)
        if tagged["id"] is None:
            continue  # Auxiliary lemma. A positive submission still needs its axiom list.
        case = cases[tagged["id"]]
        key = case["id"]
        require(tagged["title"] == key, "changed Lean property label")
        row = rows[key]
        if row["verdict"] != "Proven":
            continue
        endpoint = ".".join([case["package"].replace("-", "_"), project["struct"], case["endpoint"]])
        require(name in proven and tagged["function"] == endpoint, f"wrong theorem or endpoint for {key}")
        require(tagged["issues"] == [] and tagged["axioms"] == [] and tagged["dropsWrites"] is False,
                f"unresolved proof issues for {key}")
        row["theorems"][name] = dict(module=tagged["module"], function=endpoint, axioms=axioms[name])
    require(proven <= seen, "positive submission missing from rebuilt modules")
    for key, row in rows.items():
        if row["verdict"] == "Proven":
            require(len(row["theorems"]) == row["count"], f"incomplete positive coverage for {key}")
            row["audited"] = True
    return axioms


def snapshot(root):
    paths = ["Cargo.toml", "Cargo.lock", "src/lib.rs", "lusterna/report.md",
             "lusterna/lusterna.json", "lusterna/properties.json", "lusterna/submissions/prove.json"]
    lean = root / "lusterna/lean"
    paths.extend("lusterna/lean/" + name for name in CONFIG)
    for folder in ("Extraction", "Spec"):
        paths.extend(str(p.relative_to(root)) for p in (lean / folder).rglob("*.lean"))
    return {path: digest(root / path) for path in sorted(paths)}


def rebuild(root, out, pins, proven):
    """Copy only Lean inputs. Reuse the primed external dependencies of the trusted project."""
    modules = []
    for path, pin in pins.items():
        if not path.startswith("lusterna/lean/"):
            continue
        rel = Path(path).relative_to("lusterna/lean")
        target = out / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / path, target)
        require(digest(target) == pin, "input changed during copy")
        if rel.parts[0] == "Spec":
            module = ".".join(rel.with_suffix("").parts)
            require(LEAN_NAME.fullmatch(module), "unsupported module")
            modules.append(module)
    require(modules, "no Spec modules")
    lines = ["import LusternaSpec", *[f"import {name}" for name in modules]]
    lines.append("#eval Lusterna.Spec.check #[" + ", ".join("`" + name for name in modules) + "] true")
    lines.extend(f"#print axioms {name}" for name in sorted(proven))
    (out / "Audit.lean").write_text("\n".join(lines) + "\n")
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1")
    env.setdefault("LEAN_NUM_THREADS", "2")
    for log, args, timeout in [("build.log", ["lake", "build", "Spec"], 900),
                               ("audit.log", ["lake", "env", "lean", "Audit.lean"], 180)]:
        with (out / log).open("x") as stream:
            subprocess.run(args, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           timeout=timeout, check=True)
    require(all(digest(out / Path(path).relative_to("lusterna/lean")) == pin
                for path, pin in pins.items() if path.startswith("lusterna/lean/")), "build inputs changed")
    return (out / "audit.log").read_text()


def audit(root, project, trial, out):
    out.mkdir(parents=True)
    result = dict(project=project["id"], trial=trial, status="invalid",
                  cases={c["id"]: dict(verdict="Missing", audited=False) for c in project["cases"]})
    try:
        with tempfile.TemporaryDirectory() as tmp:
            reference = Path(tmp)
            prepare.materialize(reference, project)
            rows = labels(root, reference, project)
            result["cases"] = rows
            result["cargo_changes"] = [f for f in ("Cargo.toml", "Cargo.lock")
                                       if digest(root / f) != digest(reference / "contract" / f)]
        pins = result["inputs"] = snapshot(root)
        proven = select_proven(read(root / "lusterna/submissions/prove.json")["theorems"])
        output = rebuild(root, out, pins, proven)
        result["axioms"] = check_output(output, project, rows, proven)
        require(pins == snapshot(root), "original inputs changed during rebuild")
        result["status"] = "checked"
    except (CheckError, KeyError, TypeError, ValueError, OSError, AttributeError, subprocess.SubprocessError) as err:
        result["diagnostic"] = str(err)
        for row in result["cases"].values():
            row.update(audited=False, theorems={})
    prepare.write_json(out / "audit.json", result)
    print(f"{trial}/{project['id']} {result.get('diagnostic', result['status'])}", flush=True)
    return result


def run(reports, out, trials, projects, jobs):
    reports, out = reports.resolve(strict=True), out.resolve()
    require(not out.is_relative_to(reports), "use a fresh directory outside the trusted input tree")
    suites = [p for p in prepare.manifest()["projects"] if p["scope"] == "matched"
              and (not projects or p["id"] in projects)]
    require(not projects or {p["id"] for p in suites} == set(projects), "unknown matched project")
    out.mkdir(parents=True)
    tasks = [(p, n, Path(str(n)) / p["id"]) for n in sorted(set(trials)) for p in suites]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(audit, reports / key, p, n, out / key) for p, n, key in tasks]
        results = [f.result() for f in futures]
    rows = [row for result in results for row in result["cases"].values()]
    summary = dict(format="srbl-external-audit-v1", trials=len(results),
                   manifest_sha256=digest(prepare.FIXTURES / "manifest.json"),
                   invalid=sum(r["status"] != "checked" for r in results),
                   reported=dict(Counter(row["verdict"] for row in rows)),
                   audited_proven=sum(row["audited"] for row in rows),
                   reports={str(key): digest(out / key / "audit.json") for _, _, key in tasks})
    prepare.write_json(out / "summary.json", summary)
    print(json.dumps({k: v for k, v in summary.items() if k != "reports"}, sort_keys=True))
    return int(summary["invalid"] > 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--project", action="append", help="Matched project ID, defaults to all six")
    parser.add_argument("--trial", action="append", type=int, choices=(1, 2, 3))
    parser.add_argument("--jobs", type=int, choices=range(1, 7), default=1)
    args = parser.parse_args()
    sys.exit(run(args.reports, args.out, args.trial or [1, 2, 3], args.project, args.jobs))
