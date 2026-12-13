"""Offline replay of the reviewed registry. Exit 3 means open coverage."""
import argparse
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys

from inventory import (HERE, ROOT, TOTAL, VERSION, digest, read, require, resolve,
                       sha, unique, verify_tree)

BRIDGE_INPUTS = ("body", "state", "refinement")
DUTIES = ("body", "core", "state", "dispatch_abi", "metering", "errors", "rollback")
COMPONENTS = ("conditional_composition", "conditional", "component", "model")
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
BASE = ("SorobanLean/ProofAudit", "SorobanLean/Host/Value", "SorobanLean/Host/LedgerContext")


def verify_sources(pins):
    for name, expected in pins["sources"].items():
        require(digest(ROOT / name) == expected, f"source changed: {name}")


def run(args, cwd, env, log):
    with log.open("w") as stream:
        result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                timeout=1800)
    require(result.returncode == 0, f"replay failed, see {log}")
    return log.read_text()


def lean(src, base, env, directory, output=None):
    cmd = ["lean", "--root=" + str(base)]
    if output:
        cmd.extend(["-o", output])
    return run([*cmd, src], ROOT, env, directory / (src.stem + ".log"))


def boot(out, env):
    out.mkdir()
    (out / "SorobanLean/Host").mkdir(parents=True)
    for name in BASE:
        lean(ROOT / (name + ".lean"), ROOT, env, out, out / (name + ".olean"))
    lean(HERE / "Audit.lean", HERE, env, out, out / "Audit.olean")
    # Negative controls are checked in a separate process, without an olean.
    source = out / "Controls.lean"
    shutil.copyfile(HERE / "Controls.lean.in", source)
    lean(source, out, env, out)


def statements(log):
    pairs = []
    for line in log.splitlines():
        if line.startswith("SRBL_THEOREM_TYPE "):
            item = json.loads(line.split(" ", 1)[1], object_pairs_hook=unique)
            pairs.append((item["name"], sha(item["type"].encode())))
    return unique(pairs)


def closed_plan(plan):
    """Only invoked for a reviewed linked entry, never for a component."""
    require(set(plan["duties"]) == set(DUTIES), "missing certificate duty")
    require(plan["root"] in plan["statements"], "missing certificate theorem")
    names = list(plan["duties"].values())
    require(len(set(names)) == len(DUTIES) and plan["root"] not in names and
            set(names) <= plan["statements"].keys(), "missing distinct duty proofs")
    require(plan["assumptions"] and plan["boundary"] and not plan["open"],
            "incomplete boundary or assumptions")
    return "#require_closed_agreement " + plan["root"] + " via " + ", ".join(sorted(names))


def audit(key, plan, out, env, *, linked=False):
    """Re-import fresh output and traverse its proof terms independently of producer logs."""
    names = plan["statements"]
    require(names and plan["modules"] and all(IDENTIFIER.fullmatch(n)
            for n in [*names, *plan["modules"]]), "unexpected Lean identifier")
    directory = out / key
    lines = ["import Audit"]
    for module in plan["modules"]:
        path = directory / (module.replace(".", "/") + ".olean")
        require(path.is_file() and not path.is_symlink(), f"missing module {module}")
        lines.append("import " + module)
    lines += ["#emit_soroban_theorem_type " + name for name in sorted(names)]
    if linked:
        lines.append(closed_plan(plan))
    elif key == "refinement":
        # The real generic theorem must not be acceptable as a closed production claim.
        lines.extend(["/-- error: expected a closed SorobanUniversal.Agreement -/",
                      "#guard_msgs in",
                      "#require_closed_agreement SorobanUniversal.Sequence.compose via SorobanUniversal.assemble"])
    path = out / ("Audit_" + key + ".lean")
    path.write_text("\n".join(lines) + "\n")
    paths = [env["LEAN_PATH"], str(directory)]
    if plan["bridge"]:
        paths.append(subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                     cwd=ROOT / "aeneas-bridge", text=True, env=env).strip())
    log = lean(path, out, dict(env, LEAN_PATH=os.pathsep.join(paths)), out)
    require(statements(log) == names, f"{key} statement mismatch")


def replay(key, plan, pins, out, env, *, linked=False):
    require(re.fullmatch("[a-z_]+", key), "unexpected recipe")
    script = HERE.parent / key / "check.py"
    args = []
    if key == "bridge":
        script = HERE.parent / "refinement/bridge.py"
        for dependency in BRIDGE_INPUTS:
            args.extend(["--" + dependency, out / dependency])
    require(str(script.relative_to(ROOT)) in pins["sources"], "unlocked recipe")
    # Never use a user's previous report, olean directory or arbitrary command.
    run([sys.executable, "-B", script, "--out", out / key, *args], ROOT, env, out / (key + ".log"))
    report = read(out / key / "report.json")
    require(report["status"] == plan["status"], f"{key} status mismatch")
    require(all(report.get(k, plan["import"]) == plan["import"] for k in ("import", "import_id")),
            "producer reported a different import")
    if linked:
        require(plan["boundary"] == pins["sources"]["experiments/universal/BOUNDARY.md"] and
                report["import"] == plan["import"] and report["production_import_equivalence"] == "proved",
                "wrong linked certificate")
    else:
        require(plan["kind"] in COMPONENTS and set(plan["duties"]) <= set(DUTIES)
                and report["production_import_equivalence"] == "open", "invalid component")
    audit(key, plan, out, env, linked=linked)
    return {k: report[k] for k in ("status", "assumptions", "open", "production_import_equivalence")
            if k in report}


def coverage(imports, components, certified):
    rows = {r["id"]: dict(r, status="open", duties=dict.fromkeys(DUTIES, "open"),
                           certificate=None, evidence=[]) for r in imports}
    require(len(rows) == len(imports) == TOTAL, "non-unique import inventory")
    for key, plan in components.items():
        row = rows[plan["import"]]
        row["evidence"].append(key)
        for duty in plan["duties"]:
            row["duties"][duty] = plan["kind"]
    for key, plan in certified.items():
        closed_plan(plan)
        row = rows[plan["import"]]
        require(row["certificate"] is None, "duplicate production certificate")
        row.update(certificate=key, status="proved", duties=dict.fromkeys(DUTIES, "proved"))
    count = sum(r["certificate"] is not None for r in rows.values())
    return dict(proved=count, total=TOTAL, open=TOTAL - count), list(rows.values())


def check(out):
    pins = read(HERE / "pins.json")
    verify_sources(pins)
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_BUILD_JOBS="2", LEAN_NUM_THREADS="2",
               PYTHONDONTWRITEBYTECODE="1")
    for name in ("RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_TARGET_DIR",
                 "CARGO_ENCODED_RUSTFLAGS", "LEAN_SRC_PATH", "LEAN_PATH", "PYTHONPATH"):
        env.pop(name, None)
    for tool, version in pins["versions"].items():
        actual = subprocess.check_output([tool, "--version"], env=env, cwd=ROOT, text=True)
        require(actual.strip() == version, f"{tool} version changed")
    imports, graph, crates = resolve(out / "build", env, pins)
    env["LEAN_PATH"] = str(out / "base")
    boot(out / "base", env)
    # The body bridge requires freshly replayed terms from all three inputs.
    components = pins["components"]
    evidence = {}
    for key in sorted(components, key=lambda k: (k == "bridge", k)):
        evidence[key] = replay(key, components[key], pins, out, env)
    for key, plan in pins["linked"].items():
        evidence[key] = replay(key, plan, pins, out, env, linked=True)
    verify_sources(pins)
    require(read(HERE / "pins.json") == pins, "registry changed during replay")
    for src, checksum in crates.values():
        verify_tree(src, checksum)
    counts, rows = coverage(imports, pins["components"], pins["linked"])
    report = dict(format="srbl-universal-replay-v1", host=VERSION, protocol=30, graph=graph,
                  status="open" if counts["open"] else "complete", coverage=counts, imports=rows,
                  registry=pins, evidence=evidence)
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    result = check(parser.parse_args().out.resolve())
    print(json.dumps(result, sort_keys=True))
    sys.exit(3 if result["open"] else 0)
