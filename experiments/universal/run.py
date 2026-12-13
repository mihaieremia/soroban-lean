"""Rebuild the production certificate registry and independent x.3 component proofs."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

from reporting import render

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# A component's status never changes the independently computed certificate count.
COMPONENTS = {
    "eventpush": ("srbl-x3-eventpush-v1", "conditional_segment"),
    "pop": ("srbl-frame-pop-v1", "conditional_composition"),
    "shadow": ("srbl-x3-shadow-v1", "conditional_segment"),
    "debuggate": ("srbl-x3-debuggate-v1", "conditional_segment"),
    "metererror": ("srbl-x3-metererror-v1", "conditional_composition"),
    "effects": ("srbl-x3-effects-v1", "conditional_composition"),
    "trampoline": ("srbl-x3-trampoline-v1", "conditional_segment"),
    "evaluation": ("srbl-x3-evaluation-v1", "conditional_composition"),
    "correspondence": ("srbl-x3-correspondence-v1", "conditional_composition"),
    "lifecycle": ("srbl-x3-lifecycle-v1", "conditional"),
    "hook": ("srbl-x3-hook-v1", "conditional_segment"),
    "operands": ("srbl-x3-operands-v1", "conditional_segment"),
    "ownership": ("srbl-x3-ownership-v1", "conditional_composition"),
    "representation": ("srbl-x3-representation-v1", "conditional_composition"),
    "handles": ("srbl-x3-handles-v1", "conditional_segment"),
    "escalation": ("srbl-x3-escalation-v1", "conditional_composition"),
    "dataflow": ("srbl-x3-dataflow-v1", "conditional_composition"),
    "tracecells": ("srbl-x3-tracecells-v1", "conditional_segment"),
    "outcome": ("srbl-x3-outcome-v1", "conditional_segment"),
    "disabled": ("srbl-x3-disabled-v1", "conditional_segment"),
    "selection": ("srbl-x3-selection-v1", "conditional_segment"),
    "trap": ("srbl-x3-trap-v1", "conditional"),
    "store": ("srbl-x3-store-v1", "conditional_segment"),
    "writeback": ("srbl-x3-live-writeback-v1", "conditional_segment"),
    "delivery": ("srbl-x3-delivery-v1", "conditional_composition"),
    "arg": ("srbl-x3-validation-v1", "component_proved"),
    "dispatch": ("srbl-x3-dispatch-v1", "component_proved"),
    "failure": ("srbl-x3-failure-v1", "conditional"),
    "frame": ("srbl-x3-frame-v1", "conditional_composition"),
    "access": ("srbl-x3-field-access-v1", "conditional_segment"),
    "caller": ("srbl-x3-caller-v1", "conditional_segment"),
    "schedule": ("srbl-x3-metered-schedule-v1", "conditional_composition"),
    "flow": ("srbl-x3-fuel-flow-v1", "conditional_segment"),
    "meter": ("srbl-x3-meter-v1", "proved_under_extraction_assumptions"),
    "family": ("srbl-ledger-family-v1", "dependency_inventory_only"),
    "diagnostics": ("srbl-x3-diagnostic-v1", "conditional"),
    "journal": ("srbl-event-rollback-v1", "conditional"),
    "composition": ("srbl-x3-return-composition-v1", "conditional_composition"),
    "joint": ("srbl-x3-checked-result-v1", "conditional_segment"),
}


PIN_PATH = {
    "access": "frame/access-pins.json",
    "flow": "meter/flow/pins.json",
    "journal": "failure/journal-pins.json",
    "diagnostics": "failure/diagnostic-pins.json",
    "joint": "arg/joint_pins.json",
    "composition": "arg/compose_pins.json",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def assemble(out):
    registry = read(out / "replay/report.json")
    require(registry["format"] == "srbl-universal-replay-v1", "wrong registry")
    rows = registry["imports"]
    require(len({row["id"] for row in rows}) == len(rows) == 200, "bad import inventory")
    duties = {"body", "core", "state", "dispatch_abi", "metering", "errors", "rollback"}
    require(registry["registry"] == read(HERE / "replay/pins.json"), "registry drift")
    plans = registry["registry"]["components"]
    linked = registry["registry"]["linked"]
    require(registry["host"] == "30.0.1" and registry["protocol"] == 30
            and registry["graph"]["graph"] == registry["registry"]["graph"], "wrong production build")
    require(set(registry["evidence"]) == set(plans) | set(linked), "missing registry evidence")
    statements = {}

    def record(key, pins):
        claims = dict(pins.get("statements", {}))
        if key == "selection":
            require(not claims.keys() & pins["prefix"].keys(), "duplicate selection statement")
            claims.update(pins["prefix"])
        if key == "handles":
            claims = pins["Balance"] | pins["HandleLink"]
        for name in statements.keys() & claims.keys():
            require(claims[name] == statements[name], "different statement under repeated name " + name)
        statements.update(claims)
        return sorted(claims)

    for name, plan in plans.items():
        evidence = registry["evidence"][name]
        require(evidence["status"] == plan["status"] and
                evidence.get("open" if name == "refinement" else "assumptions") and
                evidence["production_import_equivalence"] == "open", "changed registry evidence")
        record(name, plan)
    index = read(ROOT / "cli/srbl_core/host30.json")
    require(set(index) == {row["id"] for row in rows}, "changed import keys")
    for row in rows:
        signature = [row["name"], [arg["type"] for arg in row["args"]], row["return"], row["model_reference"]]
        require(signature == index[row["id"]], "changed signature")
        require(set(row["duties"]) == duties, "incomplete duties")
        require(row["status"] in ("proved", "open"), "unknown disposition")
        relevant = [k for k, plan in plans.items() if plan["import"] == row["id"]]
        require(row["evidence"] == relevant, "changed evidence list")
        if row["status"] == "open":
            expected = dict.fromkeys(duties, "open")
            for key in relevant:
                for duty in plans[key]["duties"]:
                    expected[duty] = plans[key]["kind"]
            require(row["certificate"] is None and row["duties"] == expected, "changed open duty")
        if row["status"] == "proved":
            require(row["certificate"] and row["certificate"] in registry["registry"]["linked"]
                    and registry["registry"]["linked"][row["certificate"]]["import"] == row["id"]
                    and all(v == "proved" for v in row["duties"].values()), "unlinked certificate")
    proved = sum(row["status"] == "proved" for row in rows)
    require(registry["coverage"] == dict(proved=proved, total=200, open=200-proved),
            "coverage mismatch")
    require(registry["status"] == ("open" if proved < 200 else "complete"), "registry disposition")
    evidence = {}
    for key, (fmt, status) in COMPONENTS.items():
        path = out / key / "report.json"
        report = read(path)
        require(report["schema" if key == "shadow" else "format"] == fmt and report["status"] == status and
                report["production_import_equivalence"] == "open", f"unexpected {key} evidence")
        pins = read(HERE / PIN_PATH.get(key, key + "/pins.json"))
        require(report["pins"] == pins, f"stale {key} evidence")
        if key == "handles":
            require(report["machine_link"] is True and report["theorems"] ==
                    (pins["Balance"] | pins["HandleLink"]), "missing handle link")
        if key != "family":
            assumptions = report.get("assumptions")
            require(isinstance(assumptions, list) and assumptions and
                    all(isinstance(item, str) and item.strip() for item in assumptions),
                    f"missing {key} assumptions")
        if key in {"dispatch", "caller", "selection", "tracecells", "outcome", "composition",
                   "schedule", "delivery", "ownership", "hook", "operands", "representation",
                   "escalation", "dataflow", "correspondence", "evaluation", "effects", "trampoline", "pop", "debuggate"}:
            obligations = report.get("open")
            require(isinstance(obligations, list) and obligations and
                    all(isinstance(item, str) and item.strip() for item in obligations),
                    f"missing {key} obligations")
        evidence[key] = dict(status=status, sha256=digest(path),
                             statements=record(key, pins),
                             assumptions=report.get("assumptions", []), open=report.get("open", []))
    for key, root in (("evaluation", "SorobanUniversal.Sequence.Evaluation.compose"),
                      ("effects", "SorobanUniversal.Sequence.Writes.guest_checked")):
        proof = read(out / key / "report.json")
        require(proof["root"] == root and proof["closed_agreement_rejected"] is True,
                "wrong evaluator or missing negative certificate check")
        used = sorted(set(proof["dependencies"]) & statements.keys())
        require(used == proof["pins"]["required"] and root in used, "evaluator dependency drift")
    support = sorted(statements.keys() - set(used))
    row, = [r for r in rows if r["id"] == "x.3"]
    return dict(format="srbl-x3-integrated-v1", status=registry["status"],
                coverage=registry["coverage"], target=row, components=evidence,
                component_statement_count=len(statements),
                component_statement_hashes=statements,
                proof_graph=dict(root=root, closed_agreement=False, reachable=used, separate=support),
                registry_sha256=digest(out / "replay/report.json"),
                boundary_sha256=digest(HERE / "BOUNDARY.md"))


def publish(report, out):
    summary = render(report)
    (out / "summary.md").write_text(summary)
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


def run(out):
    out.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE="true", LEAN_NUM_THREADS="2", CARGO_BUILD_JOBS="2")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_TARGET_DIR"):
        env.pop(key, None)

    def invoke(label, script, args, expected=(0,)):
        log = out / (label + ".log")
        with log.open("w") as stream:
            result = subprocess.run([sys.executable, "-B", HERE / script, *args], env=env,
                                    cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, timeout=3600)
        require(result.returncode in expected, f"unexpected {label} status, see {log}")
        return result.returncode

    def component(name):
        script = ("failure/" + name + ".py" if name in ("diagnostics", "journal")
                  else name + "/check.py")
        code = invoke(name, script, ["--out", out / name],
                      (0, 3) if name == "replay" else (0,))
        if name == "replay":
            require(code == (3 if read(out / name / "report.json")["coverage"]["open"] else 0),
                    "registry disposition disagrees with exit code")
            for child in ("body", "state", "refinement"):
                invoke(child + "-controls", child + "/controls.py", [out / name / child])
            invoke("frame", "frame/check.py", ["--replay", out / "replay", "--out", out / "frame"])
            invoke("frame-controls", "frame/controls.py", [out / "frame"])
        elif name in ("lifecycle", "trap", "caller", "dispatch", "failure", "family", "meter"):
            invoke(name + "-controls", name + "/controls.py", [out / name])
        if name == "caller":
            invoke("selection", "selection/check.py", ["--caller", out / "caller", "--out", out / "selection"])
            invoke("operands", "operands/check.py", ["--selection", out / "selection",
                   "--caller", out / "caller", "--out", out / "operands"])
        if name == "meter":
            invoke("flow", "meter/flow/check.py", ["--meter", out / "meter", "--out", out / "flow"])
            invoke("flow-controls", "meter/flow/controls.py", [out / "flow"])
            for child in ("store", "writeback"):
                invoke(child, child + "/check.py", ["--flow", out / "flow", "--out", out / child])
                invoke(child + "-controls", child + "/controls.py", [out / child])
            invoke("disabled", "disabled/check.py", ["--store", out / "store", "--out", out / "disabled"])
            invoke("disabled-controls", "disabled/controls.py", [out / "disabled"])
        print(name, "replayed", flush=True)

    with ThreadPoolExecutor(max_workers=3) as pool:
        jobs = [pool.submit(component, name) for name in ("replay", "arg", "dispatch",
                                                          "meter", "failure", "family",
                                                          "diagnostics", "journal", "caller", "trap", "lifecycle")]
        for job in as_completed(jobs):
            job.result()
    invoke("effect-controls", "failure/effect_controls.py", [out / "diagnostics", out / "journal"])
    invoke("access", "frame/access.py", ["--replay", out / "replay",
            "--diagnostics", out / "diagnostics", "--out", out / "access"])
    invoke("joint", "arg/joint.py", ["--arg", out / "arg", "--body", out / "replay/body",
        "--state", out / "replay/state", "--dispatch", out / "dispatch", "--out", out / "joint"])
    invoke("composition", "arg/compose.py", ["--replay", out / "replay", "--failure", out / "failure",
            "--joint", out / "joint", "--out", out / "composition"])
    invoke("schedule", "schedule/check.py", ["--composition", out / "composition",
            "--flow", out / "flow", "--out", out / "schedule"])
    invoke("delivery", "delivery/check.py", ["--bundle", out, "--out", out / "delivery"])
    for extension in ("outcome", "tracecells", "hook"):
        invoke(extension, extension + "/check.py", ["--delivery", out / "delivery", "--out", out / extension])
    invoke("ownership", "ownership/check.py",
           ["--bundle", out, "--out", out / "ownership", "--fresh-parent"])
    for layer in ("escalation", "dataflow", "representation"):
        invoke(layer, layer + "/check.py", ["--bundle", out, "--out", out / layer])
    invoke("handles", "handles/check.py", ["--out", out / "handles", "--machine",
           out / "representation", out / "delivery"])
    invoke("handles-controls", "handles/controls.py", [out / "handles"])
    invoke("correspondence", "correspondence/check.py",
           ["--delivery", out / "delivery", "--out", out / "correspondence"])
    invoke("eventpush", "eventpush/check.py", ["--bundle", out, "--out", out / "eventpush"])
    invoke("pop", "pop/check.py", ["--out", out / "pop"])
    for layer in ("shadow", "debuggate"):
        invoke(layer, layer + "/check.py", ["--delivery", out / "delivery", "--out", out / layer])
    invoke("trampoline", "trampoline/check.py", ["--dispatch", out / "dispatch", "--out", out / "trampoline"])
    invoke("evaluation", "evaluation/check.py", ["--bundle", out, "--out", out / "evaluation"])
    invoke("metererror", "metererror/check.py", ["--bundle", out, "--out", out / "metererror"])
    invoke("effects", "effects/check.py", ["--bundle", out, "--out", out / "effects"])
    report = assemble(out)
    publish(report, out)
    return report["coverage"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    result = run(parser.parse_args().out.resolve())
    print(json.dumps(result, sort_keys=True))
    sys.exit(3 if result["open"] else 0)
