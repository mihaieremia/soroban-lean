"""Install result validation and conversion in the conditional x.3 phase proof."""
import argparse
import json
import os
import re
from pathlib import Path
from check import HERE, ROOT, environment, lean, require, run, sha, statements
from joint import inputs


def extra(replay, failure):
    return {
        "Simulation": replay / "bridge/Simulation.lean",
        "Sequence": replay / "bridge/Sequence.lean",
        "General": failure / "General.lean",
        "FailureFacts": HERE.parent / "failure/FailureFacts.lean",
        "BodyBridge": replay / "bridge/BodyBridge.lean",
        "Joined": HERE.parent / "refinement/Joined.lean",
        "ReturnBridge": HERE / "ReturnBridge.lean",
        "TraceFlow": HERE.parent / "trace/TraceFlow.lean",
        "ExtractedTrace": replay / "trace/ExtractedTrace.lean",
        "Gate": HERE.parent / "trace/Gate.lean",
        "TraceBridge": HERE / "TraceBridge.lean",
    }


def scoped(name, text):
    if name in ("General", "FailureFacts"):
        return re.sub(r"\b(Tag|ScErrorType|ScErrorCode)\b", r"Fault\1", text)
    if name in ("BodyBridge", "Joined"):
        return text.replace("srbl_host30", "srbl_Body").replace("import GetterProof", "import LocalGetterProof")
    return text


def check(out, replay, failure, joint):
    pins = json.loads((HERE / "compose_pins.json").read_text())
    signed = json.loads((HERE / "joint_pins.json").read_text())
    earlier = json.loads((joint / "report.json").read_text())
    require(earlier["pins"] == signed and earlier["status"] == "conditional_segment", "stale joint")
    out.mkdir(parents=True)
    env = environment()
    run(out, env, "base", ["lake", "build", "SorobanLean.Host.LedgerContext",
                           "SorobanLean.Host.GuestAbi", "SorobanLean.ProofAudit"], ROOT)
    env["LEAN_PATH"] = str(out)
    # Recompile without importing earlier oleans.
    for name in inputs(joint, joint, joint, joint):
        raw = (joint / (name + ".lean")).read_bytes()
        require(sha(raw) == signed["modules"][name], f"modified joint dependency {name}")
        (out / (name + ".lean")).write_bytes(raw)
        log = lean(out, env, name, out)
    require(statements(log) == signed["statements"], "joint statement changed")
    proof_logs = []
    for name, src in extra(replay, failure).items():
        raw = src.read_bytes()
        require(sha(raw) == pins["inputs"][name], f"drift in {name}")
        source = scoped(name, raw.decode())
        require(sha(source.encode()) == pins["modules"][name], f"scope drift in {name}")
        (out / (name + ".lean")).write_text(source)
        log = lean(out, env, name, out)
        if name in ("TraceBridge", "ReturnBridge"):
            proof_logs.append(log)
    require(statements("\n".join(proof_logs)) == pins["statements"], "composition statement changed")
    report = dict(format="srbl-x3-return-composition-v1", status="conditional_composition",
                  pins=pins, production_import_equivalence="open",
                  assumptions=["Extraction and specialization assumptions of constituent proofs.",
                               "The check and marshal adapters project only the returned value.",
                               "Actual callback binding, frame duties and diagnostic simulation remain required."],
                  open=["trace observations and callbacks", "fuel return", "charge", "escalation",
                        "caller access", "refill", "cleanup"])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("replay", "failure", "joint", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    print(check(**{k: v.resolve() for k, v in vars(parser.parse_args()).items()}))
