"""Single-contract verification and evidence."""

import difflib
import hashlib
import json
import os
from pathlib import Path
import tempfile

from .evidence import emit_evidence, reference_commands
from .execution import CheckError, Stages, commit_info, digest, doctor, lean_inputs, require, write_json
from .extraction import endpoint_sources, extract_commands, inventory, linked_inventory, normalized
from .lean import PROOF_FILE, compare_statements, proof_declarations, reviewed_statements, theorem_commands
from .manifest import PATHS, load, project_path, shape


def verify(manifest, output, require_coverage=False, *, audit_check=False, all_features_test=False, review=None, provenance=False, candidate=None):
    root, m = load(manifest)
    source = commit_info(root)
    output.mkdir(parents=True, exist_ok=True)
    report = {"version": 1, "status": "failed", "source": source,
              "manifest_sha256": digest(manifest), "stages": [], "assumptions": m["assumptions"],
              "properties": [{**p, "status": "unchecked"} for p in m["properties"]]}
    contract, audit, lean, proof, wasm = (project_path(root, m[k]) for k in PATHS)
    if candidate is not None:
        proof = candidate
        report["proof_origin"] = "scratch_candidate"
    package = ["--package", m["package"]] if "package" in m else []
    generated = {}
    stages = Stages(report, output)

    try:
        require(m["properties"], "no properties registered; add a Lean theorem and its endpoint mapping")
        expected_statements = reviewed_statements(root, m)
        if review is not None:
            require(expected_statements is not None, "strict review requires a statement_lock")
            require_coverage = True
        report["tools"] = doctor(lean)
        require(all(t["ok"] for t in report["tools"].values()), "toolchain check failed; run srbl doctor")
        stages.command("native", ["cargo", "test", "--manifest-path", contract, *package, "--lib"], root)
        if audit_check:
            stages.command("audit-check", ["cargo", "check", "--manifest-path", audit], root)
        if all_features_test:
            stages.command("all-features-test", ["cargo", "test", "--manifest-path", contract, *package,
                                                 "--all-features", "--lib"], root)
        with tempfile.TemporaryDirectory(prefix="srbl-wasm-") as fresh:
            stages.command("wasm-build", ["stellar", "contract", "build", "--manifest-path", contract, *package,
                                          "--optimize=false", "--out-dir", fresh], root)
            built = Path(fresh) / wasm.name
            require(built.is_file() and wasm.is_file() and digest(built) == digest(wasm),
                    f"configured Wasm does not match the fresh build: {wasm}")

        def discover():
            entries = inventory(wasm)
            report["wasm_sha256"] = digest(wasm)
            names = {entry["name"] for entry in entries}
            report["endpoints"] = sorted(names)
            covered = {endpoint for p in m["properties"] for endpoint in p["endpoints"]}
            report["unmapped_endpoints"] = sorted(names - covered)
            report["invariants"] = {
                p["id"]: {"unclassified_endpoints": sorted(names - p["preservation"].keys())}
                for p in m["properties"] if p["kind"] == "invariant"
            }
            require(covered <= names, f"manifest names missing from Wasm interface: {sorted(covered - names)}")
            require(not require_coverage or not report["unmapped_endpoints"],
                    f"unmapped Wasm endpoints: {report['unmapped_endpoints']}")
            incomplete = {key: inv["unclassified_endpoints"] for key, inv in report["invariants"].items()
                          if inv["unclassified_endpoints"]}
            require(not require_coverage or not incomplete, f"unclassified invariant endpoints: {incomplete}")

        stages.check("inventory", discover)
        with tempfile.TemporaryDirectory(prefix="srbl-") as scratch:
            tmp = Path(scratch)
            trace = tmp / "wasm-trace.json"
            test_env = {**os.environ, "SRBL_WASM_TRACE": str(trace)} if m.get("wasm_trace") else None
            stages.command("wasm-test", ["cargo", "test", "--manifest-path", contract, *package, "--features",
                                         "wasm-regression", "--test", m["wasm_test"]], root, env=test_env)

            def record_trace():
                require(trace.is_file(), "Wasm test did not write SRBL_WASM_TRACE")
                calls = json.loads(trace.read_text())
                require(isinstance(calls, list) and calls, "Wasm test trace must be a nonempty call array")
                for call in calls:
                    shape(call, ("endpoint", "args", "result"), "Wasm test trace call")
                    require(call["endpoint"] in report["endpoints"] and isinstance(call["args"], list),
                            "Wasm test trace call needs an ABI endpoint and arguments array")
                artifact = output / trace.name
                write_json(artifact, calls)
                report["wasm_trace"] = {"path": artifact.name, "sha256": digest(artifact),
                                        "calls": len(calls), "kind": "test_observations"}

            if m.get("wasm_trace"):
                stages.check("wasm-trace", record_trace)
            for name, argv in extract_commands(m, tmp):
                stages.command(name, argv, audit.parent)

            def link_inventory():
                functions = linked_inventory(tmp, m["module"])
                report["endpoint_source_candidates"] = endpoint_sources(report["endpoints"], functions)
                write_json(output / "rust-inventory.json", functions)

            stages.check("source-inventory", link_inventory)

            def compare():
                actual = tmp / m["module"]
                expected = lean / m["module"]
                files = sorted(f.name for f in actual.glob("*.lean") if not f.stem.endswith("_Template"))
                require({"Types.lean", "Funs.lean"} <= set(files), "Aeneas output is incomplete")
                for name in files:
                    old = normalized((expected / name).read_text())
                    new = normalized((actual / name).read_text())
                    if old != new:
                        diff = output / "extraction.diff"
                        diff.write_text("".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                                                                     fromfile=name, tofile=f"regenerated/{name}")))
                        raise CheckError(f"generated Lean drift; see {diff}")
                    generated[name] = hashlib.sha256(new.encode()).hexdigest()
                for template in actual.glob("*_Template.lean"):
                    require((expected / template.name.replace("_Template", "")).is_file(),
                            f"missing external model for {template.name}")

            try:
                stages.check("compare", compare)
            finally:
                report["generated_sha256"] = generated
                if provenance:
                    from .provenance import write_provenance
                    write_provenance(output, root, m, report, tmp)
            stages.command("lake-build", ["lake", "build", m["module"]], lean)
            report["lean_inputs_sha256"] = lean_inputs(lean)
            report["proof_sha256"] = digest(proof)
            scratch_proof = tmp / PROOF_FILE
            declarations = proof_declarations(m)
            assertions = theorem_commands(declarations, expected_statements is not None)
            assertions += reference_commands(declarations, m["module"])
            scratch_proof.write_text(proof.read_text() + "\n\n" + assertions + "\n")
            # Keep the scratch module name stable for private constants in locked theorem types.
            stages.command("lean-imports", ["lake", "setup-file", scratch_proof], lean)
            stages.command("lean-proof", ["lake", "env", "lean", "--root", tmp, scratch_proof], lean)
            if expected_statements is not None:
                def check_statements():
                    report["theorem_type_sha256"] = compare_statements(
                        output / "lean-proof.log", declarations, expected_statements)

                stages.check("statement-lock", check_statements)
        emit_evidence(output, root, m, report, declarations, review)
        for p in report["properties"]:
            p["status"] = "lean_checked"
        report["status"] = "passed"
    except (OSError, ValueError, KeyError, TypeError, CheckError) as e:
        report["error"] = str(e)
    finally:
        write_json(output / "report.json", report)
        lines = ["# srbl verification", "", f"Result: **{report['status']}**", ""]
        if report["status"] == "passed":
            lines += ["[Source proof evidence and review](evidence.json)", ""]
        if report.get("error"):
            lines += [report["error"], ""]
        lines += ["## Properties", ""]
        for p in report["properties"]:
            lines.append(f"- {p['id']} ({p['status']}): {p['statement']}")
            if p["kind"] == "invariant":
                lines.append(f"  - Initialization: `{p['initialization']}`")
                lines.extend(f"  - `{endpoint}` preserves it: `{name}`" for endpoint, name in p["preservation"].items())
                missing = report.get("invariants", {}).get(p["id"], {}).get("unclassified_endpoints", [])
                if missing:
                    lines.append("  - Unclassified endpoints: " + ", ".join(missing))
            else:
                lines.append(f"  - Theorem: `{p['theorem']}`")
        if report.get("unmapped_endpoints"):
            lines += ["", "Unmapped endpoints: " + ", ".join(report["unmapped_endpoints"])]
        if "wasm_trace" in report:
            lines += ["", f"[Wasm regression observations]({report['wasm_trace']['path']}) "
                      f"({report['wasm_trace']['calls']} calls)"]
        lines += ["", "## Assumptions", "", *(f"- {a}" for a in m["assumptions"]), ""]
        (output / "report.md").write_text("\n".join(lines))
    return report
