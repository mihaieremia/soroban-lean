"""Cross-contract verification, source snapshots and bounded replay."""

import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from .execution import (
    CheckError, Stages, binaries, commit_info, digest, doctor, lean_inputs, require, run, write_json,
)
from .extraction import call_graph, inventory, link_sources
from .lean import compare_statements, read_statement_lock, suite_theorem_source
from .manifest import IDENT, project_path, shape, string, string_list, suite_manifest


def workspace_files(root, excluded):
    root, excluded = root.resolve(), excluded.resolve()
    repo = Path(run(["git", "rev-parse", "--show-toplevel"], root).strip()).resolve()
    require(root == repo, "suite regeneration requires a Git workspace root")
    files = run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], root)
    for name in sorted(set(files.split("\0")) - {""}):
        source = project_path(root, name)
        if source.is_relative_to(excluded):
            continue
        if not source.exists():
            continue  # Preserve working tree deletions.
        require(source.is_file() and not (root / name).is_symlink(),
                f"snapshot expects a regular file: {name}")
        yield name, source


def snapshot_workspace(root, destination, excluded):
    fingerprint = {}
    for name, source in workspace_files(root, excluded):
        target = destination / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, target)
        fingerprint[name] = digest(target)
    return fingerprint


def compare_suite_extraction(extraction, manifest, root, lean, out, stage, *, composition=None):
    versions = doctor(lean)
    for tool in ("charon", "aeneas"):
        require(versions[tool]["ok"], f"suite requires pinned {tool}; run srbl doctor")
    charon, aeneas = (Path(shutil.which(exe) or exe).resolve() for exe in binaries())
    require(charon.parent == aeneas.parent, "suite driver requires bundled Charon and Aeneas in one directory")
    driver = project_path(manifest.resolve().parent, extraction["driver"])
    env = {**os.environ, "AENEAS_HOME": str(aeneas.parent)}
    for key in ("ALLOW_DRIFT", "AENEAS_LEAN_DEST", "KEEP_TEMPLATES", "CARGO_TARGET_DIR"):
        env.pop(key, None)
    evidence = {}
    with tempfile.TemporaryDirectory(prefix="srbl-extract-suite-") as directory:
        scratch = Path(directory)
        paths = extraction["generated"]
        originals = {name: project_path(root, name).read_bytes() for name in paths}
        snapshot = snapshot_workspace(root, scratch, out)
        # A driver must generate every output, even when it exits successfully.
        for name in paths:
            require(snapshot.get(name) == hashlib.sha256(originals[name]).hexdigest(),
                    f"generated file was excluded or changed while taking the source snapshot: {name}")
            (scratch / name).unlink()
        for spec in extraction.get("inventories", {}).values():
            project_path(scratch, spec["llbc"]).unlink(missing_ok=True)

        def compare(log):
            for name in paths:
                rebuilt = scratch / name
                require(rebuilt.is_file(), f"driver did not regenerate {name}; see {log}")
                before, after = originals[name], rebuilt.read_bytes()
                if before != after:
                    diff = out / "extraction.diff"
                    diff.write_bytes(b"".join(difflib.diff_bytes(
                        difflib.unified_diff, before.splitlines(True), after.splitlines(True),
                        fromfile=name.encode(), tofile=f"regenerated/{name}".encode(),
                    )))
                    raise CheckError(f"generated Lean drift in {name}; see {diff}")
            if "inventories" in extraction:
                evidence.update(suite_source_evidence(extraction, scratch, out, composition))
            elif composition:
                raise CheckError("composition requires an extraction inventory")

        stage("regenerate-lean", ["bash", driver], scratch, check=compare, env=env)
    return snapshot, {
        "driver_sha256": digest(driver), "toolchain": {k: versions[k] for k in ("charon", "aeneas")},
        "generated_sha256": {name: hashlib.sha256(content).hexdigest() for name, content in originals.items()},
        **evidence,
    }


def suite_source_evidence(extraction, scratch, out, composition=None):
    inventories = {}
    for name, spec in extraction["inventories"].items():
        llbc = project_path(scratch, spec["llbc"])
        require(llbc.is_file(), f"driver did not regenerate {spec['llbc']}")
        inventories[name] = link_sources(llbc, project_path(scratch, spec["funs"]), full_span=bool(composition))
        write_json(out / f"rust-inventory-{name}.json", inventories[name])
    evidence = {}
    for endpoint, spec in extraction["roots"].items():
        functions = inventories[spec["inventory"]]
        candidates = [f for f in functions if f["path"] == spec["rust"] and f["body_available"]]
        require(len(candidates) == 1 and candidates[0]["lean_candidates"],
                f"expected one translated Rust root for {endpoint}: {spec['rust']}")
        fn = candidates[0]
        graph = call_graph(functions, [fn])
        artifact = f"static-calls-{endpoint}.json"
        write_json(out / artifact, graph)
        evidence[endpoint] = {
            "kind": "modeled_root",
            "rust": fn["path"],
            "lean": fn["lean_candidates"],
            "artifact": artifact,
            "opaque_functions": len(graph["body_unavailable"]),
            "unresolved_calls": graph["unresolved_calls"],
        }
    result = {"endpoint_sources": evidence}
    if composition:
        result["links"] = composition_links(composition, scratch, inventories)
    return result


def composition_links(manifest, scratch, generated):
    """Match one static Rust boundary and two decision functions by full source span."""
    spec = manifest["composition"]
    shape(spec, ("caller", "callee", "initial", "boundary", "obligations"), "composition")
    roles = ("caller", "callee")
    roots = manifest["extraction"].get("roots", {})
    require(all(string(spec[r]) and spec[r] in roots for r in roles)
            and spec["caller"].split(".")[0] != spec["callee"].split(".")[0],
            "composition requires two distinct contract roots")
    obligations = spec["obligations"]
    shape(obligations, ("initialization", "success", "failure", "rollback"), "composition obligations")
    require(all(string(x) for x in obligations.values()) and len(set(obligations.values())) == 4
            and any({spec[r] for r in roles} <= set(prop["endpoints"])
                    and set(obligations.values()) <= {p["theorem"] for p in prop["proofs"]}
                    for prop in manifest["properties"].values()),
            "register four distinct obligations for the same pair of endpoints")
    inventories = {roots[spec[r]]["inventory"] for r in roles}
    require(len(inventories) == 1, "composition needs one shared extraction")
    key = inventories.pop()
    paths = manifest["extraction"]["inventories"][key]
    funs = project_path(scratch, paths["funs"])
    lean = project_path(scratch, manifest["lean"])
    require(funs.is_relative_to(lean), "generated functions must be inside the Lean project")
    module = ".".join(funs.relative_to(lean).with_suffix("").parts)
    require(IDENT.fullmatch(module), "invalid generated module")
    functions = generated[key]
    symbols = {}
    selected = {}
    rust = {role: roots[spec[role]]["rust"] for role in roles}
    rust.update(initial=spec["initial"], boundary=spec["boundary"])
    for role, name in rust.items():
        matches = [f for f in functions if f["path"] == name and f["local"] and f["body_available"]]
        require(len(matches) == 1 and len(matches[0]["lean_candidates"]) == 1,
                f"expected one translated {role} at a unique span")
        selected[role] = matches[0]
        symbols[role] = matches[0]["lean_candidates"][0]
    require(len(set(symbols.values())) == 4 and all(IDENT.fullmatch(n) for n in symbols.values()),
            "composition needs four distinct Lean definitions")
    require(all(selected[r]["id"] in selected["boundary"]["calls"] for r in roles),
            "shared boundary must call both Rust roots directly")
    graph = call_graph(functions, [selected["initial"], selected["boundary"]])
    opaque = [f["path"] for f in graph["reachable_static_functions"] if not f["body_available"]]
    require(not graph["missing_function_ids"] and not graph["unresolved_calls"]
            and set(opaque) <= {"core::num::checked_add"}, "unsupported call in shared boundary")
    return dict(**spec, module=module, rust=rust, symbols=symbols, external_bindings=opaque)


def composition_checks(links):
    """Check direct references in imported, axiom-audited and type-pinned declarations."""
    symbols = links["symbols"]
    lines = ["run_cmd do", "  let env ← Lean.getEnv"]
    for role, symbol in symbols.items():
        var = "boundary" if role == "boundary" else "_"
        lines += [f"  let some (.defnInfo {var}) := env.find? `{symbol} | throwError \"missing {role}\"",
                  f"  let some idx := env.getModuleIdxFor? `{symbol} | throwError \"missing module\"",
                  f"  unless env.header.moduleNames[idx.toNat]! == `{links['module']} do",
                  f'    throwError "wrong module for {role}"']
    for role in ("caller", "callee"):
        lines += [f"  unless boundary.value.getUsedConstants.contains `{symbols[role]} do",
                  f'    throwError "shared boundary omits {role}"']
    required = {"initialization": ("initial",), "success": ("boundary", "caller", "callee"),
                "failure": ("boundary", "callee"), "rollback": ("boundary", "caller", "callee")}
    for branch, roles in required.items():
        theorem = links["obligations"][branch]
        lines.append(f'  let some (.thmInfo th) := env.find? `{theorem} | throwError "missing {branch}"')
        for role in roles:
            lines += [f"  unless th.type.getUsedConstants.contains `{symbols[role]} do",
                      f'    throwError "{branch} omits {role}"']
    return "\n".join(lines) + "\n"


def check_workspace_snapshot(root, out, snapshot):
    current = {name: digest(file) for name, file in workspace_files(root, out)}
    changed = sorted(name for name in snapshot.keys() | current.keys()
                     if snapshot.get(name) != current.get(name))
    require(not changed, f"suite workspace changed during verification: {', '.join(changed[:8])}")


def run_suite(manifest, workspace, output):
    root, out = workspace.resolve(), output.resolve()
    m = suite_manifest(manifest, root)
    lean = project_path(root, m["lean"])
    out.mkdir(parents=True, exist_ok=False)
    report = {
        "version": 1, "kind": "cross_contract_checks", "status": "failed",
        "source": commit_info(root), "manifest_sha256": digest(manifest), "stages": [],
        "extraction_regeneration": "not_run", "assumptions": m["assumptions"],
        "contracts": {}, "regressions": {},
        "properties": {name: {**prop, "status": "unchecked"} for name, prop in m["properties"].items()},
    }

    stages = Stages(report, out, "srbl suite", timeout=600)
    try:
        modules, names, proof_source = suite_theorem_source(m, "statement_lock" in m)
        expected = (read_statement_lock(project_path(manifest.resolve().parent, m["statement_lock"]), names)
                    if "statement_lock" in m else None)
        linked = "composition" in m
        require(not linked or ("extraction" in m and expected is not None),
                "composition requires regenerated extraction and a statement lock")
        if "standins" in m:
            checker = project_path(root, m["standins"])
            stages.command("check-standins", [sys.executable, checker], root)
        if "extraction" in m:
            report["extraction_regeneration"] = "failed"
            snapshot, report["extraction"] = compare_suite_extraction(
                m["extraction"], manifest, root, lean, out, stages.command, composition=m if linked else None)
            if linked:
                links = report["extraction"]["links"]
                proof_source += composition_checks(links)
                report["extraction"]["source_sha256"] = snapshot
            report["extraction_regeneration"] = "passed"
        env = os.environ.copy()
        fixture_dir = out / "wasm"
        fixture_dir.mkdir()
        endpoints = set()
        locked = ["--locked"] if "compiled_replay" in m or linked else []
        for name, spec in m["contracts"].items():
            # A private output directory prevents a successful build from
            # accidentally reusing a stale file from another package.
            dest = fixture_dir / name
            dest.mkdir()
            artifact = dest / spec["artifact"]

            def built(_log):
                require(artifact.is_file(), f"Wasm build did not produce {artifact.name}")
                public = sorted(item["name"] for item in inventory(artifact))
                report["contracts"][name] = {
                    "path": str(artifact.relative_to(out)), "sha256": digest(artifact), "endpoints": public,
                }
                endpoints.update(f"{name}.{endpoint}" for endpoint in public)

            stages.command(f"build-{name}", ["stellar", "contract", "build", "--package", spec["package"],
                                             *locked, "--optimize=false", "--out-dir", dest], root, check=built)
            env[f"{name.upper()}_WASM_PATH"] = str(artifact)

        mapped = {ep for prop in m["properties"].values() for ep in prop["endpoints"]}
        require(mapped <= endpoints, f"suite endpoints missing from ABI: {sorted(mapped - endpoints)}")
        observations = {}
        for name, test in m["regressions"].items():
            trace = out / f"observations-{name}.json"
            env["SRBL_SUITE_TRACE"] = str(trace)
            case = test["case"]

            def ran(log):
                require(re.search(rf"^test {re.escape(case)} \.\.\. ok$", log.read_text(), re.MULTILINE),
                        f"expected exact test did not pass: {case}")
                report["regressions"][name] = {**test, "status": "passed"}

            stages.command(f"test-{name}", ["cargo", "test", *locked, "--package", test["package"], "--test", test["target"],
                                            "--", "--exact", case], root, check=ran, env=env)
            if trace.exists():
                events = json.loads(trace.read_text())
                require(isinstance(events, list) and events, "empty suite observations")
                for event in events:
                    require(isinstance(event, dict) and event.get("caller") in endpoints
                            and event.get("callee") in endpoints, "unidentified caller or callee")
                observations[name] = dict(calls=events, sha256=digest(trace), path=trace.name)
        if linked:
            require(any(event["caller"] == links["caller"] and event["callee"] == links["callee"]
                        for obs in observations.values() for event in obs["calls"]),
                    "missing observation of the declared caller and callee")
        stages.command("lake-build", ["lake", "build", *modules], lean)
        report["lean_inputs_sha256"] = lean_inputs(lean)
        with tempfile.TemporaryDirectory(prefix="srbl-suite-") as scratch:
            check = Path(scratch) / "SrblSuite.lean"
            check.write_text(proof_source)

            def check_statements(log):
                if expected is not None:
                    report["theorem_type_sha256"] = compare_statements(log, names, expected)

            stages.command("lean-imports", ["lake", "setup-file", check], lean)
            stages.command("lean-theorems", ["lake", "env", "lean", "--root", scratch, check], lean,
                           check=check_statements)
        if "compiled_replay" in m:
            compiled = m["compiled_replay"]
            artifact = report["contracts"][compiled["contract"]]
            require(artifact["sha256"] == compiled["wasm_sha256"], "compiled replay Wasm hash mismatch")
            replay_out = out / "compiled-replay"
            driver = project_path(manifest.resolve().parent, compiled["driver"])

            def checked_replay(_log):
                replay = json.loads((replay_out / "report.json").read_text())
                require(isinstance(replay, dict) and replay.get("status") == "bounded_checks_passed",
                        "missing successful bounded compiled replay evidence")
                for key in compiled.keys() - {"driver", "contract"}:
                    require(replay.get(key) == compiled[key], f"compiled replay {key} mismatch")
                for key in ("theorems", "trusted_components", "open_obligations"):
                    require(string_list(replay.get(key)) and replay[key], f"compiled replay is missing {key}")
                report["compiled_replay"] = {**replay, "report": "compiled-replay/report.json"}

            stages.command("compiled-replay", ["bash", driver, out / artifact["path"], replay_out],
                           root, check=checked_replay)
        if "extraction" in m:
            stages.check("source-consistency", lambda: check_workspace_snapshot(root, out, snapshot))
        for prop in report["properties"].values():
            prop["status"] = "checks_passed"
        system = {"format": "srbl-composition-v1", "assumptions": report["assumptions"],
                  "contracts": report["contracts"], "sampled_regressions": report["regressions"],
                  "observations": observations, "checked_model_claims": report["properties"],
                  "statement_types": report.get("theorem_type_sha256"), "composed_source": "open",
                  "missing": [*(f"root correspondence/{name}" for name in report["contracts"]),
                              "shared host state", "atomic commit and rollback correspondence"]}
        if linked:
            system["source_links"] = dict(**report["extraction"]["links"], status="checked",
                                          scope="extracted decision functions and shared Rust transition",
                                          review="required")
        write_json(out / "composition.json", system)
        report["status"] = "checks_passed"
    except (OSError, ValueError, CheckError, subprocess.TimeoutExpired) as e:
        report["error"] = str(e)
    finally:
        write_json(out / "report.json", report)
        lines = ["# srbl cross-contract checks", "", f"Result: **{report['status']}**", "",
                 f"Extraction regeneration: **{report['extraction_regeneration']}**", ""]
        if report.get("error"):
            lines += [report["error"], ""]
        if report["status"] == "checks_passed":
            lines += ["[Model claims and separate Wasm observations](composition.json)",
                      "Composed source correspondence remains open.", ""]
        if replay := report.get("compiled_replay"):
            lines += ["## Bounded compiled replay", "",
                      f"Talos matched {replay['talos_cases']} fixtures. The pinned Rust host boundary matched "
                      f"{replay['production_host_cases']} fixtures.", "",
                      f"[Compiled replay evidence]({replay['report']})", ""]
        for name, prop in report["properties"].items():
            lines += [f"## {name}", "", prop["statement"], "", f"Status: {prop['status']}", "",
                      *(f"- Lean: `{p['theorem']}`" for p in prop["proofs"]),
                      *(f"- Wasm regression: [`{test}`](test-{test}.log)" for test in prop["regressions"]), ""]
        sources = report.get("extraction", {}).get("endpoint_sources", {})
        if sources:
            lines += ["## Extracted call paths", ""]
            for endpoint, entry in sources.items():
                lines.append(f"- [`{endpoint}`]({entry['artifact']}) starts at the modeled Rust root "
                             f"`{entry['rust']}`.")
            lines.append("")
        lines += ["## Assumptions", "", *(f"- {line}" for line in m["assumptions"]), ""]
        (out / "report.md").write_text("\n".join(lines))
    return {"status": report["status"], "report": str(out / "report.json"),
            **({"error": report["error"]} if "error" in report else {})}
