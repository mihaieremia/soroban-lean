"""Stellar contract verification with Charon, Aeneas, and Lean."""

import argparse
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


MANIFEST = "srbl.json"
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
PATHS = ("contract", "audit", "lean", "proof", "wasm")
AENEAS = "nightly-2026.11.12-0d21a9e"
CHARON = "454586e9b770231e66d2062993e632dfc06463e2"
AENEAS_RELEASE = f"https://github.com/AeneasVerif/aeneas/releases/tag/{AENEAS}"
STATEMENT_FORMAT = "lean-expr-repr-v1"
# Lean qualifies private names with the module name. Keep a single scratch
# module identity across verification, statement review, and proof repair.
PROOF_FILE = "SrblProof.lean"


class CheckError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise CheckError(message)


def shape(obj, fields, label):
    require(isinstance(obj, dict) and obj.keys() == set(fields),
            f"{label} must contain exactly: {', '.join(fields)}")


def string(value):
    return isinstance(value, str) and bool(value.strip())


def string_list(value):
    return isinstance(value, list) and all(map(string, value))


def project_path(root, value):
    require(string(value) and not Path(value).is_absolute(), "expected a relative project path")
    path = (root / value).resolve()
    require(path.is_relative_to(root), f"path escapes the project: {value}")
    return path


def proof_names(prop):
    if "preservation" in prop:
        return [prop["initialization"], *prop["preservation"].values()]
    return [prop["theorem"]]


def load(path):
    path = path.resolve()
    m = json.loads(path.read_text())
    fields = ("version", *PATHS, "module", "lean_modules", "wasm_test", "assumptions", "properties")
    optional = tuple(key for key in ("package", "wasm_trace", "statement_lock") if isinstance(m, dict) and key in m)
    shape(m, (*fields, *optional), "manifest")
    require(type(m["version"]) is int and m["version"] == 1, "unsupported manifest version")
    for key in PATHS:
        project_path(path.parent, m[key])
    if "statement_lock" in m:
        project_path(path.parent, m["statement_lock"])
    require(Path(m["audit"]).name == "Cargo.toml", "audit must name a Cargo.toml")
    if "package" in m:
        require(string(m["package"]) and re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_-]*", m["package"]),
                "invalid Cargo package name")
    require(isinstance(m.get("wasm_trace", False), bool), "wasm_trace must be a boolean")
    for key in ("module", "wasm_test"):
        require(string(m[key]) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_-]*", m[key]), f"invalid {key}")
    require("-" not in m["module"], "invalid Lean module name")
    require(isinstance(m["lean_modules"], bool), "lean_modules must be a boolean")
    require(string_list(m["assumptions"]) and m["assumptions"], "declare the verification assumptions")
    require(isinstance(m["properties"], list), "properties must be a list")
    ids = set()
    for p in m["properties"]:
        shape(p, ("id", "kind", "statement", "endpoints", "initialization", "preservation")
              if isinstance(p, dict) and p.get("kind") == "invariant"
              else ("id", "kind", "statement", "endpoints", "theorem"), "property")
        require(string(p["id"]) and p["id"] not in ids, "property ids must be unique and nonempty")
        ids.add(p["id"])
        require(p["kind"] in ("rule", "invariant"), f"invalid kind for {p['id']}")
        require(string(p["statement"]), f"missing statement for {p['id']}")
        require(string_list(p["endpoints"]) and p["endpoints"], f"missing endpoints for {p['id']}")
        require(len(set(p["endpoints"])) == len(p["endpoints"]), f"duplicate endpoints for {p['id']}")
        if p["kind"] == "invariant":
            require(isinstance(p["preservation"], dict) and p["preservation"].keys() == set(p["endpoints"]),
                    f"invariant {p['id']} needs a preservation theorem for each listed endpoint")
        require(all(string(name) and IDENT.fullmatch(name) for name in proof_names(p)),
                f"invalid theorem for {p['id']}")
    return path.parent, m


def run(args, cwd, log=None, env=None, timeout=None):
    args = list(map(str, args))
    if log is None:
        p = subprocess.run(args, cwd=cwd, text=True, capture_output=True, timeout=timeout)
        if p.returncode:
            raise CheckError(f"{args[0]} exited {p.returncode}: {p.stderr.strip()}")
        return p.stdout
    with log.open("w") as stream:
        p = subprocess.run(args, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, env=env, timeout=timeout)
    require(p.returncode == 0, f"{Path(args[0]).name} exited {p.returncode}. See {log}")


def binaries():
    directory = os.environ.get("AENEAS_HOME")
    return tuple(str(Path(directory).expanduser().resolve() / b) if directory else b
                 for b in ("charon", "aeneas"))


def doctor(cwd=None):
    charon, aeneas = binaries()
    probes = {"cargo": ["cargo", "--version"], "stellar": ["stellar", "--version"],
              "lake": ["lake", "--version"], "charon": [charon, "version"],
              "aeneas": [aeneas, "-version"]}
    result = {}
    for tool, cmd in probes.items():
        try:
            version = run(cmd, cwd or Path.cwd()).strip()
            expected = {"aeneas": AENEAS, "charon": CHARON}.get(tool)
            result[tool] = {"ok": expected is None or expected in version, "version": version}
            if expected:
                result[tool]["expected"] = expected
        except (OSError, CheckError) as e:
            result[tool] = {"ok": False, "error": str(e)}
        if tool in ("charon", "aeneas"):
            result[tool]["release"] = AENEAS_RELEASE
    return result


def provider_availability():
    return {
        "claude": {"executable": shutil.which("claude")},
        "codex": {"executable": shutil.which("codex")},
        "agy": {"executable": shutil.which("agy")},
        "grok": {"credential_configured": bool(os.environ.get("XAI_API_KEY"))},
        "grok-cli": {"executable": shutil.which("grok")},
    }


def inventory(wasm):
    raw = run(["stellar", "contract", "info", "interface", "--wasm", wasm, "--output", "json"], wasm.parent)
    return [e["function_v0"] for e in json.loads(raw) if "function_v0" in e]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lean_inputs(lean):
    """Fingerprint project Lean sources and configuration apart from the Lake cache."""
    retained = {}
    configs = {"lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"}
    for folder, dirs, names in os.walk(lean):
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d not in {"generated", "target"})
        for name in sorted(names):
            if name in configs or (name.endswith(".lean") and not name.endswith("_Template.lean")):
                path = Path(folder) / name
                retained[path.relative_to(lean).as_posix()] = digest(path)
    return retained


def normalized(text):
    # Charon emits absolute source paths for SDK dependency declarations.
    return re.sub(r"(Source: ')[^'\n]*/aeneas-bridge/", r"\1<aeneas-bridge>/", text)


def commit_info(root):
    try:
        return {"commit": run(["git", "rev-parse", "HEAD"], root).strip(),
                "dirty": bool(run(["git", "status", "--porcelain"], root).strip())}
    except (OSError, CheckError):
        return None


def extract_commands(m, out):
    charon, aeneas = binaries()
    llbc = out / "contract.llbc"
    return [
        ("charon", [charon, "cargo", "--preset=aeneas", "--dest-file", llbc]),
        ("aeneas", [aeneas, "-backend", "lean", "-use-lean-modules",
                    str(m["lean_modules"]).lower(), "-dest", out, "-subdir",
                    m["module"], "-split-files", llbc]),
    ]


def source_inventory(llbc):
    """Summarize statically resolved direct calls in the pinned Charon format."""
    data = json.loads(llbc.read_text())["translated"]
    files = {f["id"]: f["name"].get("Local") for f in data["files"] if f}
    functions = {}
    for fun in filter(None, data["fun_decls"]):
        meta = fun["item_meta"]
        names = [name["Ident"][0] for name in meta["name"] if "Ident" in name]
        if not names:
            continue
        span = meta["span"].get("Untagged", {}).get("data", {})
        functions[fun["def_id"]] = {
            "id": fun["def_id"], "name": names[-1], "path": "::".join(names),
            "file": files.get(span.get("file_id")), "line": span.get("beg", {}).get("line"),
            "local": meta["is_local"], "public": meta["attr_info"]["public"],
            "body_available": isinstance(fun["body"], dict) and "Structured" in fun["body"],
            "calls": [], "unresolved_calls": 0,
        }
        if not functions[fun["def_id"]]["body_available"]:
            continue
        pending = [fun["body"]]
        while pending:
            node = pending.pop()
            if isinstance(node, dict):
                if "Call" in node:
                    target = node["Call"]["call"]["func"].get("Regular", {}).get("kind", {}).get("Fun")
                    if isinstance(target, int):
                        functions[fun["def_id"]]["calls"].append(target)
                    else:
                        functions[fun["def_id"]]["unresolved_calls"] += 1
                pending.extend(node.values())
            elif isinstance(node, list):
                pending.extend(node)
        functions[fun["def_id"]]["calls"] = sorted(set(functions[fun["def_id"]]["calls"]))
    return list(functions.values())


def lean_source_map(funs):
    """Read source spans from definitions emitted by the pinned Aeneas backend."""
    namespace = None
    span = None
    continued_def = False
    result = {}
    for line in funs.read_text().splitlines():
        ns = re.fullmatch(r"namespace ([\w.]+)", line)
        if ns:
            namespace = ns[1]
        source = re.match(r"    Source: '([^']+)', lines (\d+):", line)
        if source:
            span = (source[1], int(source[2]))
        if line == "def":
            continued_def = True
            continue
        definition = re.match(r"\s+([\w.]+)", line) if continued_def else re.match(r"def\s+([\w.]+)", line)
        if definition and span:
            name = definition[1]
            result.setdefault(span, []).append(f"{namespace}.{name}" if namespace else name)
        if continued_def or line.startswith("def"):
            span = None
        continued_def = False
    return result


def linked_inventory(directory, module):
    return link_sources(directory / "contract.llbc", directory / module / "Funs.lean")


def link_sources(llbc, lean_file):
    functions = source_inventory(llbc)
    spans = lean_source_map(lean_file)
    for fun in functions:
        fun["lean_candidates"] = spans.get((fun["file"], fun["line"]), [])
    return functions


def endpoint_sources(endpoints, functions):
    return {
        endpoint: [{"id": fun["id"], "lean": fun["lean_candidates"]}
                   for fun in functions if fun["local"] and fun["public"] and fun["name"] == endpoint]
        for endpoint in sorted(endpoints)
    }


def call_graph(functions, entries):
    by_id = {f["id"]: f for f in functions}
    pending = [entry["id"] for entry in entries]
    visited = set()
    while pending:
        fn = pending.pop()
        if fn in visited:
            continue
        visited.add(fn)
        if fn in by_id:
            pending.extend(by_id[fn]["calls"])
    reachable = [by_id[fn] for fn in sorted(visited & by_id.keys())]
    return {
        "source_candidates": entries,
        "reachable_static_functions": reachable,
        "body_unavailable": [f["id"] for f in reachable if not f.get("body_available", False)],
        "unresolved_calls": sum(f["unresolved_calls"] for f in reachable),
        "missing_function_ids": sorted(visited - by_id.keys()),
    }


def discovered_calls(endpoints, functions):
    """Follow statically resolved calls, retaining opaque and unresolved boundaries."""
    return {endpoint: call_graph(functions, entries)
            for endpoint, entries in endpoint_sources(endpoints, functions).items()}


def extract(manifest, output):
    root, m = load(manifest)
    audit = project_path(root, m["audit"])
    tools = doctor(project_path(root, m["lean"]))
    require(all(tools[name]["ok"] for name in ("charon", "aeneas")), "extraction toolchain check failed; run srbl doctor")
    output.mkdir(parents=True, exist_ok=False)
    for stage, argv in extract_commands(m, output):
        run(argv, audit.parent, output / f"{stage}.log")
    inventory_path = output / "rust-inventory.json"
    inventory_path.write_text(json.dumps(linked_inventory(output, m["module"]), indent=2) + "\n")
    return {"status": "extracted", "directory": str(output / m["module"]), "rust_inventory": str(inventory_path)}


def proof_declarations(manifest):
    return sorted({name for prop in manifest["properties"] for name in proof_names(prop)})


def theorem_commands(names, emit_types):
    commands = []
    for name in names:
        commands.append(f"#audit_local_soroban_theorem {name}")
        if emit_types:
            commands.append(f"#emit_soroban_theorem_type {name}")
        commands.append(f"#check {name}")
    return "\n".join(commands)


def statement_hashes(log, names):
    found = {}
    for line in log.read_text().splitlines():
        match = re.match(r"^(?:.*: info: )?SRBL_THEOREM_TYPE (\{.*\})$", line)
        if match:
            row = json.loads(match[1])
            shape(row, ("name", "type"), "Lean theorem type")
            require(string(row["name"]) and string(row["type"]), "missing Lean theorem name or type")
            require(row["name"] not in found, f"duplicate Lean theorem type: {row['name']}")
            found[row["name"]] = hashlib.sha256(row["type"].encode()).hexdigest()
    require(found.keys() == set(names), "Lean did not emit exactly the expected theorem types")
    return found


def read_statement_lock(path, names):
    lock = json.loads(path.read_text())
    shape(lock, ("format", "sha256"), "statement lock")
    require(lock["format"] == STATEMENT_FORMAT, "unsupported statement lock format")
    require(isinstance(lock["sha256"], dict) and lock["sha256"].keys() == set(names)
            and all(string(value) and re.fullmatch(r"[a-f0-9]{64}", value) for value in lock["sha256"].values()),
            "statement lock must contain one SHA-256 digest per manifest theorem")
    return lock["sha256"]


def reviewed_statements(root, manifest):
    if "statement_lock" not in manifest:
        return None
    return read_statement_lock(project_path(root, manifest["statement_lock"]), proof_declarations(manifest))


def compare_statements(log, names, expected):
    actual = statement_hashes(log, names)
    changed = [name for name in names if actual[name] != expected[name]]
    require(not changed, f"reviewed theorem type changed: {', '.join(changed)}. See {log}")
    return actual


def write_statement_candidate(manifest, output, workspace=None):
    if workspace is None:
        root, m = load(manifest)
        lean = project_path(root, m["lean"])
        proof = project_path(root, m["proof"])
        names = proof_declarations(m)
        modules = [m["module"]]
        source = proof.read_text() + "\n\n" + theorem_commands(names, True)
    else:
        root = workspace.resolve()
        m = suite_manifest(manifest, root)
        lean = project_path(root, m["lean"])
        modules, names, source = suite_theorem_source(m, emit_types=True)
    require(names, "no theorems registered in the manifest")
    output.mkdir(parents=True, exist_ok=False)
    run(["lake", "build", *modules], lean, output / "lake-build.log", timeout=600)
    with tempfile.TemporaryDirectory(prefix="srbl-statements-") as scratch:
        check = Path(scratch) / PROOF_FILE
        check.write_text(source + "\n")
        log = output / "statements.log"
        run(["lake", "setup-file", check], lean, output / "lean-imports.log", timeout=600)
        run(["lake", "env", "lean", "--root", scratch, check], lean, log, timeout=90)
    lock = output / "theorems.lock.json"
    lock.write_text(json.dumps({"format": STATEMENT_FORMAT, "sha256": statement_hashes(log, names)}, indent=2) + "\n")
    return {"status": "review_required", "lock": str(lock), "log": str(log)}


def verify(manifest, output, require_coverage=False):
    root, m = load(manifest)
    source = commit_info(root)
    output.mkdir(parents=True, exist_ok=True)
    report = {"version": 1, "status": "failed", "source": source,
              "manifest_sha256": digest(manifest), "stages": [], "assumptions": m["assumptions"],
              "properties": [{**p, "status": "unchecked"} for p in m["properties"]]}
    contract, audit, lean, proof, wasm = (project_path(root, m[k]) for k in PATHS)
    package = ["--package", m["package"]] if "package" in m else []
    generated = {}

    def stage(name, work):
        print(f"srbl: {name}", file=sys.stderr, flush=True)
        item = {"name": name, "status": "failed"}
        report["stages"].append(item)
        work()
        item["status"] = "passed"

    def command(name, argv, cwd, env=None):
        stage(name, lambda: run(argv, cwd, output / f"{name}.log", env=env))

    try:
        require(m["properties"], "no properties registered; add a Lean theorem and its endpoint mapping")
        expected_statements = reviewed_statements(root, m)
        report["tools"] = doctor(lean)
        require(all(t["ok"] for t in report["tools"].values()), "toolchain check failed; run srbl doctor")
        command("native", ["cargo", "test", "--manifest-path", contract, *package, "--lib"], root)
        with tempfile.TemporaryDirectory(prefix="srbl-wasm-") as fresh:
            command("wasm-build", ["stellar", "contract", "build", "--manifest-path", contract, *package,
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

        stage("inventory", discover)
        with tempfile.TemporaryDirectory(prefix="srbl-") as scratch:
            tmp = Path(scratch)
            trace = tmp / "wasm-trace.json"
            test_env = {**os.environ, "SRBL_WASM_TRACE": str(trace)} if m.get("wasm_trace") else None
            command("wasm-test", ["cargo", "test", "--manifest-path", contract, *package, "--features",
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
                artifact.write_text(json.dumps(calls, indent=2) + "\n")
                report["wasm_trace"] = {"path": artifact.name, "sha256": digest(artifact),
                                        "calls": len(calls), "kind": "test_observations"}

            if m.get("wasm_trace"):
                stage("wasm-trace", record_trace)
            for name, argv in extract_commands(m, tmp):
                command(name, argv, audit.parent)

            def link_inventory():
                functions = linked_inventory(tmp, m["module"])
                report["endpoint_source_candidates"] = endpoint_sources(report["endpoints"], functions)
                (output / "rust-inventory.json").write_text(json.dumps(functions, indent=2) + "\n")

            stage("source-inventory", link_inventory)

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

            stage("compare", compare)
            report["generated_sha256"] = generated
            command("lake-build", ["lake", "build", m["module"]], lean)
            report["lean_inputs_sha256"] = lean_inputs(lean)
            report["proof_sha256"] = digest(proof)
            scratch_proof = tmp / PROOF_FILE
            declarations = proof_declarations(m)
            assertions = theorem_commands(declarations, expected_statements is not None)
            scratch_proof.write_text(proof.read_text() + "\n\n" + assertions + "\n")
            # Keep the scratch module name stable for private constants in locked theorem types.
            command("lean-imports", ["lake", "setup-file", scratch_proof], lean)
            command("lean-proof", ["lake", "env", "lean", "--root", tmp, scratch_proof], lean)
            if expected_statements is not None:
                def check_statements():
                    report["theorem_type_sha256"] = compare_statements(
                        output / "lean-proof.log", declarations, expected_statements)

                stage("statement-lock", check_statements)
        for p in report["properties"]:
            p["status"] = "lean_checked"
        report["status"] = "passed"
    except (OSError, ValueError, KeyError, TypeError, CheckError) as e:
        report["error"] = str(e)
    finally:
        (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        lines = ["# srbl verification", "", f"Result: **{report['status']}**", ""]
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


def suite_manifest(path, root):
    m = json.loads(path.read_text())
    fields = ("version", "lean", "contracts", "regressions", "properties", "assumptions")
    optional = tuple(key for key in ("standins", "extraction", "statement_lock") if isinstance(m, dict) and key in m)
    shape(m, (*fields, *optional), "suite")
    require(type(m["version"]) is int and m["version"] == 1, "unsupported suite version")
    require(project_path(root, m["lean"]).is_dir(), "suite Lean workspace is missing")
    require(string_list(m["assumptions"]) and m["assumptions"], "declare the suite assumptions")
    if "statement_lock" in m:
        project_path(path.resolve().parent, m["statement_lock"])
    if "standins" in m:
        checker = project_path(root, m["standins"])
        require(checker.is_file() and checker.suffix == ".py", "standins must identify a local Python checker")
    if "extraction" in m:
        extraction = m["extraction"]
        base = ("driver", "generated")
        has_inventory = isinstance(extraction, dict) and ("inventories" in extraction or "roots" in extraction)
        shape(extraction, (*base, "inventories", "roots") if has_inventory else base, "suite extraction")
        driver = project_path(path.resolve().parent, extraction["driver"])
        require(driver.is_file() and driver.suffix == ".sh", "extraction driver must be a local shell script")
        generated = extraction["generated"]
        require(string_list(generated) and generated and len(set(generated)) == len(generated),
                "list distinct generated Lean files for the comparison")
        for value in generated:
            path_in_workspace = project_path(root, value)
            require(path_in_workspace.suffix == ".lean" and path_in_workspace.is_file(),
                    f"expected generated Lean file: {value}")
        if has_inventory:
            inventories = extraction["inventories"]
            require(isinstance(inventories, dict) and inventories, "extraction inventories must be a nonempty object")
            for name, spec in inventories.items():
                require(re.fullmatch(r"[a-z][a-z0-9_]*", name), "invalid extraction inventory name")
                shape(spec, ("llbc", "funs"), "extraction inventory")
                llbc = project_path(root, spec["llbc"])
                require(llbc.suffix == ".llbc" and spec["funs"] in generated,
                        "inventory needs an LLBC output and one of the checked Lean files")
            roots = extraction["roots"]
            require(isinstance(roots, dict) and roots, "extraction roots must be a nonempty object")
            for spec in roots.values():
                shape(spec, ("inventory", "rust"), "endpoint extraction root")
                require(string(spec["inventory"]) and spec["inventory"] in inventories and string(spec["rust"]),
                        "endpoint extraction root needs a known inventory and Rust name")

    def labels(mapping, kind):
        require(isinstance(mapping, dict) and mapping, f"suite needs at least one {kind}")
        require(all(re.fullmatch(r"[a-z][a-z0-9_]*", key) for key in mapping), f"invalid {kind} name")

    cargo_name = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_-]*")
    labels(m["contracts"], "contract")
    for item in m["contracts"].values():
        shape(item, ("package", "artifact"), "contract")
        require(string(item["package"]) and cargo_name.fullmatch(item["package"]), "invalid contract package")
        require(string(item["artifact"]) and re.fullmatch(r"[A-Za-z0-9_-]+\.wasm", item["artifact"]),
                "artifact must be a Wasm filename")
    labels(m["regressions"], "regression")
    for item in m["regressions"].values():
        shape(item, ("package", "target", "case"), "regression")
        require(all(string(item[key]) and cargo_name.fullmatch(item[key]) for key in ("package", "target")),
                "invalid regression package or target")
        require(string(item["case"]) and re.fullmatch(r"[A-Za-z0-9_]+(?:::[A-Za-z0-9_]+)*", item["case"]),
                "invalid exact test case")
    labels(m["properties"], "property")
    for prop in m["properties"].values():
        shape(prop, ("statement", "endpoints", "proofs", "regressions"), "property")
        require(string(prop["statement"]), "missing property statement")
        require(string_list(prop["endpoints"]) and prop["endpoints"], "missing property endpoints")
        require(all(IDENT.fullmatch(ep) and ep.count(".") == 1 and ep.split(".")[0] in m["contracts"]
                    for ep in prop["endpoints"]), "expected qualified suite endpoints, e.g. pool.deposit")
        require(string_list(prop["regressions"]) and prop["regressions"] and
                set(prop["regressions"]) <= m["regressions"].keys(), "missing or unknown regression names")
        require(isinstance(prop["proofs"], list) and prop["proofs"], "missing property proof references")
        for proof in prop["proofs"]:
            shape(proof, ("module", "theorem"), "proof")
            require(all(string(proof[key]) and IDENT.fullmatch(proof[key]) for key in proof),
                    "invalid Lean module or theorem")
            source = project_path(root, f'{m["lean"]}/{proof["module"].replace(".", "/")}.lean')
            require(source.is_file(), f"Lean module must be a local source file: {source}")
    roots = m.get("extraction", {}).get("roots", {})
    mapped = {ep for prop in m["properties"].values() for ep in prop["endpoints"]}
    require(roots.keys() <= mapped, "extraction roots must name endpoints registered in the suite")
    return m


def suite_theorem_source(manifest, emit_types):
    obligations = sorted({(p["module"], p["theorem"])
                          for prop in manifest["properties"].values() for p in prop["proofs"]})
    modules = sorted({module for module, _ in obligations})
    names = sorted({name for _, name in obligations})
    lines = [*(f"import {mod}" for mod in modules), "import SorobanLean.ProofAudit"]
    for module, name in obligations:
        lines += [
            f"#audit_soroban_theorem {name}",
            "run_cmd do",
            "  let env ← Lean.getEnv",
            f"  let some idx := env.getModuleIdxFor? `{name}",
            f'    | throwError "expected imported declaration {name}"',
            f"  unless env.header.moduleNames[idx.toNat]! == `{module} do",
            f'    throwError "{name} must be declared in {module}"',
        ]
        if emit_types:
            lines += [
                f"  let some (.thmInfo info) := env.find? `{name}",
                f'    | throwError "expected theorem {name}"',
                f'  let payload := Lean.Json.mkObj [("name", Lean.toJson "{name}"),',
                '    ("type", Lean.toJson (reprStr info.type))]',
                '  Lean.logInfo m!"SRBL_THEOREM_TYPE {payload.compress}"',
            ]
        lines.append(f"#check {name}")
    return modules, names, "\n".join(lines) + "\n"


def workspace_files(root, excluded):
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


def compare_suite_extraction(extraction, manifest, root, lean, out, stage):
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
                evidence.update(suite_source_evidence(extraction, scratch, out))

        stage("regenerate-lean", ["bash", driver], scratch, check=compare, env=env)
    return snapshot, {
        "driver_sha256": digest(driver), "toolchain": {k: versions[k] for k in ("charon", "aeneas")},
        "generated_sha256": {name: hashlib.sha256(content).hexdigest() for name, content in originals.items()},
        **evidence,
    }


def suite_source_evidence(extraction, scratch, out):
    inventories = {}
    for name, spec in extraction["inventories"].items():
        llbc = project_path(scratch, spec["llbc"])
        require(llbc.is_file(), f"driver did not regenerate {spec['llbc']}")
        inventories[name] = link_sources(llbc, project_path(scratch, spec["funs"]))
        (out / f"rust-inventory-{name}.json").write_text(json.dumps(inventories[name], indent=2) + "\n")
    evidence = {}
    for endpoint, spec in extraction["roots"].items():
        functions = inventories[spec["inventory"]]
        candidates = [f for f in functions if f["path"] == spec["rust"] and f["body_available"]]
        require(len(candidates) == 1 and candidates[0]["lean_candidates"],
                f"expected one translated Rust root for {endpoint}: {spec['rust']}")
        fn = candidates[0]
        graph = call_graph(functions, [fn])
        artifact = f"static-calls-{endpoint}.json"
        (out / artifact).write_text(json.dumps(graph, indent=2) + "\n")
        evidence[endpoint] = {
            "kind": "modeled_root",
            "rust": fn["path"],
            "lean": fn["lean_candidates"],
            "artifact": artifact,
            "opaque_functions": len(graph["body_unavailable"]),
            "unresolved_calls": graph["unresolved_calls"],
        }
    return {"endpoint_sources": evidence}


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

    def stage(name, argv, cwd, check=None, env=None):
        print(f"srbl suite: {name}", file=sys.stderr, flush=True)
        status = {"name": name, "status": "failed"}
        report["stages"].append(status)
        log = out / f"{name}.log"
        run(argv, cwd, log, env=env, timeout=600)
        if check:
            check(log)
        status["status"] = "passed"

    try:
        modules, names, proof_source = suite_theorem_source(m, "statement_lock" in m)
        expected = (read_statement_lock(project_path(manifest.resolve().parent, m["statement_lock"]), names)
                    if "statement_lock" in m else None)
        if "standins" in m:
            checker = project_path(root, m["standins"])
            stage("check-standins", [sys.executable, checker], root)
        if "extraction" in m:
            report["extraction_regeneration"] = "failed"
            snapshot, report["extraction"] = compare_suite_extraction(m["extraction"], manifest, root, lean, out, stage)
            report["extraction_regeneration"] = "passed"
        env = os.environ.copy()
        fixture_dir = out / "wasm"
        fixture_dir.mkdir()
        endpoints = set()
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

            stage(f"build-{name}", ["stellar", "contract", "build", "--package", spec["package"],
                                    "--optimize=false", "--out-dir", dest], root, check=built)
            env[f"{name.upper()}_WASM_PATH"] = str(artifact)

        mapped = {ep for prop in m["properties"].values() for ep in prop["endpoints"]}
        require(mapped <= endpoints, f"suite endpoints missing from ABI: {sorted(mapped - endpoints)}")
        for name, test in m["regressions"].items():
            case = test["case"]

            def ran(log):
                require(re.search(rf"^test {re.escape(case)} \.\.\. ok$", log.read_text(), re.MULTILINE),
                        f"expected exact test did not pass: {case}")
                report["regressions"][name] = {**test, "status": "passed"}

            stage(f"test-{name}", ["cargo", "test", "--package", test["package"], "--test", test["target"],
                                   "--", "--exact", case], root, check=ran, env=env)
        stage("lake-build", ["lake", "build", *modules], lean)
        report["lean_inputs_sha256"] = lean_inputs(lean)
        with tempfile.TemporaryDirectory(prefix="srbl-suite-") as scratch:
            check = Path(scratch) / "SrblSuite.lean"
            check.write_text(proof_source)

            def check_statements(log):
                if expected is not None:
                    report["theorem_type_sha256"] = compare_statements(log, names, expected)

            stage("lean-imports", ["lake", "setup-file", check], lean)
            stage("lean-theorems", ["lake", "env", "lean", "--root", scratch, check], lean,
                  check=check_statements)
        if "extraction" in m:
            stage_status = {"name": "source-consistency", "status": "failed"}
            report["stages"].append(stage_status)
            check_workspace_snapshot(root, out, snapshot)
            stage_status["status"] = "passed"
        for prop in report["properties"].values():
            prop["status"] = "checks_passed"
        report["status"] = "checks_passed"
    except (OSError, ValueError, CheckError, subprocess.TimeoutExpired) as e:
        report["error"] = str(e)
    finally:
        (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        lines = ["# srbl cross-contract checks", "", f"Result: **{report['status']}**", "",
                 f"Extraction regeneration: **{report['extraction_regeneration']}**", ""]
        if report.get("error"):
            lines += [report["error"], ""]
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


def scaffold(args, root, manifest):
    library = args.soroban_lean.resolve()
    bridge = library / "aeneas-bridge"
    shim = bridge / "rust/soroban-sdk-aeneas-shim"
    require((shim / "Cargo.toml").is_file() and (library / "SorobanLean/ProofAudit.lean").is_file(),
            "--soroban-lean must point to a Soroban Lean checkout")
    contract, audit, lean, proof, _ = (project_path(root, manifest[k]) for k in PATHS)
    require(audit.parent != contract.parent and audit.name == "Cargo.toml",
            "the audit Cargo.toml must be in a separate directory")
    metadata = json.loads(run(["cargo", "metadata", "--no-deps", "--format-version", "1",
                               "--manifest-path", contract], root))
    members = set(metadata["workspace_members"])
    candidates = []
    for package in metadata["packages"]:
        if package["id"] not in members or (args.package and package["name"] != args.package):
            continue
        for target in package["targets"]:
            if "cdylib" in target["crate_types"]:
                candidates.append((package, target))
    local = [c for c in candidates if Path(c[0]["manifest_path"]).resolve() == contract]
    if not args.package and local:
        candidates = local
    require(len(candidates) == 1, "select exactly one cdylib contract with --contract and --package")
    package, target = candidates[0]
    source = Path(target["src_path"]).resolve()
    require(source.is_relative_to(root) and source.is_file(), "the contract source must be inside the project")
    deps = [dep for dep in package["dependencies"] if dep["kind"] not in ("dev", "build")]
    require(len(deps) == 1 and deps[0]["name"] == "soroban-sdk" and deps[0]["target"] is None,
            "automatic audit setup supports one unconditional soroban-sdk dependency; use manifest-only init for a custom audit crate")
    require(not any(dep["kind"] == "build" for dep in package["dependencies"])
            and not any("custom-build" in t["kind"] for t in package["targets"]),
            "automatic audit setup does not model build scripts; use manifest-only init for a custom audit crate")
    sdk_key = deps[0]["rename"] or "soroban-sdk"
    target_dir = Path(metadata["target_directory"]).resolve()
    if args.wasm is None:
        wasm = target_dir / "wasm32v1-none/release" / f"{target['name'].replace('-', '_')}.wasm"
        require(wasm.is_relative_to(root), "Cargo target directory is outside this project; set --wasm")
        manifest["wasm"] = wasm.relative_to(root).as_posix()
    manifest["package"] = package["name"]
    # The bridge imports legacy Lean modules. Generate in the same mode.
    manifest["lean_modules"] = False
    module = manifest["module"]
    def relative(path, base):
        return json.dumps(os.path.relpath(path, base), ensure_ascii=False)

    cargo_file = (
        '[package]\n' + f'name = {json.dumps(package["name"] + "-srbl-audit")}\n'
        'version = "0.1.0"\npublish = false\n'
        + f'edition = {json.dumps(package["edition"])}\n'
        + '[lib]\n' + f'path = {relative(source, audit.parent)}\n'
        + '[dependencies]\n'
        + f'{json.dumps(sdk_key)} = {{ package = "soroban-sdk-aeneas-shim", path = {relative(shim, audit.parent)} }}\n'
        + '[workspace]\n'
    )
    lake_file = (
        f'name = "{module}Audit"\ndefaultTargets = ["{module}"]\n'
        '[[require]]\nname = "soroban_lean_aeneas"\n'
        + f'path = {relative(bridge, lean)}\n'
        + f'[[lean_lib]]\nname = "{module}"\n'
    )
    files = {
        audit: cargo_file,
        lean / "lakefile.toml": lake_file,
        lean / "lean-toolchain": (bridge / "lean-toolchain").read_text(),
        lean / f"{module}.lean": f"import {module}.Funs\n",
        proof: f"import {module}\nimport SorobanLean.ProofAudit\n",
    }
    require(len(files) == 5, "scaffold paths overlap")
    missing = []
    if "wasm-regression" not in package["features"]:
        missing.append("Declare the wasm-regression feature in the contract package.")
    if not any(t["name"] == args.wasm_test and "test" in t["kind"] for t in package["targets"]):
        missing.append(f"Add the {args.wasm_test} integration test for the compiled Wasm.")
    return files, missing


def init(args):
    path = args.manifest.resolve()
    root = path.parent
    require(root.is_dir(), f"manifest directory does not exist: {root}")
    require(not path.exists(), f"manifest already exists: {path}")
    manifest = {
        "version": 1, "contract": args.contract or ("Cargo.toml" if args.soroban_lean else "contract/Cargo.toml"),
        "audit": args.audit, "lean": args.lean, "proof": args.proof or f"{args.lean}/Proof.lean",
        "wasm": args.wasm or "contract/target/wasm32v1-none/release/contract.wasm",
        "module": args.module, "lean_modules": not args.legacy_lean,
        "wasm_test": args.wasm_test, "assumptions": [
            "Review the correspondence between the production SDK and each extraction model.",
            "The extracted Rust proof relies on Charon/Aeneas and the declared Lean host models.",
            "Wasm regressions exercise selected calls.",
        ], "properties": [],
    }
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", manifest["module"]), "invalid Lean module name")
    for key in PATHS:
        project_path(root, manifest[key])
    if args.package:
        require(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_-]*", args.package), "invalid Cargo package name")
        manifest["package"] = args.package
    files, missing = scaffold(args, root, manifest) if args.soroban_lean else ({}, [])
    require(path not in files, "manifest path overlaps a scaffold file")
    files[path] = json.dumps(manifest, indent=2) + "\n"
    conflicts = [str(file) for file in files if file.exists() or file.is_symlink()]
    require(not conflicts, f"scaffold would overwrite: {', '.join(conflicts)}")
    for file, contents in files.items():
        file.parent.mkdir(parents=True, exist_ok=True)
        with file.open("x") as stream:
            stream.write(contents)
    return {"manifest": str(path), "created": [str(file) for file in files], "setup_required": missing}


def main():
    parser = argparse.ArgumentParser(prog="srbl", description=__doc__)
    parser.add_argument("--version", action="version", version="srbl 0.1.0")
    subs = parser.add_subparsers(dest="command", required=True)
    for name, description in (
        ("init", "Create a manifest or scaffold an audit around an existing contract"),
        ("doctor", "Check local tool availability and extraction versions"),
        ("discover", "Read the public endpoints from local Soroban Wasm"),
        ("extract", "Generate Lean and external binding templates in a new directory"),
        ("verify", "Run native, Wasm, extraction, and Lean checks"),
        ("propose", "Draft Lean proof obligations using an optional provider"),
        ("prove", "Try bounded tactic drafts against a fixed Lean theorem"),
        ("statements", "Generate a candidate lock for reviewing theorem statements"),
        ("suite", "Run cross-contract Wasm regressions and audit existing Lean models"),
    ):
        sub = subs.add_parser(name, help=description)
        sub.add_argument("--json", action="store_true", help="Write machine-readable results to stdout")
        if name in ("init", "doctor", "extract", "verify", "propose", "prove", "statements"):
            sub.add_argument("--manifest", type=Path, default=None if name == "doctor" else Path(MANIFEST))
        if name == "init":
            for key, default in (("contract", None), ("audit", "aeneas/Cargo.toml"),
                                 ("lean", "lean"), ("proof", None),
                                 ("wasm", None),
                                 ("module", "ContractAeneas"), ("wasm-test", "wasm_endpoint")):
                sub.add_argument(f"--{key}", default=default)
            sub.add_argument("--legacy-lean", action="store_true")
            sub.add_argument("--package", help="Cargo package to verify when the workspace has multiple contracts")
            sub.add_argument("--soroban-lean", type=Path, help="Local Soroban Lean checkout for generating an audit workspace")
        if name == "doctor":
            sub.add_argument("--providers", action="store_true", help="Report optional provider availability without calling them")
        if name == "discover":
            sub.add_argument("--wasm", type=Path, required=True)
            sub.add_argument("--rust-inventory", type=Path, help="Link ABI endpoints to the inventory from srbl extract or verify")
        if name in ("extract", "statements"):
            sub.add_argument("--out", type=Path, required=True)
        if name == "statements":
            sub.add_argument("--workspace", type=Path, help="Workspace root for a cross-contract suite manifest")
        if name == "verify":
            sub.add_argument("--out", type=Path, help="Artifact directory (default: a new directory under .srbl)")
            sub.add_argument("--require-coverage", action="store_true", help="Fail if any public endpoint has no registered property")
        if name in ("propose", "prove"):
            choices = ("claude", "codex", "agy", "grok", "grok-cli")
            sub.add_argument("--provider", choices=("prompt", *choices) if name == "propose" else choices,
                             default="prompt" if name == "propose" else None)
            sub.add_argument("--model")
            sub.add_argument("--property", required=True, help="Property ID from the manifest")
        if name == "suite":
            sub.add_argument("--manifest", type=Path, required=True)
            sub.add_argument("--workspace", type=Path, default=Path.cwd())
            sub.add_argument("--out", type=Path, required=True)
        if name == "propose":
            sub.add_argument("--context", type=Path, help="Explicit Lean excerpt to send with the selected property")
        if name == "prove":
            sub.add_argument("--template", type=Path, required=True, help="Trusted Lean file with a single srbl_hole line")
            sub.add_argument("--out", type=Path, required=True, help="New directory for drafts and diagnostics")
            sub.add_argument("--attempts", type=int, choices=range(1, 6), default=2)
            sub.add_argument("--candidate", type=Path, action="append", default=[],
                             help="Read a tactic array from a local JSON file instead of calling a provider. Repeat for retries.")

    args = parser.parse_args()
    failed = False
    try:
        if args.command == "init":
            result = init(args)
        elif args.command == "doctor":
            lean = None
            if args.manifest:
                root, manifest = load(args.manifest)
                lean = project_path(root, manifest["lean"])
            result = doctor(lean)
            failed = not all(v["ok"] for v in result.values())
            if args.providers:
                result = {"tools": result, "providers": provider_availability()}
        elif args.command == "discover":
            result = {"endpoints": inventory(args.wasm.resolve())}
            if args.rust_inventory:
                functions = json.loads(args.rust_inventory.read_text())
                result["static_calls"] = discovered_calls(
                    [entry["name"] for entry in result["endpoints"]], functions)
        elif args.command == "extract":
            result = extract(args.manifest, args.out.resolve())
        elif args.command == "statements":
            result = write_statement_candidate(args.manifest, args.out.resolve(), args.workspace)
        elif args.command == "verify":
            if args.out:
                output = args.out.resolve()
            else:
                parent = args.manifest.resolve().parent / ".srbl"
                parent.mkdir(exist_ok=True)
                output = Path(tempfile.mkdtemp(prefix="run-", dir=parent))
            report = verify(args.manifest.resolve(), output, args.require_coverage)
            failed = report["status"] != "passed"
            result = {"status": report["status"], "report": str(output / "report.json")}
            if failed:
                result["error"] = report["error"]
        elif args.command == "propose":
            result = propose(args)
        elif args.command == "suite":
            result = run_suite(args.manifest, args.workspace, args.out)
            failed = result["status"] != "checks_passed"
        else:
            result = prove(args)
            failed = result["status"] != "candidate_checked"
    except (OSError, ValueError, KeyError, TypeError, CheckError, subprocess.TimeoutExpired) as e:
        if args.json:
            print(json.dumps({"status": "error", "error": str(e)}))
        else:
            print(f"srbl: {e}", file=sys.stderr)
        return 2
    if not args.json and args.command == "verify":
        print(f"{result['status']}: {result['report']}")
        if failed:
            print(result["error"], file=sys.stderr)
    elif not args.json and args.command == "propose":
        print(result.get("draft", result.get("prompt")))
    else:
        print(json.dumps(result, indent=2))
    return int(failed)


def propose(args):
    _, manifest = load(args.manifest)
    prop = next((p for p in manifest["properties"] if p["id"] == args.property), None)
    require(prop is not None, f"unknown property: {args.property}")
    prompt = (
        "Draft a Lean 4 theorem and proof for the following Soroban property. "
        "Use the supplied context only. List missing hypotheses, possible vacuity, "
        "and boundaries of the proof. Do not edit files or invoke tools.\n\n"
        + json.dumps(prop, indent=2)
    )
    if args.context:
        prompt += "\n\nUser-selected Lean context:\n" + args.context.read_text()
    if args.provider == "prompt":
        return {"status": "draft", "provider": "prompt", "prompt": prompt}
    return {"status": "draft", "provider": args.provider,
            "draft": provider_complete(args.provider, args.model, prompt)}


def provider_complete(provider, model, prompt):
    import urllib.request

    if provider == "grok":
        token = os.environ.get("XAI_API_KEY")
        require(token and model, "Grok requires XAI_API_KEY and --model")
        request = urllib.request.Request(
            "https://api.x.ai/v1/responses",
            data=json.dumps({"model": model, "input": prompt, "store": False}).encode(),
            headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json"},
        )
        with urllib.request.urlopen(request, timeout=180) as response:
            payload = json.load(response)
        try:
            require(payload["status"] == "completed", "Grok did not complete the draft")
            draft = "\n".join(part["text"] for item in payload["output"] if item["type"] == "message"
                              for part in item["content"] if part["type"] == "output_text")
        except (KeyError, IndexError, TypeError) as e:
            raise CheckError("Grok returned an invalid completion") from e
    else:
        with tempfile.TemporaryDirectory(prefix="srbl-draft-") as scratch:
            config = ["--model", model] if model else []
            if provider == "codex":
                final = Path(scratch) / "draft.txt"
                cmd = ["codex", "exec", "--ephemeral", "--sandbox", "read-only", "--skip-git-repo-check",
                       "--output-last-message", str(final), *config, "-"]
            elif provider == "claude":
                cmd = ["claude", "-p", "--tools", "", "--strict-mcp-config",
                       "--no-session-persistence", *config]
            elif provider == "grok-cli":
                cmd = ["grok", "-p", prompt, "--output-format", "json", "--max-turns", "1",
                       "--tools", "read_file", "--deny", "mcp__*", "--no-auto-update", *config]
            else:
                cmd = ["agy", "-p", prompt, "--mode", "plan", "--output-format", "json",
                       "--print-timeout", "60s", "--disable-slash-commands",
                       "--settings", '{"toolPermission":"strict"}', *config]
            process = subprocess.run(cmd, input=prompt if provider in ("codex", "claude") else None,
                                     cwd=scratch, capture_output=True, text=True, timeout=180)
            if provider == "agy" and process.returncode and "authentication required" in process.stderr.casefold():
                raise CheckError("Antigravity requires sign-in. Run agy login on this host and retry.")
            require(process.returncode == 0, f"{provider} exited {process.returncode}: {process.stderr.strip()}")
            if provider == "codex":
                draft = final.read_text()
            elif provider == "agy":
                envelope = json.loads(process.stdout)
                require(envelope.get("status") == "SUCCESS", "Antigravity did not complete the draft")
                draft = envelope.get("response")
            elif provider == "grok-cli":
                envelope = json.loads(process.stdout)
                require(envelope.get("stopReason") == "end_turn", "Grok Build did not complete the draft")
                draft = envelope.get("text")
            else:
                draft = process.stdout
    require(string(draft), "provider returned an empty draft")
    return draft


ATOMIC_TACTICS = frozenset({"rfl", "omega", "assumption", "contradiction"})
TERM_KEYWORDS = frozenset({"by", "run_tac", "do", "let", "match", "fun", "if", "then", "else", "have", "show"})


def allowed_tactic(line):
    head, *args = line.split(" ")
    if head in ATOMIC_TACTICS:
        return not args
    return head in {"intro", "exact"} and bool(args) and all(
        IDENT.fullmatch(arg) and arg not in TERM_KEYWORDS for arg in args
    )


def render_tactic(line):
    # Quote identifiers so the Lean parser cannot read them as tactic or term syntax.
    head, *args = line.split(" ")
    return " ".join([head, *(".".join(f"«{part}»" for part in arg.split(".")) for arg in args)])


def proof_tactics(draft):
    try:
        tactics = json.loads(draft)
    except ValueError as e:
        raise CheckError("draft must be a JSON array of allowed tactic strings") from e
    require(string_list(tactics) and 1 <= len(tactics) <= 16,
            "draft must have between 1 and 16 tactic strings")
    require(all(len(t) <= 200 and allowed_tactic(t) for t in tactics), "draft contains an unsupported tactic")
    return tactics


def prove(args):
    require(bool(args.provider) != bool(args.candidate), "select --provider or local --candidate files")
    require(len(args.candidate) <= args.attempts, "raise --attempts to check all candidate files")
    root, manifest = load(args.manifest)
    prop = next((p for p in manifest["properties"] if p["id"] == args.property), None)
    require(prop is not None, f"unknown property: {args.property}")
    lean = project_path(root, manifest["lean"])
    template = args.template.read_text()
    require(len(template.encode()) <= 48_000, "proof template must be at most 48 KB")
    marker = re.compile(r"^( +)srbl_hole[ \t]*$", re.MULTILINE)
    matches = list(marker.finditer(template))
    require(len(matches) == 1, "template must have one indented srbl_hole line")
    match = matches[0]
    expected_statements = reviewed_statements(root, manifest)
    names = sorted(set(proof_names(prop)))
    audit = theorem_commands(names, expected_statements is not None)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    result = {"status": "open", "property": prop["id"], "provider": args.provider or "local",
              "template_sha256": hashlib.sha256(template.encode()).hexdigest(), "attempts": []}
    report_path = out / "attempts.json"

    def content(tactics, include_audit=True):
        body = "\n".join(match[1] + t for t in tactics)
        filled = template[:match.start()] + body + template[match.end():]
        return filled + "\n\n" + audit + "\n" if include_audit else filled

    try:
        run(["lake", "build", manifest["module"]], lean, out / "lake-build.log", timeout=600)
        with tempfile.TemporaryDirectory(prefix="srbl-proof-") as scratch:
            check = Path(scratch) / PROOF_FILE
            command = ["lake", "env", "lean", "--root", scratch, check]
            check.write_text(content(['fail "srbl proof hole"'], include_audit=False))
            run(["lake", "setup-file", check], lean, out / "lean-imports.log", timeout=600)
            baseline = out / "goal.log"
            try:
                run(command, lean, baseline, timeout=90)
            except CheckError:
                pass
            baseline_text = baseline.read_text()
            require("error: srbl proof hole" in baseline_text,
                    f"Lean did not reach the proof hole. See {baseline}")
            diagnostics = baseline_text[-6000:]
            previous = ""
            count = args.attempts if args.provider else len(args.candidate)
            for attempt in range(1, count + 1):
                entry = {"number": attempt, "status": "rejected"}
                result["attempts"].append(entry)
                try:
                    if args.provider:
                        prompt = (
                            "Fill srbl_hole in this trusted Lean 4 proof template. "
                            "Return only a JSON array of tactic strings. Allowed tactics: rfl, omega, "
                            "assumption, contradiction, intro with names, exact with a name and optional "
                            "name arguments. Do not edit files or invoke tools.\n\n"
                            f"Property: {prop['statement']}\n\nTemplate:\n{template}\n\n"
                            f"Previous candidate:\n{previous}\n\nLean diagnostics:\n{diagnostics}"
                        )
                        draft = provider_complete(args.provider, args.model, prompt)
                    else:
                        draft = args.candidate[attempt - 1].read_text()
                    require(len(draft.encode()) <= 8192, "draft is too large")
                    previous = draft
                    (out / f"attempt-{attempt}.json.txt").write_text(draft)
                    check.write_text(content([render_tactic(t) for t in proof_tactics(draft)]))
                    log = out / f"attempt-{attempt}.log"
                    try:
                        run(command, lean, log, timeout=90)
                        if expected_statements is not None:
                            compare_statements(log, names, expected_statements)
                    except CheckError:
                        diagnostics = "\n".join(line for line in log.read_text().splitlines()
                                                if "SRBL_THEOREM_TYPE " not in line)[-6000:]
                        raise
                    candidate = out / "candidate.lean"
                    candidate.write_text(check.read_text())
                    entry["status"] = result["status"] = "candidate_checked"
                    result["candidate"] = str(candidate)
                    break
                except (CheckError, ValueError, OSError, subprocess.TimeoutExpired) as e:
                    entry["error"] = str(e)
                    if not diagnostics or not (out / f"attempt-{attempt}.log").exists():
                        diagnostics = str(e)
    except (CheckError, OSError, subprocess.TimeoutExpired) as e:
        result["status"] = "error"
        result["error"] = str(e)
    finally:
        result["report"] = str(report_path)
        report_path.write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    raise SystemExit(main())
