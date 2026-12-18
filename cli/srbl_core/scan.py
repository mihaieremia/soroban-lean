"""Build and extract workspace endpoints, retaining partial results."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from . import contract_imports, diverging_calls, fn_item_eta, llbc_lower, macro_keys, scan_cache, sdk_versions
from .execution import CheckError, commit_info, digest, doctor, require, run, write_json
from .extraction import call_graph, extract_commands, inventory, link_sources, linked_inventory, source_inventory
from .manifest import load, project_path
from .project import (bridge_paths, cargo_metadata, contract_targets, feature_selection,
                      is_test_mock_package, prepare_shim_sources, project_paths, resolve_project,
                      shim_cargo_file)


def blocker(stage, detail, log=None):
    """Keep the original diagnostic and give the operator a concrete next step."""
    message = detail.lower()
    if "cargo.lock" in message or "lock file" in message or "lockfile" in message:
        kind, recovery = "lockfile", "Generate or update Cargo.lock separately, review it and repeat the scan."
    elif "offline" in message or "failed to download" in message or "no matching package" in message:
        kind, recovery = "dependency_cache", "Populate the Cargo cache with cargo fetch --locked before retrying offline."
    elif "unknown features" in message:
        kind, recovery = "features", "Choose package/feature from the package's available_features."
    elif "overflow-checks" in message:
        kind, recovery = "release_profile", "Enable overflow-checks in the workspace [profile.release] and review it."
    elif "timed out" in message:
        kind, recovery = "timeout", "Increase srbl scan --timeout and repeat in a new output directory."
    elif "wasm" in message and ("no such file" in message or "couldn't read" in message):
        kind, recovery = "generated_wasm", "Build imported contracts first and check contractimport! paths and CARGO_TARGET_DIR."
    elif "can't find crate for `std`" in message:
        kind, recovery = "standard_library", "Use #![no_std] and check dependency features for the wasm32v1-none build."
    elif "target may not be installed" in message or "can't find crate for `core`" in message:
        kind, recovery = "target", "Install wasm32v1-none for the selected Rust toolchain."
    else:
        kind = stage
        recovery = {
            "metadata": "Check workspace members, path dependencies and Cargo.toml with cargo metadata --no-deps.",
            "dependencies": "Inspect cargo tree --locked for this package and its selected features.",
            "build": "Reproduce stellar contract build --locked for this package and fix the first compiler error.",
            "interface": "Check the cdylib file name and Soroban contract specification with stellar contract inspect.",
            "charon": "Review the Charon log and retry with a scoped extraction or reviewed adapter.",
            "aeneas": "Inspect the Aeneas log and model unsupported dependencies explicitly in an adapter.",
            "root": "Check the SDK dispatcher and generated roots, then supply an explicit reviewed adapter.",
        }[stage]
    return {"kind": kind, "detail": detail, "recovery": recovery, **({"log": log} if log else {})}


def scan_stage(stage, argv, cwd, out, timeout, env=None):
    log = out / f"{stage}.log"
    merged_env = dict(os.environ if env is None else env, RUSTC_WRAPPER="")
    try:
        run(argv, cwd, log, env=merged_env, timeout=timeout)
    except (OSError, CheckError, subprocess.TimeoutExpired) as error:
        lines = log.read_text(errors="replace").splitlines() if log.exists() else []
        lines = [re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", line).strip() for line in lines]
        diagnostics = [line for line in lines
                       if line.startswith(("error", "ERROR", "Error", "[Error", "Unexpected result:"))]
        return {"status": "failed", "stage": stage, "log": str(log),
                "error": str(error), "diagnostics": diagnostics[:4] or lines[-4:]}
    return {"status": "passed", "stage": stage, "log": str(log)}


def dependency_preflight(root, directory, timeout, cargo_args):
    """Keep cold dependency compilation separate from strict extraction.

    A warm Charon invocation can number declarations differently. Always run
    exactly one preflight and keep its diagnostic separate from scored attempts.
    """
    directory.mkdir(parents=True, exist_ok=False)
    stage, argv = extract_commands({"module": "EndpointScan", "lean_modules": False}, directory)[0]
    require(stage == "charon", "expected Charon before translation")
    result = scan_stage("preflight", [*argv, "--", *cargo_args], root, directory, timeout)
    path = directory / "contract.llbc"
    if path.is_file():
        result["sha256"] = digest(path)
    return result


def scan_ethnum_error(attempt):
    last = attempt["stages"][-1]
    if last["stage"] != "charon" or last["status"] != "failed":
        return False
    log = Path(last["log"])
    if not log.is_file():
        return False
    output = log.read_text(errors="replace")
    return all(token in output for token in ("E0512", "TryFromIntError", "/src/error.rs", "ethnum-"))


def scan_ethnum_compatibility(root, out, timeout):
    """Repair the old Rust error constructor in an extraction-only Cargo override."""
    metadata = json.loads(run(["cargo", "metadata", "--locked", "--format-version", "1"],
                              root, timeout=timeout))
    candidates = [pkg for pkg in metadata["packages"] if pkg["name"] == "ethnum"]
    require(len(candidates) == 1, "expected exactly one resolved ethnum package")
    (package,) = candidates
    require(package["source"] == "registry+https://github.com/rust-lang/crates.io-index"
            and package["version"] in {"1.5.0", "1.5.2"}, "unsupported ethnum source or version")
    src = Path(package["manifest_path"]).parent
    file = Path("src/error.rs")
    original = (src / file).read_text()
    old = "pub const fn tfie() -> TryFromIntError {\n    unsafe { mem::transmute(()) }\n}"
    new = "pub fn tfie() -> TryFromIntError {\n    u8::try_from(-1i8).unwrap_err()\n}"
    require(original.count(old) == 1, "ethnum source does not match the known error constructor")
    crate = out / ("ethnum-" + package["version"])
    shutil.copytree(src, crate)
    (crate / file).write_text(original.replace(old, new))
    # Cargo path overrides keep the resolved package version, dependency graph, and lockfile.
    config = "paths=" + json.dumps([str(crate)], ensure_ascii=False)
    evidence = {"package": package["name"], "version": package["version"],
                "file": file.as_posix(), "original_sha256": digest(src / file),
                "patched_sha256": digest(crate / file), "path": str(crate)}
    return ("--config", config), evidence


def _llbc_pins(out):
    """Pin contract.llbc and, after a rewrite/lowering, Charon's original and rewrite/lowering records."""
    llbc = out / "contract.llbc"
    pins = {p.name: h for p, h in {llbc: digest(llbc), **diverging_calls.pins(llbc)}.items()}
    lower_path = out / llbc_lower.RECORD
    if lower_path.is_file():
        pins[lower_path.name] = digest(lower_path)
    return pins


def scan_extract(mode, cwd, out, timeout, cargo_args=(), settings=None, start_from=None, includes=(), opaque=()):
    out.mkdir(parents=True, exist_ok=True)
    settings = settings or {"module": "EndpointScan", "lean_modules": False}
    attempt = {"mode": mode, "stages": [], "flags": {}}
    for stage, argv in extract_commands(settings, out):
        if stage == "charon":
            for selector in (start_from,) if isinstance(start_from, str) else start_from or ():
                argv.extend(["--start-from", selector])
            for path in includes:
                argv.extend(["--include", path])
            for path in opaque:
                argv.extend(["--opaque", path])
            if cargo_args:
                argv.extend(["--", *cargo_args])
        else:
            # A scan only uses successful extraction artifacts. Skip partial output on error.
            argv.insert(1, "-abort-on-error")
        attempt["flags"][stage] = list(map(str, argv[1:]))
        result = scan_stage(stage, argv, cwd, out, timeout)
        attempt["stages"].append(result)
        if stage == "charon" and result["status"] == "passed" and (out / "contract.llbc").is_file():
            # Aeneas rejects a path that ends in a call returning `!`. Terminate
            # such calls with a panic and keep the rewrite as a stated assumption.
            try:
                rewrite = diverging_calls.terminate(out / "contract.llbc")
            except (OSError, ValueError, CheckError) as error:
                attempt["artifacts"] = {"contract.llbc": digest(out / "contract.llbc")}
                result = dict(result, status="failed", error=f"could not rewrite diverging calls: {error}")
                attempt["stages"][-1] = result
                attempt["status"] = "failed"
                return attempt, []
            if rewrite:
                attempt["llbc_rewrite"] = rewrite
            # A failed Lean translation still has a useful dispatcher inventory.
            # Pin the Charon original and the rewrite record with it.
            attempt["artifacts"] = _llbc_pins(out)
        if stage == "aeneas" and result["status"] == "failed" and (out / "contract.llbc").is_file():
            # Only apply generic LLBC lowering when unmodified Aeneas translation failed,
            # guaranteeing zero regressions on endpoints that already translate natively.
            try:
                src_llbc = out / diverging_calls.ORIGINAL
                candidate = out / "contract.lower.tmp.llbc"
                shutil.copy2(src_llbc if src_llbc.is_file() else out / "contract.llbc", candidate)
                lower_rec = llbc_lower.lower(candidate)
                if lower_rec:
                    backup = out / "contract.pre_lower.tmp.llbc"
                    shutil.copy2(out / "contract.llbc", backup)
                    orig_bak = out / "contract.pre_lower.orig.tmp.llbc"
                    rec_bak = out / "contract.pre_lower.rec.tmp.json"
                    log_bak = out / "aeneas.pre_lower.tmp.log"
                    if src_llbc.is_file():
                        shutil.copy2(src_llbc, orig_bak)
                    if (out / diverging_calls.RECORD).is_file():
                        shutil.copy2(out / diverging_calls.RECORD, rec_bak)
                    if (out / "aeneas.log").is_file():
                        shutil.copy2(out / "aeneas.log", log_bak)
                    restored = False
                    try:
                        shutil.move(str(candidate), str(out / "contract.llbc"))
                        shutil.move(str(candidate.with_name(llbc_lower.RECORD)), str(out / llbc_lower.RECORD))
                        out.joinpath(diverging_calls.ORIGINAL).unlink(missing_ok=True)
                        out.joinpath(diverging_calls.RECORD).unlink(missing_ok=True)
                        rewrite = diverging_calls.terminate(out / "contract.llbc")
                        retry = scan_stage(stage, argv, cwd, out, timeout)
                        if retry["status"] == "passed":
                            attempt["llbc_lower"] = lower_rec
                            if rewrite:
                                attempt["llbc_rewrite"] = rewrite
                            else:
                                attempt.pop("llbc_rewrite", None)
                            attempt["artifacts"] = _llbc_pins(out)
                            attempt["stages"][-1] = retry
                            result = retry
                            restored = True
                    finally:
                        if not restored:
                            if backup.is_file():
                                shutil.move(str(backup), str(out / "contract.llbc"))
                            out.joinpath(llbc_lower.RECORD).unlink(missing_ok=True)
                            if orig_bak.is_file():
                                shutil.move(str(orig_bak), str(src_llbc))
                            if rec_bak.is_file():
                                shutil.move(str(rec_bak), str(out / diverging_calls.RECORD))
                            if log_bak.is_file():
                                shutil.move(str(log_bak), str(out / "aeneas.log"))
                        backup.unlink(missing_ok=True)
                        orig_bak.unlink(missing_ok=True)
                        rec_bak.unlink(missing_ok=True)
                        log_bak.unlink(missing_ok=True)
                        candidate.unlink(missing_ok=True)
                        candidate.with_name(llbc_lower.RECORD).unlink(missing_ok=True)
                else:
                    candidate.unlink(missing_ok=True)
            except (OSError, ValueError, CheckError, subprocess.TimeoutExpired):
                pass
        if result["status"] == "failed":
            attempt["status"] = "failed"
            if stage == "aeneas" and mode == "native" and not start_from:
                try:
                    return attempt, source_inventory(out / "contract.llbc", scan_metadata=True)
                except (OSError, ValueError, KeyError) as error:
                    attempt["error"] = f"could not read Charon roots for per-endpoint retries: {error}"
            return attempt, []
    try:
        functions = linked_inventory(out, settings["module"], scan_metadata=True)
    except (OSError, ValueError, KeyError) as error:
        attempt.update(status="failed", error=f"could not link Lean to Charon source spans: {error}")
        return attempt, []
    inventory_path = out / "rust-inventory.json"
    write_json(inventory_path, functions)
    attempt["artifacts"] = dict(_llbc_pins(out), **{
        str(f.relative_to(out)): digest(f)
        for f in [inventory_path, *sorted((out / settings["module"]).glob("*.lean"))]})
    attempt.update(status="generated", inventory=str(inventory_path),
                   lean=str(out / settings["module"] / "Funs.lean"))
    return attempt, functions


def scan_dispatchers(endpoint, functions):
    # Soroban SDK releases have used both a nested module and a flat prefix.
    pattern = re.compile(rf"(?:::__{re.escape(endpoint)}::invoke_raw|"
                         rf"::__\w+__{re.escape(endpoint)}__invoke_raw)$")
    return [fn for fn in functions if fn["local"] and pattern.search(fn["path"])]


def scan_endpoint(endpoint, functions, mode, root=None):
    same_name = [fn for fn in functions if fn["local"] and fn["name"] == endpoint]
    if mode == "native":
        if root is None:
            same_name = scan_dispatched_roots(endpoint, functions)
        else:
            # Scoped Charon IDs can change. Identify the original dispatcher target by its span.
            same_name = [fn for fn in same_name if all(fn[key] == root[key] for key in ("path", "file", "line"))]
    elif mode == "shim":
        same_name = [fn for fn in same_name if fn["contract_method"]]
    else:
        same_name = [fn for fn in same_name if fn["public"]]
    if len(same_name) != 1:
        return None, "no mapped Rust root" if not same_name else "ambiguous Rust roots"
    (fn,) = same_name
    if not fn["file"] or not fn["line"] or not fn["body_available"] or not fn["lean_candidates"]:
        return None, "mapped Rust root has no linked Lean definition for a translated body"
    graph = call_graph(functions, [fn])
    return {"rust": fn["path"], "file": fn["file"], "line": fn["line"],
            "span": fn.get("span"), "llbc_id": fn["id"],
            "dispatchers": [f["path"] for f in scan_dispatchers(endpoint, functions)],
            "origin": "crate" if fn["local"] else "dependency",
            "lean": fn["lean_candidates"], "opaque_functions": len(graph["body_unavailable"]),
            "opaque_callees": sorted({item["path"] for item in graph["reachable_static_functions"]
                                      if not item["body_available"]}),
            "unresolved_calls": graph["unresolved_calls"],
            "missing_function_ids": graph["missing_function_ids"],
            "reachable_ids": [item["id"] for item in graph["reachable_static_functions"]]}, None


def annotate_rewrite(evidence, attempt):
    """State an LLBC rewrite on endpoint evidence; drop the internal reachability list."""
    reachable = set(evidence.pop("reachable_ids"))
    if attempt.get("source_copy"):
        fn_item_eta.merge(evidence, attempt["source_copy"])
    if attempt.get("macro_crate"):
        macro_keys.merge(evidence, attempt["macro_crate"])
    lower_rec = attempt.get("llbc_lower")
    if lower_rec:
        evidence.setdefault("assumptions", []).append(llbc_lower.ASSUMPTION)
        evidence["llbc_lower"] = lower_rec
    rewrite = attempt.get("llbc_rewrite")
    if rewrite:
        # Any function in this LLBC may be reached indirectly, so the assumption
        # covers the whole artifact. List the statically reachable rewrites.
        evidence.setdefault("assumptions", []).append(diverging_calls.ASSUMPTION)
        evidence["diverging_calls"] = sorted({c["function"] for c in rewrite["calls"] if c["id"] in reachable})
        evidence["llbc_rewrite"] = diverging_calls.summarize(rewrite)
    return evidence


def scan_dispatched_roots(endpoint, functions):
    callees = {callee for fn in scan_dispatchers(endpoint, functions) for callee in fn.get("calls", ())}
    return [fn for fn in functions if fn["name"] == endpoint and fn["id"] in callees]


CODEC_SELECTOR = "{impl soroban_env_common::convert::TryFromVal<_,_> for _}::try_from_val"
# #[contractevent] implements soroban_sdk::events::Event with topics() and
# data() bodies that hold `const SYMBOL` / `const KEYS: &[&str]` globals,
# which Aeneas cannot evaluate (InterpStatements.ml line 616). SDK releases
# without this trait leave the patterns unmatched.
EVENT_SELECTORS = ("{impl soroban_sdk::events::Event for _}::topics",
                   "{impl soroban_sdk::events::Event for _}::data")
EVENT_ASSUMPTION = ("#[contractevent] topic and data encodings (Event::topics, Event::data) are opaque. "
                    "Emitted event contents are not modeled.")


def _replay(failed):
    """The scoping flags of a failed attempt: start points, opaque items and included crates."""
    flags = failed["flags"]["charon"]
    pick = lambda name: [flags[i + 1] for i, f in enumerate(flags) if f == name and i + 1 < len(flags)]
    return dict(start_from=pick("--start-from"), opaque=pick("--opaque"), includes=pick("--include"))


def member_dependency_crates(metadata, package):
    """Library crate names of the workspace members this package depends on (normal path dependencies)."""
    members = {p["name"]: p for p in metadata["packages"] if p["id"] in metadata["workspace_members"]}
    crates = set()
    for dep in package.get("dependencies", []):
        member = members.get(dep.get("name"))
        if dep.get("kind") not in (None, "normal") or not dep.get("path") or member is None \
                or member["name"] == package["name"]:
            continue
        libs = [t["name"] for t in member["targets"] if {"lib", "rlib", "cdylib"} & set(t["kind"])]
        if libs:
            crates.add(libs[0].replace("-", "_"))
    return sorted(crates)


def _retry_eta(root, out, metadata, failed, timeout, cargo_args):
    """Repeat a failed scoped extraction in a copy with the rejected function items eta-expanded."""
    llbc = out.parent / Path(failed["stages"][0]["log"]).parent.name / "contract.llbc"
    try:
        edits = fn_item_eta.plan(llbc, root, fn_item_eta.failed_shims(failed))
        if not edits:
            return None
        copy = out.with_name(out.name + "-workspace")
        record = fn_item_eta.materialize(root, edits, copy)
    except (OSError, ValueError, CheckError) as error:
        failed["eta_error"] = str(error)
        return None
    # Reuse the original build cache; the copy differs only in the edited files.
    shared = ["--config", "build.target-dir=" + json.dumps(str(metadata["target_directory"]))]
    attempt, functions = scan_extract("native", copy, out, timeout, [*cargo_args, *shared], **_replay(failed))
    attempt["source_copy"] = str(copy)
    attempt["source_rewrite"] = {k: record[k] for k in ("name", "edits", "files")}
    return attempt, functions


def _retry_keys(root, directory, cache, failed, timeout, cargo_args, out):
    """Repeat a failed scoped extraction with the locked SDK macros emitting KEYS as a local array."""
    if "args" not in cache and "error" not in cache:
        try:
            cache["args"], cache["record"] = macro_keys.prepare(root, timeout)
            cache["crate"] = Path(cache["record"]["path"])
        except (OSError, ValueError, CheckError, subprocess.TimeoutExpired) as error:
            cache["error"] = str(error)
    if "error" in cache:
        failed["keys_error"] = cache["error"]
        return None
    attempt, functions = scan_extract("native", root, out, timeout, [*cargo_args, *cache["args"]],
                                      **_replay(failed))
    attempt["macro_crate"] = str(cache["crate"])
    attempt["macro_override"] = macro_keys.summary(cache["record"])
    return attempt, functions


def _codec_failure(attempt):
    """Only retry a failed Aeneas evaluation of a global containing references."""
    stages = attempt.get("stages", [])
    if not stages or stages[-1]["stage"] != "aeneas" or stages[-1]["status"] != "failed":
        return False
    log = Path(stages[-1]["log"])
    return log.is_file() and "interp/InterpStatements.ml, line 616" in log.read_text(errors="replace")


def _codec_evidence(original, functions, endpoint):
    """Keep the original dispatch link. A conditional definition never enters native evidence."""
    dispatchers = scan_dispatchers(endpoint, original)
    roots = scan_dispatched_roots(endpoint, original)
    require(len(dispatchers) == len(roots) == 1, "ambiguous codec dispatcher")
    root, = roots
    require(root["local"] and root["body_available"] and root["file"] and
            not Path(root["file"]).is_absolute() and all(root["span"].values()), "invalid codec root")
    matches = [f for f in functions if f["local"] and f["body_available"]
               and all(f[k] == root[k] for k in ("path", "file", "span"))]
    require(len(matches) == 1 and len(matches[0]["lean_candidates"]) == 1, "ambiguous codec definition")
    method, = matches
    lean, = method["lean_candidates"]
    require(lean.endswith("." + endpoint), "unexpected codec definition")
    codecs = [dict(rust=f["path"], file=f["file"], span=f["span"]) for f in functions
              if f["local"] and not f["body_available"] and f["name"] == "try_from_val"]
    require(codecs and all(f["file"] and not Path(f["file"]).is_absolute() for f in codecs),
            "missing local conversion boundary")
    graph = call_graph(functions, [method])
    require(not graph["missing_function_ids"], "incomplete codec call inventory")
    return dict(status="conditional", correspondence="open", proof="open", lean=lean,
                dispatcher=dispatchers[0]["path"], rust=method["path"], file=method["file"],
                span=method["span"], conversions=sorted(codecs, key=lambda x: json.dumps(x, sort_keys=True)),
                opaque_callees=sorted({f["path"] for f in graph["reachable_static_functions"]
                                       if not f["body_available"]}),
                unresolved_calls=graph["unresolved_calls"],
                assumptions=["SDK TryFromVal conversions are opaque, including implicit trait calls.",
                             "Generated Lean only. External calls and SDK semantics remain unverified."])


def _retry_codec(report, row, original, root, out, timeout, cargo_args, selector, siblings, compatibility,
                 includes=()):
    """One bounded code generation attempt, with no Rust or LLBC edits."""
    attempt, _ = scan_extract("codec", root, out, timeout, cargo_args, start_from=selector,
                              opaque=[*siblings, CODEC_SELECTOR, *EVENT_SELECTORS], includes=list(includes))
    attempt.update(endpoint=row["name"], selector=selector, opaque_entrypoints=siblings,
                   opaque_codec=CODEC_SELECTOR, opaque_events=list(EVENT_SELECTORS))
    report["attempts"].append(attempt)
    if compatibility:
        attempt["compatibility"] = compatibility
    if attempt["status"] != "generated":
        return
    try:
        functions = link_sources(out / "contract.llbc", Path(attempt["lean"]), full_span=True)
        evidence = _codec_evidence(original, functions, row["name"])
        evidence["opaque_entrypoints"] = siblings
        events = sorted({f["path"] for f in functions if f["local"] and not f["body_available"]
                         and f["name"] in ("topics", "data")})
        if events:
            evidence["opaque_events"] = events
            evidence["assumptions"].append(EVENT_ASSUMPTION)
        rewrite = attempt.get("llbc_rewrite")
        if rewrite:
            evidence["assumptions"].append(diverging_calls.ASSUMPTION)
            evidence["llbc_rewrite"] = diverging_calls.summarize(rewrite)
        if compatibility:
            evidence["compatibility"] = {k: v for k, v in compatibility.items() if k != "path"}
            evidence["assumptions"].append("Extraction used the recorded dependency compatibility override.")
        row["codec_translation"] = evidence
    except (OSError, ValueError, KeyError, TypeError, CheckError) as error:
        attempt.update(status="unlinked", error=str(error))


def _build_env(report):
    """Build with the toolchain selected for the package's SDK line, overriding rust-toolchain files."""
    applied = report.get("toolchain_applied")
    return sdk_versions.build_env(None, override=applied) if applied else None


def _apply_attempt(report, attempt, functions, endpoints=None, root_fn=None):
    report["attempts"].append(attempt)
    mode = attempt["mode"]
    for row in report["endpoints"]:
        if endpoints is not None and row["name"] not in endpoints:
            continue
        if attempt["status"] != "generated":
            stages = attempt.get("stages", [])
            failure = stages[-1] if stages and stages[-1]["status"] == "failed" else {}
            summary = failure.get("diagnostics") or [attempt.get("error") or failure.get("error")]
            row["diagnostics"].append({"mode": mode, "stage": failure.get("stage"),
                                       "reason": summary[0], "log": failure.get("log")})
            continue
        evidence, reason = scan_endpoint(row["name"], functions, mode, root_fn)
        if evidence:
            if "compatibility" in attempt:
                evidence["compatibility"] = attempt["compatibility"]
            annotate_rewrite(evidence, attempt)
            if attempt.get("opaque_entrypoints"):
                evidence["opaque_entrypoints"] = attempt["opaque_entrypoints"]
            row["evidence"].append({"mode": mode, "artifact": attempt["lean"], **evidence})
            if row["status"] == "adapter_required" or mode != "adapter":
                row["status"] = {"native": "translated", "shim": "translated_with_shim",
                                 "adapter": "translated_with_adapter"}[mode]
        else:
            row["diagnostics"].append({"mode": mode, "reason": reason})


def _retry_package_endpoints(report, root, directory, metadata, timeout, cargo_args,
                             attempt, functions, body_roots, external, only=None):
    keys_override = {}
    for index, row in enumerate(report["endpoints"]):
        endpoint = row["name"]
        if only is not None and endpoint not in only:
            continue
        if row["status"] != "adapter_required" or (attempt["status"] != "failed" and endpoint not in external):
            continue
        retry = None
        if endpoint in body_roots:
            root_fn = body_roots[endpoint]
            # Charon can reach sibling methods through the trait impl even when the
            # endpoint never calls them. Keep those entrypoints explicit and opaque.
            opaque = sorted({fn["selector"] for other, fn in body_roots.items() if other != endpoint})
            body, body_functions = scan_extract("native", root, directory / f"body-{index + 1}",
                                                timeout, cargo_args, start_from=root_fn["selector"],
                                                opaque=opaque)
            body.update(endpoint=endpoint, selector=root_fn["selector"], opaque_entrypoints=opaque)
            if "compatibility" in attempt:
                body["compatibility"] = attempt["compatibility"]
            _apply_attempt(report, body, body_functions, endpoints={endpoint}, root_fn=root_fn)
            if row["status"] == "adapter_required" and fn_item_eta.failed_shims(body):
                eta = _retry_eta(root, directory / f"eta-{index + 1}", metadata, body, timeout, cargo_args)
                if eta is not None:
                    eta_attempt, eta_functions = eta
                    eta_attempt.update(endpoint=endpoint, selector=root_fn["selector"], opaque_entrypoints=opaque)
                    if "compatibility" in attempt:
                        eta_attempt["compatibility"] = attempt["compatibility"]
                    _apply_attempt(report, eta_attempt, eta_functions, endpoints={endpoint}, root_fn=root_fn)
                    if row["status"] == "adapter_required" and _codec_failure(eta_attempt):
                        eta_copy = Path(eta_attempt["source_copy"])
                        shared_dir = ["--config", "build.target-dir=" + json.dumps(str(metadata["target_directory"]))]
                        eta_keys = _retry_keys(
                            eta_copy,
                            directory,
                            {},
                            eta_attempt,
                            timeout,
                            [*cargo_args, *shared_dir],
                            directory / f"eta-keys-{index + 1}",
                        )
                        if eta_keys is not None:
                            ek_attempt, ek_functions = eta_keys
                            ek_attempt.update(
                                endpoint=endpoint,
                                selector=root_fn["selector"],
                                opaque_entrypoints=opaque,
                                source_copy=eta_attempt["source_copy"],
                                source_rewrite=eta_attempt["source_rewrite"],
                            )
                            if "compatibility" in attempt:
                                ek_attempt["compatibility"] = attempt["compatibility"]
                            _apply_attempt(report, ek_attempt, ek_functions, endpoints={endpoint}, root_fn=root_fn)
            if row["status"] == "adapter_required" and _codec_failure(body):
                keys = _retry_keys(root, directory, keys_override, body, timeout,
                                   cargo_args, directory / f"keys-{index + 1}")
                if keys is not None:
                    keys_attempt, keys_functions = keys
                    keys_attempt.update(endpoint=endpoint, selector=root_fn["selector"], opaque_entrypoints=opaque)
                    if "compatibility" in attempt:
                        keys_attempt["compatibility"] = attempt["compatibility"]
                    _apply_attempt(report, keys_attempt, keys_functions, endpoints={endpoint}, root_fn=root_fn)
                    if row["status"] == "adapter_required" and fn_item_eta.failed_shims(keys_attempt) and "args" in keys_override:
                        keys_eta = _retry_eta(
                            root,
                            directory / f"keys-eta-{index + 1}",
                            metadata,
                            keys_attempt,
                            timeout,
                            [*cargo_args, *keys_override["args"]],
                        )
                        if keys_eta is not None:
                            ke_attempt, ke_functions = keys_eta
                            ke_attempt.update(
                                endpoint=endpoint,
                                selector=root_fn["selector"],
                                opaque_entrypoints=opaque,
                                macro_crate=keys_attempt["macro_crate"],
                                macro_override=keys_attempt["macro_override"],
                            )
                            if "compatibility" in attempt:
                                ke_attempt["compatibility"] = attempt["compatibility"]
                            _apply_attempt(report, ke_attempt, ke_functions, endpoints={endpoint}, root_fn=root_fn)
            if row["status"] != "adapter_required":
                continue
            if _codec_failure(body):
                retry = root_fn["selector"], opaque, _replay(body)["includes"]
        dispatchers = scan_dispatchers(endpoint, functions)
        if len(dispatchers) != 1:
            row["diagnostics"].append({"mode": "native", "reason": "no unique SDK dispatcher for isolated retry"})
            continue
        include = (external[endpoint],) if endpoint in external else ()
        scoped, scoped_functions = scan_extract("native", root, directory / f"endpoint-{index + 1}",
                                                timeout, cargo_args,
                                                start_from=dispatchers[0]["path"], includes=include)
        scoped["endpoint"] = endpoint
        if "compatibility" in attempt:
            scoped["compatibility"] = attempt["compatibility"]
        _apply_attempt(report, scoped, scoped_functions, endpoints={endpoint})
        if row["status"] == "adapter_required" and endpoint not in external and _codec_failure(scoped):
            keys = _retry_keys(root, directory, keys_override, scoped, timeout,
                               cargo_args, directory / f"keys-dispatch-{index + 1}")
            if keys is not None:
                keys_attempt, keys_functions = keys
                keys_attempt["endpoint"] = endpoint
                if "compatibility" in attempt:
                    keys_attempt["compatibility"] = attempt["compatibility"]
                _apply_attempt(report, keys_attempt, keys_functions, endpoints={endpoint})
        if row["status"] == "adapter_required" and endpoint not in external:
            if not retry and _codec_failure(scoped):
                retry = dispatchers[0]["path"], [], _replay(scoped)["includes"]
            if retry:
                selector, siblings, includes = retry
                _retry_codec(report, row, functions, root, directory / f"codec-{index + 1}",
                             timeout, cargo_args, selector, siblings, attempt.get("compatibility"),
                             includes=includes)


def retry_endpoints(scan, selected_targets, timeout=600):
    """Run per-endpoint Aeneas retries lazily only for selected_targets still needing translation."""
    from . import helper_graph
    root = Path(scan["workspace"])
    needed_by_pkg = {}
    for target in selected_targets:
        if "::" in target:
            pkg, ep = target.split("::", 1)
            needed_by_pkg.setdefault(pkg, set()).add(ep)
    changed = False
    for name, only in needed_by_pkg.items():
        report = scan["packages"].get(name)
        if not report or not report.get("lazy_aeneas"):
            continue
        pending = {r["name"] for r in report["endpoints"] if r["name"] in only and r["status"] == "adapter_required"}
        if not pending:
            continue
        meta = report["lazy_aeneas"]
        llbc_path = Path(meta["directory"]) / "native-compatible" / "contract.llbc"
        if not llbc_path.is_file():
            llbc_path = Path(meta["directory"]) / "native" / "contract.llbc"
        if llbc_path.is_file():
            functions = source_inventory(llbc_path, scan_metadata=True)
        else:
            inventory, _ = helper_graph._load(report, ("native", "native-compatible"))
            functions = list(inventory.functions.values())
        attempt = next((a for a in reversed(report.get("attempts", [])) if a.get("mode") == "native"), {})
        roots_by_ep = {r["name"]: scan_dispatched_roots(r["name"], functions) for r in report["endpoints"]
                       if r["name"] in pending}
        external = {ep: rs[0]["path"] for ep, rs in roots_by_ep.items() if len(rs) == 1 and not rs[0]["local"]}
        body_roots = {ep: rs[0] for ep, rs in roots_by_ep.items()
                      if len(rs) == 1 and rs[0]["local"] and rs[0].get("selector")}
        metadata = cargo_metadata(root, root / "Cargo.toml")
        _retry_package_endpoints(report, root, Path(meta["directory"]), metadata, timeout,
                                 meta["cargo_args"], attempt, functions, body_roots, external, only=pending)
        changed = True
    if changed:
        counts = dict.fromkeys(("translated", "translated_with_shim", "translated_with_adapter", "adapter_required"), 0)
        for report in scan["packages"].values():
            for row in report["endpoints"]:
                counts[row["status"]] += 1
                if row["status"] != "adapter_required":
                    row["blockers"] = []
        scan["counts"] = counts
        if scan.get("report"):
            write_json(Path(scan["report"]), scan)
    return scan


def scan_workspace(args):
    requested = args.workspace.resolve()
    try:
        metadata = cargo_metadata(requested, requested / "Cargo.toml")
    except (OSError, CheckError, ValueError) as error:
        raise CheckError(f"{error}\n{blocker('metadata', str(error))['recovery']}") from error
    root = Path(metadata["workspace_root"])
    contract = root / "Cargo.toml"
    lockfile = root / "Cargo.lock"
    initial_lock = digest(lockfile) if lockfile.is_file() else None
    targets = contract_targets(metadata)
    names = {package["name"] for package, _ in targets}
    default_names = {
        package["name"]
        for package, _ in targets
        if not is_test_mock_package(metadata, package)
    }
    selected = set(args.package) or (default_names or names)
    endpoint_filter = set(getattr(args, "endpoint", None) or ())
    if getattr(args, "changed", False) and not args.package:
        changed = scan_cache.changed_packages(root, metadata, targets)
        if changed is not None:
            selected = selected & changed
    if getattr(args, "changed", False) and not selected:
        out = args.out.resolve()
        out.mkdir(parents=True, exist_ok=False)
        path = out / "report.json"
        empty = {"status": "completed", "workspace": str(root), "revision": commit_info(root),
                 "members": {pkg["name"]: {"contract": Path(pkg["manifest_path"]).relative_to(root).as_posix(),
                                           "status": "excluded" if pkg["name"] in names else "non_cdylib"}
                             for pkg in metadata["packages"] if pkg["id"] in metadata["workspace_members"]},
                 "package_counts": dict(members=len(metadata["workspace_members"]), contracts=len(names),
                                        selected=0, discovered=0, failed=0),
                 "lockfile": {"path": str(lockfile), "before_sha256": initial_lock, "after_sha256": initial_lock},
                 "counts": dict.fromkeys(("translated", "translated_with_shim", "translated_with_adapter", "adapter_required"), 0),
                 "packages": {}, "report": str(path)}
        write_json(path, empty)
        return empty
    require(selected and selected <= names, f"no cdylib target for: {', '.join(sorted(selected - names)) or root}")
    flags = feature_selection(args, selected)
    members = {pkg["name"]: {"contract": Path(pkg["manifest_path"]).relative_to(root).as_posix(),
                             "status": "selected" if pkg["name"] in selected else
                             "excluded" if pkg["name"] in names else "non_cdylib"}
               for pkg in metadata["packages"] if pkg["id"] in metadata["workspace_members"]}
    targets = [(pkg, target) for pkg, target in targets if pkg["name"] in selected]
    versions = doctor(root, only={"stellar", "charon", "aeneas"})
    toolchains = sdk_versions.installed_toolchains()
    require(all(tool["ok"] for tool in versions.values()),
            "scan requires Stellar CLI and the pinned Charon and Aeneas versions; run srbl doctor")
    shim = bridge_paths(args.soroban_lean)[1] if args.soroban_lean else None
    adapters = []
    for manifest_path in args.adapter:
        path = (requested / manifest_path).resolve()
        adapter_root, manifest = load(path)
        require(manifest.get("package") in selected, f"adapter must name a scanned package: {path}")
        adapters.append((path, adapter_root, manifest))

    commit = commit_info(root)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    packages = {}
    pending = []
    for pkg, target in targets:
        name = pkg["name"]
        project = project_paths(metadata, pkg, target, flags[name])
        report = {"builds": [], "attempts": [], "endpoints": [], "blockers": [], "project": project}
        packages[name] = report
        try:
            require(initial_lock, f"missing Cargo.lock at {lockfile}")
            selection = sdk_versions.package_selection(lockfile, name, toolchains)
            report["sdk_selection"] = selection
            tool = selection.get("toolchain")
            if tool and tool["installed"] is False:
                report["blockers"].append(dict(
                    kind="toolchain", detail=f"Rust {tool['rustc']} for SDK {', '.join(selection['sdk'])} is not installed",
                    recovery=f"rustup toolchain install {tool['rustc']} --target {tool['target']}"))
            report["toolchain_applied"] = tool["applied"] if tool else None
            resolve_project(root, name, project, args.timeout, env=_build_env(report))
        except (CheckError, OSError, subprocess.TimeoutExpired) as error:
            report.update(status="build_failed", error=str(error))
            report["blockers"].append(blocker("dependencies", str(error)))
            continue
        # Stellar CLI 30 reads <package>.wasm even when Cargo wrote <lib>.wasm.
        # Never inspect a potentially stale package artifact in this case.
        if target["name"] != name.replace("-", "_"):
            report.update(status="build_failed", error=f"custom cdylib target {target['name']} for {name}")
            report["blockers"].append(dict(kind="lib_name", detail=report["error"],
                recovery="Align [lib].name with the normalized package name for stellar contract build."))
            continue
        if project["wasm"] is None:
            report["blockers"].append(dict(kind="external_target",
                recovery="Unset CARGO_TARGET_DIR or configure an in-workspace target path for the manifest."))
        if flags[name]:
            report["blockers"].append(dict(kind="verification_features",
                recovery="Confirm selected features in the audit and production build before using a v1 manifest."))
        pending.append((pkg, target))
    # contractimport! reads sibling Wasm at compile time. Build those inputs
    # first, at the referenced path, and pin every file that exists.
    built_imports = {}
    ready = []
    for pkg, target in pending:
        name = pkg["name"]
        report = packages[name]
        directory = out / name
        directory.mkdir(exist_ok=True)
        try:
            rows, failures = contract_imports.prepare(
                metadata, pkg, target,
                lambda stage, argv: scan_stage(stage, argv, root, directory, args.timeout,
                                               env=_build_env(report)), built_imports)
        except (OSError, CheckError, ValueError) as error:
            rows, failures = [], [dict(importer=name, detail=str(error))]
        report["contract_imports"] = rows
        for row in rows:
            if row.get("origin") == "unreproduced":
                report["blockers"].append(dict(
                    kind="contract_import_unreproduced", detail=f"{row['file']}:{row['line']} {row['path']}",
                    recovery="This existing file is hashed but not rebuilt; the scan cannot show where it "
                             "came from. Remove it or build it reproducibly before relying on the importer."))
        if failures:
            report.update(status="build_failed", error="contractimport inputs unavailable")
            for row in failures:
                build = row.get("build", {})
                report["blockers"].append(dict(
                    kind="contract_import",
                    detail=(f"{row['importer']} {row.get('file')}:{row.get('line')} {row.get('literal')!r}: "
                            f"{row.get('kind', 'error')}" + (f" ({row['detail']})" if row.get("detail") else "")),
                    recovery="Build the imported contract at exactly the referenced path and target, "
                             "or correct the contractimport! path.",
                    **({"log": build["log"]} if build.get("log") else {})))
            continue
        ready.append((pkg, target))
    use_cache = scan_cache.enabled(args)
    cache_keys, cache_hits = {}, set()
    wasm_pending = []
    for pkg, target in ready:
        name = pkg["name"]
        report = packages[name]
        if use_cache:
            key = scan_cache.package_key(
                root, metadata, pkg, flags=flags[name], toolchain=report.get("toolchain_applied"),
                versions=versions, initial_lock=initial_lock, shim=shim,
                strict_preflight=getattr(args, "strict_preflight", False),
                lazy_aeneas=getattr(args, "lazy_aeneas", False),
                endpoints=endpoint_filter, contract_imports=report.get("contract_imports", ()))
            cache_keys[name] = key
            cached = scan_cache.restore(key, out / name)
            if cached is not None:
                packages[name] = cached
                cache_hits.add(name)
                continue
        wasm_pending.append((pkg, target))
    pending = wasm_pending
    while pending:
        retry = []
        for pkg, target in pending:
            name = pkg["name"]
            report = packages[name]
            directory = out / name
            directory.mkdir(exist_ok=True)
            triple = report["project"].get("target") or "wasm32v1-none"
            if triple == "wasm32-unknown-unknown":
                build_cmd = [
                    "cargo", "build", "--manifest-path", contract, "--package", name,
                    "--locked", "--offline", "--lib", "--release", "--target", triple, *flags[name],
                ]
            else:
                build_cmd = [
                    "stellar", "contract", "build", "--manifest-path", contract, "--package", name,
                    "--locked", "--optimize=false", "--out-dir", directory, *flags[name],
                ]
            build = scan_stage(
                f"wasm-{len(report['builds']) + 1}",
                build_cmd,
                root,
                directory,
                args.timeout,
                env=_build_env(report),
            )
            report["builds"].append(build)
            if build["status"] != "passed":
                retry.append((pkg, target))
                continue
            try:
                contract_imports.recheck(report["contract_imports"], root)
            except CheckError as error:
                report.update(status="build_failed", error=str(error))
                report["blockers"].append(dict(kind="contract_import", detail=str(error),
                                               recovery="Repeat the scan without concurrent builds."))
                continue
            crate_ident = target["name"].replace("-", "_")
            wasm = directory / (crate_ident + ".wasm")
            if triple == "wasm32-unknown-unknown" and not wasm.is_file():
                built_wasm = Path(report["project"]["target_directory"]) / triple / "release" / (crate_ident + ".wasm")
                if built_wasm.is_file():
                    shutil.copy2(built_wasm, wasm)
            try:
                endpoints = inventory(wasm)
                if endpoint_filter:
                    endpoints = [item for item in endpoints if item["name"] in endpoint_filter]
                report["wasm"] = {"path": str(wasm), "sha256": digest(wasm)}
            except (OSError, CheckError, ValueError) as error:
                report.update(status="interface_unavailable", error=str(error))
                report["blockers"].append(blocker("interface", str(error)))
                continue
            report["status"] = "discovered"
            report["endpoints"] = [{"name": item["name"], "abi": item, "status": "adapter_required",
                                    "evidence": [], "diagnostics": []} for item in endpoints]
        if len(retry) == len(pending):
            for pkg, _ in retry:
                report = packages[pkg["name"]]
                report["status"] = "build_failed"
                build = report["builds"][-1]
                detail = "\n".join(build["diagnostics"]) or build["error"]
                report["blockers"].append(blocker("build", detail, build["log"]))
                unread = contract_imports.explain(report["contract_imports"])
                if unread:
                    report["blockers"].append(dict(kind="contract_import", detail="\n".join(unread),
                        recovery="The build may need these contractimport! inputs; build or commit them."))
            break
        pending = retry

    apply = _apply_attempt

    compatibility = {}
    for pkg, target in targets:
        name = pkg["name"]
        report = packages[name]
        if name in cache_hits or report["status"] != "discovered" or not report["endpoints"]:
            continue
        directory = out / name
        cargo_args = ["--locked", "--package", name, "--lib", *flags[name]]
        if getattr(args, "strict_preflight", False):
            report["dependency_preflight"] = dependency_preflight(
                root, directory / "preflight", args.timeout, cargo_args)
        # Translate workspace-member dependency crates (e.g. a shared `common`) with
        # bodies in the full native inventory, so cross-crate helpers are not opaque.
        included = member_dependency_crates(metadata, pkg)
        attempt, functions = scan_extract("native", root, directory / "native", args.timeout, cargo_args,
                                          includes=included)
        attempt["included_crates"] = included
        apply(report, attempt, functions)
        if scan_ethnum_error(attempt):
            if not compatibility:
                try:
                    override, evidence = scan_ethnum_compatibility(root, out / "compatibility", args.timeout)
                    compatibility = {"args": override, "evidence": evidence}
                except (CheckError, OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
                    compatibility = {"error": str(error)}
            if "args" in compatibility:
                cargo_args.extend(compatibility["args"])
                attempt, functions = scan_extract("native", root, directory / "native-compatible", args.timeout,
                                                  cargo_args, includes=included)
                attempt["included_crates"] = included
                attempt["compatibility"] = compatibility["evidence"]
                apply(report, attempt, functions)
            else:
                report["attempts"].append({"mode": "native", "status": "compatibility_unavailable",
                                           "error": compatibility["error"]})
        # Keep SDK-generated dispatcher targets visible even when Aeneas failed.
        # Candidates are not translation evidence without the linked Lean body.
        roots_by_endpoint = {}
        for row in report["endpoints"]:
            roots = scan_dispatched_roots(row["name"], functions)
            row["generated_roots"] = [
                {key: fn[key] for key in ("path", "file", "line", "local", "body_available")}
                for fn in roots]
            if row["status"] == "adapter_required":
                roots_by_endpoint[row["name"]] = roots
        external = {name: roots[0]["path"] for name, roots in roots_by_endpoint.items()
                    if len(roots) == 1 and not roots[0]["local"]}
        body_roots = {name: roots[0] for name, roots in roots_by_endpoint.items()
                      if len(roots) == 1 and roots[0]["local"] and roots[0].get("selector")}
        if external:
            selectors = sorted({fn["path"] for endpoint in external for fn in scan_dispatchers(endpoint, functions)})
            dependencies, dep_functions = scan_extract("native", root, directory / "dependency-endpoints", args.timeout,
                                                       cargo_args, start_from=selectors, includes=sorted(set(external.values())))
            dependencies["included_roots"] = external
            if "compatibility" in attempt:
                dependencies["compatibility"] = attempt["compatibility"]
            apply(report, dependencies, dep_functions, endpoints=external)
        if getattr(args, "lazy_aeneas", False) and (attempt["status"] == "failed" or external):
            report["lazy_aeneas"] = dict(cargo_args=cargo_args, directory=str(directory))
        elif (attempt["status"] == "failed" or external) and functions:
            _retry_package_endpoints(report, root, directory, metadata, args.timeout,
                                     cargo_args, attempt, functions, body_roots, external)
        if shim and any(row["status"] == "adapter_required" for row in report["endpoints"]):
            scratch = directory / "shim"
            unresolved = {row["name"] for row in report["endpoints"] if row["status"] == "adapter_required"}
            try:
                require(not flags[name] and not report["project"]["features"],
                        "automatic shim extraction does not reproduce active Cargo features")
                manifest = shim_cargo_file(
                    pkg,
                    Path(target["src_path"]),
                    shim,
                    scratch,
                    active_features=report["project"].get("features") or (),
                )
                scratch.mkdir()
                shim_source, dep_overrides = prepare_shim_sources(
                    pkg, Path(target["src_path"]), scratch, shim=shim, timeout=args.timeout
                )
                if dep_overrides or shim_source != Path(target["src_path"]).resolve():
                    manifest = shim_cargo_file(
                        pkg,
                        shim_source,
                        shim,
                        scratch,
                        active_features=report["project"].get("features") or (),
                        dep_overrides=dep_overrides,
                    )
                (scratch / "Cargo.toml").write_text(manifest)
            except (CheckError, OSError, subprocess.TimeoutExpired) as error:
                apply(report, {"mode": "shim", "status": "unavailable", "error": str(error)}, [], endpoints=unresolved)
            else:
                apply(report, *scan_extract("shim", scratch, scratch, args.timeout), endpoints=unresolved)
        if use_cache and name in cache_keys:
            scan_cache.store(cache_keys[name], directory, report)

    for index, (path, adapter_root, manifest) in enumerate(adapters):
        name = manifest["package"]
        report = packages[name]
        if report["status"] != "discovered":
            continue
        directory = out / name / f"adapter-{index + 1}"
        cargo = project_path(adapter_root, manifest["audit"])
        attempt, functions = scan_extract("adapter", cargo.parent, directory, args.timeout,
                                          settings=manifest)
        attempt["manifest"] = str(path)
        attempt["manifest_sha256"] = digest(path)
        attempt["audit_sha256"] = digest(cargo) if cargo.is_file() else None
        attempt["assumptions"] = manifest["assumptions"]
        apply(report, attempt, functions, endpoints={endpoint for prop in manifest["properties"]
                                                    for endpoint in prop["endpoints"]})

    counts = dict.fromkeys(("translated", "translated_with_shim", "translated_with_adapter", "adapter_required"), 0)
    for report in packages.values():
        for row in report["endpoints"]:
            counts[row["status"]] += 1
            row["blockers"] = []
            if row["status"] == "adapter_required":
                for diagnostic in row["diagnostics"]:
                    row["blockers"].append(blocker(diagnostic.get("stage") or "root",
                                                   diagnostic.get("reason") or "translation unavailable",
                                                   diagnostic.get("log")))
    path = out / "report.json"
    final_lock = digest(lockfile) if lockfile.is_file() else None
    status = "completed" if all(pkg["status"] == "discovered" for pkg in packages.values()) else "incomplete_inventory"
    if final_lock != initial_lock:
        status = "lockfile_changed"
    failed = sum(pkg["status"] != "discovered" for pkg in packages.values())
    package_counts = dict(members=len(members), contracts=len(names), selected=len(packages),
                          discovered=len(packages) - failed, failed=failed)
    result = {"status": status, "workspace": str(root), "revision": commit,
              "members": members, "package_counts": package_counts,
              "lockfile": {"path": str(lockfile), "before_sha256": initial_lock, "after_sha256": final_lock},
              "counts": counts, "packages": packages, "report": str(path)}
    write_json(path, result)
    return result
