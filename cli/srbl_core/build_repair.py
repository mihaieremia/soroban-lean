"""Bounded recovery on fresh copies of trusted, locked Cargo workspaces.

The provider can choose only predefined actions. There is deliberately no
interface for edits, shell commands, custom compiler flags or new axioms.
Recovered means that the retried stage ran, never that a property holds.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from .evidence import fingerprint
from . import diverging_calls
from .execution import CheckError, digest, require, run, write_json
from .extraction import call_graph, link_sources
from .project import contract_targets, detect_wasm_target
from .scan import scan_extract


_FAILURES = (CheckError, OSError, subprocess.TimeoutExpired, ValueError)
_IGNORE = {".git", ".srbl", "target"}


def classify(stage, diagnostics):
    require(stage in ("build", "translate"), "expected build or translate stage")
    text = str(diagnostics).lower()
    for kind, pattern in (
        ("changed_lock", r"lockfile_changed|lock file .*needs to be updated|missing cargo.lock|"
                         r"cannot update .*cargo.lock|lockfile .*needs to be updated"),
        ("changed_semantics", r"unverified rewrite|source span|translations disagree|"
                              r"unsupported external types|unresolved dependencies|"
                              r"external function bindings required|overflow-checks|unknown features"),
        ("cache_miss", r"no matching package|failed to download|failed to fetch"),
        ("missing_target", r"target may not be installed|can't find crate for .core."),
        ("generated_wasm", r"generated_wasm|(?:no such file|couldn't read).*\.wasm|"
                           r"\.wasm.*(?:no such file|not found)"),
        ("timeout", r"timed out|timeout"),
        ("target_artifact", r"file exists|not a directory|stale|corrupt|failed to (?:create|open|remove)"),
    ):
        if re.search(pattern, text):
            return kind
    return stage


def _snapshot(root, out):
    """Cover bytes and permissions, including helper files read by build scripts."""
    files = {}

    def walk(directory):
        for path in sorted(directory.iterdir()):
            if path == out or (directory == root and path.name in _IGNORE):
                continue
            require(not path.is_symlink(), f"repair cannot relocate symlink {path.relative_to(root)}")
            if path.is_dir():
                walk(path)
            else:
                require(path.is_file(), "workspace contains a non-file input")
                files[path.relative_to(root).as_posix()] = [digest(path), path.stat().st_mode]
    walk(root)
    require({"Cargo.toml", "Cargo.lock"} <= files.keys(), "repair requires a locked Cargo workspace")
    return files


def _copy(root, dest, files):
    dest.mkdir(parents=True)
    for name in files:
        (dest / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(root / name, dest / name)


def _prebuild(root, log, diagnostics, timeout):
    """Generate an explicitly missing sibling import from its own locked sources."""
    hits = set(
        re.findall(
            r"target/(wasm32v1-none|wasm32-unknown-unknown)/(release|optimized)/([A-Za-z_0-9]+)\.wasm\b",
            diagnostics,
        )
    )
    require(len(hits) == 1, "need one unambiguous generated Wasm path")
    (triple, profile, name), = hits
    meta = json.loads(
        run(
            ["cargo", "metadata", "--locked", "--offline", "--no-deps", "--format-version", "1"],
            root,
            env=dict(os.environ, RUSTC_WRAPPER=""),
            timeout=timeout,
        )
    )
    matches = [pkg for pkg, target in contract_targets(meta) if target["name"].replace("-", "_") == name]
    require(
        len(matches) == 1 and Path(matches[0]["manifest_path"]).resolve().is_relative_to(root),
        "missing Wasm has no unique workspace cdylib",
    )
    package = matches[0]["name"]
    has_sdk = any(dep["name"] == "soroban-sdk" for dep in matches[0].get("dependencies", []))
    target_triple = triple or detect_wasm_target(meta, package=matches[0])
    # SDK 23+ uses stellar contract build; SDK <= 22 uses cargo build --target wasm32-unknown-unknown (or stellar optimize).
    if has_sdk and target_triple == "wasm32v1-none":
        optimize_flag = "--optimize=true" if profile == "optimized" else "--optimize=false"
        command = ["stellar", "contract", "build", "--package", package, "--locked", optimize_flag]
    elif has_sdk and profile == "optimized":
        command = ["stellar", "contract", "build", "--package", package, "--locked", "--optimize=true"]
    else:
        command = [
            "cargo",
            "build",
            "--package",
            package,
            "--locked",
            "--offline",
            "--lib",
            "--release",
            "--target",
            target_triple,
        ]
    env = dict(os.environ, CARGO_NET_OFFLINE="true", CARGO_TARGET_DIR=str(root / "target"), RUSTC_WRAPPER="")
    run(command, root, log, env=env, timeout=timeout)
    artifact = root / "target" / target_triple / profile / (name + ".wasm")
    if not artifact.is_file() and profile == "optimized":
        release_artifact = root / "target" / target_triple / "release" / (name + ".wasm")
        if release_artifact.is_file():
            artifact = release_artifact
    require(artifact.is_file(), "failed to materialize the missing Wasm import")
    return dict(
        package=package,
        builder=command[0],
        target=target_triple,
        artifact=artifact.relative_to(root).as_posix(),
        sha256=digest(artifact),
    )


def _choose(stage, kind, choices, router):
    if router is None or (getattr(router, "provider", None) == "offline" and router.summary()["origin"] == "offline"):
        return choices[0]
    # Do not forward source files, paths or arbitrary text from build logs.
    packet = dict(instruction='Pick one allowed recovery action. Return only {"action":"<choice>"}.',
                  stage=stage, failure=kind, choices=[*choices, "abstain"])
    response = router.request("build_repair", packet)
    require(isinstance(response, dict) and set(response) == {"action"}
            and response["action"] in packet["choices"], "unverified repair proposal rejected")
    require(response["action"] != "abstain", "provider abstained from repair")
    return response["action"]


def recover(workspace, out, *, stage, diagnostics, retry, router=None, attempts=2, timeout=300, scope=None):
    """Call retry(copy_path) with fresh inputs. Use copy_path.parent for build logs.

    A retry may raise CheckError or return an exit code, a stage report or a
    caller-defined result. The latter is returned in memory, outside repair.json.
    """
    require(type(attempts) is int and attempts > 0, "expected positive repair attempts")
    require(type(timeout) is int and timeout > 0, "expected positive timeout")
    root, out = Path(workspace).resolve(), Path(out).resolve()
    kind = classify(stage, diagnostics)
    if scope is not None:
        require(stage == "translate" and re.fullmatch(r"[a-zA-Z_]\w*(?:::[a-zA-Z_]\w*)+", scope),
                "expected an exact Rust path")
    out.mkdir(parents=True)
    report = dict(format="srbl-repair-v1", stage=stage, status="open", kind=kind,
                  workspace=None, attempts=[], diagnostics=[str(diagnostics)[:2048]])
    result = None
    try:
        require(kind not in ("changed_lock", "changed_semantics", "cache_miss", "missing_target"),
                f"no source-preserving recovery for {kind}")
        inputs = _snapshot(root, out)
        report["inputs_sha256"] = fingerprint(inputs)
        choices = ["fresh-target"] if scope is None else ["scope-root"]
        if scope is not None:
            report["scope"] = scope
        if kind == "generated_wasm" and stage == "build":
            choices.insert(0, "build-import")
        for index in range(attempts):
            action = _choose(stage, kind, choices, router)
            entry = dict(action=action, status="failed")
            report["attempts"].append(entry)
            copy = out / f"attempt-{index + 1}" / "workspace"
            _copy(root, copy, inputs)
            require(_snapshot(copy, out) == inputs, "input copy differs from original")
            try:
                if action == "build-import":
                    entry["generated"] = _prebuild(copy, copy.parent / "import.log", str(diagnostics), timeout)
                value = retry(copy)
                if isinstance(value, dict):
                    require(value.get("status") in ("completed", "generated", "passed", "refuted",
                                                    "proved_under_assumptions", "checked_under_adapter"),
                            "retry returned " + str(value.get("status")))
                elif type(value) is int:
                    require(value == 0, f"retry exited {value}")
                elif value is False:
                    raise CheckError("retry returned failure")
            except _FAILURES as error:
                entry["error"] = str(error)[:2048]
                report["diagnostics"].append(entry["error"])
            finally:
                require(_snapshot(root, out) == inputs, "original workspace changed during recovery")
                require(_snapshot(copy, out) == inputs, "recovery changed workspace inputs")
            if "error" not in entry:
                if scope is not None:
                    entry["translation_sha256"] = digest(copy.parent / "translation.json")
                entry["status"] = "passed"
                report.update(status="recovered", workspace=str(copy))
                result = value
                break
            if len(choices) > 1:
                choices.remove(action)
            elif classify(stage, entry["error"]) != "timeout":
                break
    except _FAILURES as error:
        report["diagnostics"].append(str(error)[:2048])
    write_json(out / "repair.json", report)
    return dict(report, result=result)


def _closure(functions, root, linked):
    entries = [f for f in functions if f["local"] and f["public"] and f["path"] == root]
    require(len(entries) == 1, "expected one local public translation root")
    graph = call_graph(functions, entries)
    require(not any(graph[k] for k in ("body_unavailable", "unresolved_calls", "missing_function_ids")),
            "unresolved dependencies in scoped translation")
    rows = graph["reachable_static_functions"]
    keys = {f["id"]: (f["path"], f["file"], fingerprint(f["span"])) for f in rows}
    require(len(set(keys.values())) == len(rows), "ambiguous source identity")
    for f in rows:
        require(f["file"] and all(f["span"].values()), "missing source location")
        if linked:
            require(len(f["lean_candidates"]) == 1, "expected one linked definition for every call")
    return sorted((keys[f["id"]], sorted(keys[c] for c in f["calls"])) for f in rows)


def recover_translation(workspace, out, *, package, root, timeout=300, router=None):
    """Retry a failed whole-crate Aeneas run at an exact public Rust path.

    Keep the scoped result separate from the full scan. This checks only
    translation coverage for the requested function, never dispatcher identity.
    """
    require(re.fullmatch(r"[a-zA-Z_0-9][a-zA-Z_0-9-]*", package), "expected a package name")

    def retry(copy):
        args = ["--locked", "--offline", "--lib", "--package", package]
        full, functions = scan_extract("native", copy, copy.parent / "full", timeout, args)
        require(full["status"] == "failed" and full["stages"][-1]["stage"] == "aeneas" and functions,
                "whole-crate failure did not leave a usable Charon inventory")
        original = _closure(functions, root, False)
        dest = copy.parent / "scoped"
        scoped, _ = scan_extract("native", copy, dest, timeout, args, start_from=root)
        require(scoped["status"] == "generated", "scoped extraction failed")
        linked = link_sources(dest / "contract.llbc", Path(scoped["lean"]), full_span=True)
        require(original == _closure(linked, root, True), "scoped extraction changed the call graph")
        diverging_calls.recorded(copy.parent / "full/contract.llbc")
        evidence = dict(status="generated", scope=root, correspondence="open",
                        closure_sha256=fingerprint(original),
                        original_llbc_sha256=digest(copy.parent / "full/contract.llbc"),
                        full=full, scoped=scoped)
        diverging_calls.merge(evidence, dest / "contract.llbc")
        write_json(copy.parent / "translation.json", evidence)
        return evidence

    return recover(workspace, out, stage="translate", diagnostics="whole-crate Aeneas failure",
                   retry=retry, attempts=1, router=router, timeout=timeout, scope=root)
