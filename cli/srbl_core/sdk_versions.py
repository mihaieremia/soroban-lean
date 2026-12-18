"""Per-package Soroban SDK version detection, toolchain selection and semantics disposition.

Detection reads the resolved `soroban-sdk` and `soroban-env-host` versions that a contract
package reaches in `Cargo.lock`. Selection maps the SDK line (major version) to an entry in
`sdk_lines.json`: the verified Rust toolchain for `stellar contract build`, and a semantics
disposition:

* `modeled`: the SDK and host versions are the ones the Lean models, shim and host catalog
  describe (line 30).
* `substituted`: a known line without matching semantics. Claims use the SDK 30 models and
  carry an explicit assumption naming the detected versions.
* `unsupported`: an unknown line, several SDK versions in one package, or no SDK at all. Claims
  carry an explicit unsupported disposition and assumption.

Nothing here certifies production host behavior. That stays an assumption for every line.
"""
from contextlib import contextmanager
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import subprocess

TABLE = Path(__file__).with_name("sdk_lines.json")
HOST_ASSUMPTION = "Production Soroban host behavior is assumed to match the modeled host; no host certificate is used."


@lru_cache(maxsize=None)
def table():
    data = json.loads(TABLE.read_text())
    assert data["format"] == "srbl-sdk-lines-v1"
    return data


def parse_lock(text):
    """Return Cargo.lock packages as dicts with name, version, source and dependency strings."""
    packages, current, in_deps = [], None, False
    for raw in text.splitlines():
        line = raw.strip()
        if line == "[[package]]":
            current = dict(name=None, version=None, source=None, dependencies=[])
            packages.append(current)
            in_deps = False
        elif line.startswith("[") and line != "[[package]]" and not in_deps:
            current = None
        elif current is None:
            continue
        elif in_deps:
            if line == "]":
                in_deps = False
            elif line.startswith('"'):
                current["dependencies"].append(line.strip('",'))
        else:
            m = re.fullmatch(r'(name|version|source) = "(.*)"', line)
            if m:
                current[m[1]] = m[2]
            elif line.startswith("dependencies = ["):
                in_deps = not line.endswith("]")
                if not in_deps:
                    current["dependencies"].extend(re.findall(r'"([^"]+)"', line))
    return [p for p in packages if p["name"] and p["version"]]


def _resolver(packages):
    by_name = {}
    for index, package in enumerate(packages):
        by_name.setdefault(package["name"], []).append(index)

    def resolve(dependency):
        parts = dependency.split(" ")
        candidates = by_name.get(parts[0], [])
        if len(parts) > 1:
            candidates = [i for i in candidates if packages[i]["version"] == parts[1]]
        if len(parts) > 2:
            source = parts[2].strip("()")
            candidates = [i for i in candidates if packages[i]["source"] == source]
        return candidates[0] if len(candidates) == 1 else None
    return by_name, resolve


def _reach(packages, resolve, start):
    seen, stack = set(), list(start)
    while stack:
        index = stack.pop()
        if index in seen:
            continue
        seen.add(index)
        stack.extend(i for d in packages[index]["dependencies"] if (i := resolve(d)) is not None)
    return seen


def detect(lockfile, package):
    """Resolved SDK and host versions reachable from a workspace package in Cargo.lock."""
    packages = parse_lock(Path(lockfile).read_text())
    by_name, resolve = _resolver(packages)
    roots = [i for i in by_name.get(package, []) if packages[i]["source"] is None]
    if not roots:
        return dict(package=package, lockfile=str(lockfile), sdk=[], host=[], guest=[],
                    diagnostics=[f"{package} is not a workspace package in Cargo.lock"])
    closure = _reach(packages, resolve, roots)
    sdk = sorted({packages[i]["version"] for i in closure if packages[i]["name"] == "soroban-sdk"})
    sdk_nodes = [i for i in closure if packages[i]["name"] == "soroban-sdk"]
    paired = _reach(packages, resolve, sdk_nodes)

    def versions(name, scope):
        return sorted({packages[i]["version"] for i in scope if packages[i]["name"] == name})
    return dict(package=package, lockfile=str(lockfile), sdk=sdk,
                host=versions("soroban-env-host", paired), guest=versions("soroban-env-guest", paired),
                diagnostics=[])


def installed_toolchains():
    """Installed rustup toolchains mapped to their `rustc --version` output (None if rustup is absent)."""
    try:
        out = subprocess.run(["rustup", "toolchain", "list"], capture_output=True, text=True,
                             timeout=60).stdout
    except (OSError, subprocess.TimeoutExpired):
        return None
    result = {}
    for line in out.splitlines():
        if not line.strip():
            continue
        name = line.split()[0]
        try:
            version = subprocess.run(["rustc", f"+{name}", "--version"], capture_output=True, text=True,
                                     timeout=60).stdout.strip()
        except (OSError, subprocess.TimeoutExpired):
            version = ""
        result[name] = version
    return result


def resolve_toolchain(rustc, toolchains):
    """The installed toolchain for a pinned compiler version (exact name first, then by version)."""
    if toolchains is None:
        return None
    versions = toolchains if isinstance(toolchains, dict) else {name: "" for name in toolchains}
    for name in sorted(versions):
        if name == rustc or name.startswith((rustc + "-", rustc + ".")):
            return name
    for name, version in sorted(versions.items()):
        # Released compilers only: "rustc 1.100.1 (hash date)", never -nightly or -beta builds.
        if re.match(r"rustc " + re.escape(rustc) + r"(?:\.\d+)* \(", version):
            return name
    return None


def select(detection, toolchains=()):
    """Map a detection to a line, toolchain and semantics disposition (fail-closed)."""
    lines = table()["lines"]
    sdk, host = detection["sdk"], detection["host"]
    base = dict(sdk=sdk, host=host, guest=detection.get("guest", []), lockfile=detection.get("lockfile"))
    if len(sdk) != 1:
        reason = "no soroban-sdk in Cargo.lock" if not sdk else f"several soroban-sdk versions {', '.join(sdk)}"
        return dict(base, line=None, semantics="unsupported", toolchain=None,
                    reason=reason, assumption=assumption(dict(base, semantics="unsupported", reason=reason)))
    version = sdk[0]
    line = version.split(".")[0]
    entry = lines.get(line)
    if entry is None:
        reason = f"SDK line {line} has no verified toolchain or semantics"
        return dict(base, line=line, semantics="unsupported", toolchain=None, reason=reason,
                    assumption=assumption(dict(base, semantics="unsupported", reason=reason)))
    semantics = entry["semantics"]
    reason = None
    if semantics == "modeled" and (version not in entry["sdk"] or not host or
                                   any(h not in entry["host"] for h in host)):
        semantics = "substituted"
        reason = (f"SDK {version} / host {', '.join(host) or 'unresolved'} differs from the modeled "
                  f"SDK {', '.join(entry['sdk'])} / host {', '.join(entry['host'])}")
    elif semantics != "modeled":
        reason = f"SDK {version} (protocol {entry['protocol']}) semantics are not modeled"
    name = resolve_toolchain(entry["toolchain"]["rustc"], toolchains)
    tool = dict(entry["toolchain"], installed=None if toolchains is None else name is not None,
                applied=name, env={"RUSTUP_TOOLCHAIN": name} if name else {})
    if version not in entry["sdk"]:
        tool["verified"] = False
        tool["reason"] = f"{tool['reason']}; verified for SDK {', '.join(entry['sdk'])}, not {version}"
    else:
        tool["verified"] = True
    row = dict(base, line=line, protocol=entry["protocol"], semantics=semantics, toolchain=tool,
               reason=reason, models=lines[table()["modeled_line"]].get("models", {}))
    row["assumption"] = assumption(row)
    return row


def assumption(row):
    """The per-claim assumption text for a non-modeled package, or None."""
    if row["semantics"] == "modeled":
        return None
    sdk = ", ".join(row["sdk"]) or "none"
    host = ", ".join(row["host"]) or "unresolved"
    if row["semantics"] == "unsupported":
        return (f"SDK {sdk} (host {host}) is unsupported: {row['reason']}. Claims use the SDK 30.0.0 / "
                f"protocol 30 models without a verified toolchain or matching semantics.")
    return (f"SDK {sdk} semantics not modeled; claims use SDK 30.0.0 / host 30.0.1 (protocol 30) models "
            f"under the assumption that every SDK and host behavior they rely on is unchanged from "
            f"SDK {sdk} / host {host} (protocol {row.get('protocol')}).")


def package_selection(lockfile, package, toolchains=None):
    detection = detect(lockfile, package)
    row = select(detection, installed_toolchains() if toolchains is None else toolchains)
    row["diagnostics"] = detection["diagnostics"]
    return row


def build_env(selection, override=None):
    """Environment for stellar contract build: the selected toolchain overrides rust-toolchain files."""
    env = dict(os.environ, RUSTC_WRAPPER="")
    if override:
        env["RUSTUP_TOOLCHAIN"] = override
    elif selection and selection.get("toolchain"):
        env.update(selection["toolchain"]["env"])
    return env


@contextmanager
def toolchain(applied):
    """Run Cargo/rustc subprocesses of this process under the package's selected toolchain."""
    if not applied:
        yield
        return
    previous = os.environ.get("RUSTUP_TOOLCHAIN")
    os.environ["RUSTUP_TOOLCHAIN"] = applied
    try:
        yield
    finally:
        if previous is None:
            os.environ.pop("RUSTUP_TOOLCHAIN", None)
        else:
            os.environ["RUSTUP_TOOLCHAIN"] = previous


def summary(scan):
    """Per-package view for reports."""
    rows = {}
    for name, package in scan.get("packages", {}).items():
        sel = package.get("sdk_selection")
        if not sel:
            continue
        rows[name] = dict(sdk=sel["sdk"], host=sel["host"], line=sel.get("line"),
                          semantics=sel["semantics"], reason=sel.get("reason"),
                          toolchain=(sel.get("toolchain") or {}).get("rustc"),
                          target=(sel.get("toolchain") or {}).get("target"),
                          toolchain_applied=package.get("toolchain_applied"),
                          assumption=sel.get("assumption"))
    return rows


def annotate(report, scan):
    """Attach the disposition to the run and to every affected claim."""
    rows = summary(scan)
    report["sdk_semantics"] = dict(packages=rows, host_assumption=HOST_ASSUMPTION,
                                   modeled_line=table()["modeled_line"])
    affected = {name: row for name, row in rows.items() if row["semantics"] != "modeled"}
    for text in [row["assumption"] for row in affected.values()] + [HOST_ASSUMPTION]:
        if text and text not in report["assumptions"]:
            report["assumptions"].append(text)
    for row in [*report.get("obligations", []), *report.get("repository", {}).get("inferences", [])]:
        names = sorted({target.split("::")[0] for target in row.get("entrypoints", [])})
        hits = [(name, affected[name]) for name in names if name in affected]
        row["sdk_semantics"] = [dict(package=name, sdk=rows[name]["sdk"], semantics=rows[name]["semantics"])
                                for name in names if name in rows]
        for name, sel in hits:
            if sel["assumption"] not in row.setdefault("assumptions", []):
                row["assumptions"].append(sel["assumption"])
    return report["sdk_semantics"]
