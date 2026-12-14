"""Check Rust 1.100 rustdoc fingerprints and example adapters. Add --scan for live extraction."""
import argparse
import difflib
import hashlib
import html
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BRIDGE = ROOT / "aeneas-bridge/rust/Cargo.toml"
BASELINE = ROOT / "baseline/rust.json"


def run(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True)


def packages(manifest):
    return json.loads(run("cargo", "metadata", "--no-deps", "--format-version", "1",
                          "--manifest-path", manifest))["packages"]


def rustdoc(package, doc):
    # Compare rendered declarations, including macro-generated methods, independent of source lines.
    folder = doc / package["targets"][0]["name"]
    rows, macros = [], []
    for page in sorted(folder.rglob("*.html")):
        if page.name.startswith(("attr.", "macro.")):
            macros.append(page.stem.rstrip("!"))
        for fragment in re.findall(r'<(?:pre class="rust item-decl"|h[34] class="code-header")>'
                                   r'(.*?)</(?:pre|h[34])>', page.read_text(), re.S):
            text = html.unescape(re.sub(r"<[^>]*>", "", fragment))
            rows.append(f"{page.relative_to(folder)} {' '.join(text.split())}")
    if package["name"] == "soroban-sdk-aeneas-shim":
        # Verify every additive signature, then check the exact historical
        # multiset, including duplicate impl headers, against the v1 digest.
        for header in (BRIDGE.parent / "collection-headers.txt").read_text().splitlines():
            if header not in rows:
                raise ValueError(f"Missing collection SDK declaration: {header}")
            rows.remove(header)
    if not rows:
        raise ValueError(f"No rustdoc declarations under {folder}")
    return {"source": str(Path(package["manifest_path"]).parent.relative_to(ROOT) / "src/lib.rs"),
            "version": package["version"], "features": package["features"], "macros": sorted(set(macros)),
            "rendered_headers": len(rows),
            "sha256": hashlib.sha256("\n".join(sorted(rows)).encode()).hexdigest()}


def example(name, scratch, scan):
    project = ROOT / "examples" / name
    contract, = packages(project / "contract/Cargo.toml")
    audit, = packages(project / "aeneas/Cargo.toml")
    sdk, = [d for d in contract["dependencies"] if d["kind"] is None and d["name"] == "soroban-sdk"]
    adapter, = [d for d in audit["dependencies"] if d["rename"] == "soroban-sdk"]
    module = json.loads((project / "srbl.json").read_text())["module"]
    bindings = {f.name: hashlib.sha256(f.read_bytes()).hexdigest()
                for f in sorted((project / "lean" / module).glob("*External.lean"))}
    result = {"sdk": sdk["req"], "contract_features": contract["features"],
              "audit_features": audit["features"], "adapter": adapter["name"], "bindings": bindings}
    if scan:
        report = json.loads(run(sys.executable, "cli/srbl.py", "scan", "--workspace",
                                project / "contract", "--out", scratch / name, "--json"))
        endpoints = report["packages"][contract["name"]]["endpoints"]
        result["native_opaque_calls"] = {e["name"]: sorted(e["evidence"][0]["opaque_callees"])
                                         for e in endpoints}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true", help="requires the extraction toolchain and example lockfiles")
    args = parser.parse_args()
    baseline = json.loads(BASELINE.read_text())
    run("cargo", "check", "--workspace", "--all-features", "--manifest-path", BRIDGE)
    run(sys.executable, "aeneas-bridge/scripts/test_check_standins.py")
    run("cargo", "test", "--manifest-path", BRIDGE, "-p", "stellar-oz-aeneas-shim")
    run(sys.executable, "aeneas-bridge/scripts/test_guard_macros.py")
    run(sys.executable, "cli/test_srbl.py", "CliTests.test_scan_ethnum_override_copies_only_the_resolved_dependency")
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp)
        run("cargo", "doc", "--workspace", "--no-deps", "--manifest-path", BRIDGE,
            "--target-dir", target)
        current = {"crates": {p["name"]: rustdoc(p, target / "doc") for p in packages(BRIDGE)},
                   "examples": {n: example(n, target, args.scan) for n in ("fee-split", "storage-contract")}}
    expected = baseline["inventory"]
    if not args.scan:
        for record in expected["examples"].values():
            record.pop("native_opaque_calls")
    if expected != current:
        before, after = [json.dumps(x, sort_keys=True, indent=2).splitlines(True) for x in (expected, current)]
        sys.exit("".join(difflib.unified_diff(before, after, "baseline", "current")))
    print("Rust compatibility checks passed", "(live scans)" if args.scan else "(live scans skipped)")


if __name__ == "__main__":
    main()
