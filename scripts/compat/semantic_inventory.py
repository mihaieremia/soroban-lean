"""Generate offline SDK, production host and Lean discovery evidence on trusted sources."""
import argparse
import itertools
import json
from pathlib import Path
import subprocess
import sys

import sdk_inventory as rustdoc

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "cli"))
from srbl_core import sdk_inventory
from srbl_core.execution import CheckError, digest, require, write_json


def matrix(features):
    """Deduplicate Cargo feature closures while retaining every requested selection."""
    require(set(features) == rustdoc.FEATURES, "SDK feature inventory changed")
    configs = {}
    for target in (rustdoc.TARGET, rustdoc.WASM):
        for size in range(len(features)+1):
            for requested in itertools.combinations(sorted(features), size):
                if target == rustdoc.WASM and "testutils" in requested:
                    continue
                actual = set(requested)
                if "hazmat" in actual:
                    actual.update(("hazmat-crypto", "hazmat-address"))
                name = target + "--" + ("+".join(sorted(actual)) or "default")
                config = configs.setdefault(name, dict(target=target, features=sorted(actual), requested=[]))
                config["requested"].append(list(requested))
    return configs


def _anchors(config):
    target = config["target"]
    features = config["features"]
    if not features:
        return "host" if target == rustdoc.TARGET else "guest"
    if set(features) == rustdoc.FEATURES - ({"testutils"} if target == rustdoc.WASM else set()):
        return "host_all" if target == rustdoc.TARGET else "guest_all"


def reindex(folder, api):
    """Check that the denominator still follows from the raw compiler output."""
    target = api["target"]
    features = [] if api["features"] == "default" else api["features"].split(",")
    rustdoc.selection(target, features)
    rustdoc.check_lock((folder / "Cargo.lock").read_bytes())
    raw = (folder / "target" / target / "doc/soroban_sdk.json").read_bytes()
    restored = rustdoc.inventory(json.loads(raw), target, features)
    require(all(api.get(k) == v for k, v in restored.items()), "rustdoc inventory changed")
    require(digest(folder / "Cargo.lock") == api["lock_sha256"]
            and digest(folder / "Cargo.toml") == api["manifest_sha256"]
            and rustdoc.digest(raw) == api["rustdoc_sha256"], "changed compiler inputs")


def sdk_reports(args, source):
    out = args.out
    rows = matrix(source["features"])
    for name, row in rows.items():
        row["status"] = "untested"
    write_json(out / "matrix.json", rows)
    # Share compilation artifacts between configurations within one run.
    # Snapshot each rustdoc document immediately before changing features.
    cache = out / "cargo-target"
    if args.relink:
        previous = json.loads((args.relink / "matrix.json").read_bytes())
    for name, row in rows.items():
        anchor = _anchors(row)
        if args.anchors and not anchor:
            continue
        if args.existing and not anchor:
            continue
        print(name, flush=True)
        try:
            if args.existing or args.relink:
                folder = (args.existing / anchor if args.existing else args.relink / "rustdoc" / name)
                cache = None
                api = json.loads((folder / "inventory.json").read_bytes())
                reindex(folder, api)
            else:
                folder = out / "rustdoc" / name
                lock = args.locks / name / "Cargo.lock" if args.locks else None
                api = rustdoc.build(folder, row["target"], row["requested"][0], lock, cache=cache, jobs=1)
            require(api["resolved_features"] == row["features"] and api["target"] == row["target"],
                    "configuration mismatch")
            if args.relink:
                old_path = args.relink / "sdk" / (name + ".json")
                old = json.loads(old_path.read_bytes())
                require(previous[name]["status"] == "indexed" and digest(old_path) == previous[name]["sha256"]
                        and old["identity"] == previous[name]["identity"], "changed SDK matrix")
                typed = sdk_inventory.relink(api, old)
                row["relinked_from"] = old["identity"]
            else:
                typed = sdk_inventory.capture(args.sdk, folder, cache=cache)
            require(typed["pins"]["source_sha256"] == source["source_sha256"], "SDK inputs changed")
            require(len(typed["symbols"]) == api["entries"], "missing dispositions")
            require(typed["pins"]["host_catalog_sha256"] == source["host_catalog_sha256"], "catalog changed")
            path = out / "sdk" / (name + ".json")
            write_json(path, typed)
            row.update(status="indexed", entries=api["entries"], functions=api["counts"]["function"],
                       counts=typed["counts"], bodies=len(typed["nodes"]), identity=typed["identity"],
                       file=path.relative_to(out).as_posix(), sha256=digest(path))
        except (OSError, KeyError, ValueError, CheckError, subprocess.SubprocessError) as exc:
            row.update(status="open", reason=str(exc)[:800])
            print(f"{name} open: {row['reason']}", file=sys.stderr)
        write_json(out / "matrix.json", rows)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sdk", type=Path, required=True, help="Local packaged soroban-sdk-30.0.0 directory")
    parser.add_argument("--host", type=Path, required=True, help="Local packaged soroban-env-host-30.0.1 directory")
    parser.add_argument("--out", type=Path, required=True, help="Fresh report directory")
    parser.add_argument("--anchors", action="store_true", help="Only default and maximal native and Wasm features")
    sources = parser.add_mutually_exclusive_group()
    sources.add_argument("--locks", type=Path, help="Reuse a previous run's rustdoc directory of per-configuration lockfiles")
    sources.add_argument("--relink", type=Path, help="Reuse a previous full run's SDK graphs and recompute candidate links")
    sources.add_argument("--existing", type=Path, help="Read trusted rustdoc directories host, host_all, guest, guest_all")
    parser.add_argument("--host-source-only", action="store_true", help="Skip compiler inventory for host")
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    (args.out / "sdk").mkdir()
    source = sdk_inventory.inventory(args.sdk)
    require(source["sdk_version"] == rustdoc.SDK, "wrong SDK version")
    write_json(args.out / "source.json", source)
    rows = sdk_reports(args, source)
    from semantic_summary import summarize
    return summarize(args, source, rows)


if __name__ == "__main__":
    sys.exit(main())
