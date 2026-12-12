"""Rebuild the single fee certificate from pinned local sources and supplied bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / "experiments/wasm"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def recheck(binary, output):
    output.mkdir(parents=True)
    lock = HERE / "certificate.json"
    pins = json.loads(lock.read_bytes())
    def require(ok, message):
        if not ok:
            raise ValueError(message)
    require(sha(binary) == pins["artifact"], "artifact changed")
    fee = Path("examples/fee-split/lean")
    cache = (ROOT / fee / ".lake/packages").resolve()
    for pkg in json.loads((ROOT / fee / "lake-manifest.json").read_bytes())["packages"]:
        if pkg["type"] == "git":
            repo = cache / pkg["name"]
            require(repo.is_dir(), f"prime Lake dependencies in {fee}")
            head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
            require(head == pkg["rev"], f"dependency changed: {pkg['name']}")
            dirty = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=no"], cwd=repo)
            require(not dirty, f"dependency edits: {pkg['name']}")
    with tempfile.TemporaryDirectory(prefix="fee-certificate-") as work:
        root = Path(work)
        for name, expected in pins["sources"].items():
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, path)
            require(sha(path) == expected, f"source changed: {name}")
        packages = root / fee / ".lake/packages"
        packages.parent.mkdir()
        packages.symlink_to(cache)
        env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true",
                   MATHLIB_NO_CACHE_ON_UPDATE="1")
        for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_TOOLCHAIN", "ELAN_TOOLCHAIN"):
            env.pop(key, None)
        with (output / "lean.log").open("w") as stream:
            subprocess.run(["bash", "experiments/wasm/check-export.sh", binary], cwd=root,
                           env=env, stdout=stream, stderr=subprocess.STDOUT, check=True, timeout=900)
    log = (output / "lean.log").read_text()
    rows = [json.loads(line.split(" ", 1)[1]) for line in log.splitlines()
            if line.startswith("SRBL_THEOREM_TYPE ")]
    require(len(rows) == 1 and rows[0]["name"] == "fee_export_observation"
            and "FeeGoal:" in log, "required audited observation missing")
    statement = hashlib.sha256(rows[0]["type"].encode()).hexdigest()
    require(statement == pins["statement"], f"statement changed: {statement}")
    return dict(format="srbl-fee-certificate-v1", status="proved_under_assumptions",
                export="split", scope="fresh instance, canonical U32 pairs, restricted protocol 28 model",
                review="required", artifact=pins["artifact"], statement=statement,
                inputs_sha256=sha(lock), lean_log_sha256=sha(output / "lean.log"),
                assumptions=pins["assumptions"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.out.exists():
        parser.error("use a new output directory")
    try:
        data = recheck(args.artifact.resolve(), args.out.resolve())
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        data = dict(format="srbl-fee-certificate-v1", status="incomplete", error=str(error))
    print(json.dumps(data))
    (args.out / "report.json").write_text(json.dumps(data, indent=2) + "\n")
    raise SystemExit(0 if data["status"] == "proved_under_assumptions" else 3)
