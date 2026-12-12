"""Reproduce the external property panel from Git objects without modifying an upstream checkout."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

LOCK = Path(__file__).resolve().parents[1] / "panel.lock.json"
IDS = ("stellar-increment", "oz-capped", "script3-governor")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def output(*args, **kwargs):
    return subprocess.check_output(args, **kwargs).decode().strip()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def archive(case, cache, out, fetch):
    repo = cache / (case["id"] + ".git")
    rev = case["revision"]
    if fetch and not repo.exists():
        subprocess.run(["git", "init", "--bare", "-q", repo], check=True)
        subprocess.run(["git", "-C", repo, "fetch", "--no-tags", "--depth=1", case["repo"], rev],
                       check=True)
    listing = output("git", "-C", repo, "ls-tree", "-r", rev)
    require(not any(line.startswith("160000 ") for line in listing.splitlines()), "unpinned submodule")
    tar = out / "source.tar"
    subprocess.run(["git", "-C", repo, "archive", "-o", tar, rev], check=True)
    require(digest(tar) == case["archive_sha256"], "source archive changed")
    source = out / "source"
    source.mkdir()
    subprocess.run(["tar", "-xf", tar, "-C", source], check=True)
    return source


def inputs(source, case):
    files = ["LICENSE", "rust-toolchain.toml", *case["goal_sources"]]
    files += [str(Path(case["workspace"]) / f) for f in ("Cargo.toml", "Cargo.lock")]
    files += [str(Path(case["path"]) / f) for f in ("Cargo.toml", case["source"])]
    return {f: digest(source / f) for f in dict.fromkeys(files)}


def commands(case):
    if case["id"] == "script3-governor":
        return [["cargo", "rustc", "--locked", "-p", name, "--crate-type=cdylib", "--target",
                 case["target"], "--release"] for name in ("soroban-votes", case["package"])]
    return [["stellar", "contract", "build", "--locked", "--package", case["package"],
             "--profile", "release", "--optimize=true"]]


def build(case, source, out, online):
    root = source / case["workspace"]
    release = case["toolchain"]
    installed = output("rustup", "toolchain", "list").splitlines()
    channel = release if any(x.startswith(release + "-") for x in installed) else "stable"
    env = dict(os.environ, RUSTUP_TOOLCHAIN=channel, CARGO_TARGET_DIR=str(root / "target"),
               CARGO_NET_OFFLINE="false" if online else "true")
    for key in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env.pop(key, None)
    for tool, version in case["tools"].items():
        require(output(tool, "--version", cwd=root, env=env) == version, f"{tool} version mismatch")
    require(commands(case) == case["commands"], "build recipe changed")
    with (out / "build.log").open("w") as log:
        for index, command in enumerate(commands(case)):
            if index:
                votes = root / "target" / case["target"] / "release/soroban_votes.wasm"
                require(digest(votes) == case["wasm_sha256"][votes.name], "generated votes input changed")
            subprocess.run(command, cwd=root, env=env, check=True, stdout=log, stderr=log)
    return {name: digest(root / "target" / case["target"] / "release" / name)
            for name in case["wasm_sha256"]}


def replay(case, args):
    out = args.out / case["id"]
    out.mkdir()
    row = {"id": case["id"], "status": "blocked"}
    start = time.monotonic()
    try:
        source = archive(case, args.cache, out, args.fetch)
        require(inputs(source, case) == case["inputs"], "changed locked input")
        if args.build:
            row["commands"] = commands(case)
            row["wasm_sha256"] = build(case, source, out, args.fetch)
            require(inputs(source, case) == case["inputs"], "build changed locked input")
            require(row["wasm_sha256"] == case["wasm_sha256"], "Wasm mismatch")
        row["status"] = "build_matched" if args.build else "inputs_matched"
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        row["error"] = str(error)
    row["seconds"] = round(time.monotonic() - start, 3)
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cache", type=Path, required=True)
    parser.add_argument("--fetch", action="store_true", help="Allow Git and Cargo dependency downloads")
    parser.add_argument("--build", action="store_true", help="Compile all three packages")
    args = parser.parse_args()
    args.out = args.out.resolve()
    raw = LOCK.read_bytes()
    lock = json.loads(raw)
    require(lock["format"] == "srbl-property-panel-v1", "unknown panel version")
    cases = lock["cases"]
    require(tuple(case["id"] for case in cases) == IDS, "panel membership changed")
    args.out.mkdir(parents=True)
    rows = [replay(case, args) for case in cases]
    summary = {"format": "srbl-property-inputs-v1", "lock_sha256": sha256(raw).hexdigest(),
               "required": len(IDS), "blocked": sum(r["status"] == "blocked" for r in rows),
               "cases": rows}
    data = json.dumps(summary, indent=2)
    (args.out / "summary.json").write_text(data + "\n")
    print(data)
    return int(summary["blocked"] != 0)


if __name__ == "__main__":
    sys.exit(main())
