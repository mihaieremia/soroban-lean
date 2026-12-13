"""Materialize the frozen qualification workspaces without exposing the answer key."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures"
ROOT = HERE.parents[1]
CARGO = ROOT / "examples/fee-split/contract/Cargo.toml"
LOCK = ROOT / "experiments/wasm/fee.lock"
NAME = "fee-split-contract"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def manifest():
    """Reject drift in requirements, implementation, templates or dependency pins."""
    path = FIXTURES / "manifest.json"
    if digest(path) != (FIXTURES / "manifest.sha256").read_text().strip():
        raise ValueError("Frozen requirement manifest changed")
    data = json.loads(path.read_text())
    if data["format"] != "srbl-qualification-corpus-v1":
        raise ValueError("Unknown corpus")
    if data["templates"] != {"Cargo.toml": digest(CARGO), "Cargo.lock": digest(LOCK)}:
        raise ValueError("Pinned Cargo template changed")
    ids, cases = set(), set()
    for project in data["projects"]:
        key, scope = project["id"], project["scope"]
        if key in ids or scope not in ("matched", "platform"):
            raise ValueError("Invalid project")
        ids.add(key)
        packages = project["packages"]
        if scope == "matched" and len(packages) != 1:
            raise ValueError("Only single packages are eligible for matched trials")
        endpoints = set()
        for package, files in packages.items():
            src = FIXTURES / files["fixture"]
            if digest(src) != files["sha256"]:
                raise ValueError(f"Frozen source changed for {package}")
            for name in re.findall(r"pub fn (\w+)\(", src.read_text()):
                endpoints.add((package, name))
        for index, case in enumerate(project["cases"], 1):
            target = case["package"], case["endpoint"]
            if (case["id"] in cases or target not in endpoints or
                    case["source"] != packages[case["package"]]["source"] or
                    case["expected"] not in ("Proven", "Refuted") or
                    case["lusterna_id"] != (index if scope == "matched" else None)):
                raise ValueError(f"Invalid requirement {case['id']}")
            cases.add(case["id"])
            endpoints.remove(target)
        if endpoints:
            raise ValueError(f"Missing requirements for {sorted(endpoints)}")
    return data


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def materialize(directory, project):
    contract = directory / "contract"
    contract.mkdir(parents=True)
    packages = project["packages"]
    template = CARGO.read_text()
    lock = LOCK.read_text()
    # Duplicate only the workspace package stanza. All registry pins stay identical.
    block, = [b for b in lock.split("[[package]]") if f'name = "{NAME}"' in b]
    lock = lock.replace(block, "[[package]]".join(block.replace(NAME, name) for name in sorted(packages)))
    (contract / "Cargo.lock").write_text(lock)
    if len(packages) > 1:
        profile = "[profile.release]"
        template, settings = template.split(profile)
        (contract / "Cargo.toml").write_text(
            '[workspace]\nresolver = "2"\nmembers = ' + json.dumps(sorted(packages)) + "\n\n" + profile + settings)
    for name, files in packages.items():
        dest = directory / files["source"]
        dest.parent.mkdir(parents=True)
        shutil.copyfile(FIXTURES / files["fixture"], dest)
        if digest(dest) != files["sha256"]:
            raise ValueError(f"Source changed while preparing {name}")
        (dest.parents[1] / "Cargo.toml").write_text(template.replace(NAME, name))

    srbl, upstream, roots, requirements = [], [], [], []
    for case in project["cases"]:
        endpoint = case["endpoint"]
        method = f"{case['package']}::{endpoint}"
        description = case["description"]
        srbl.append(dict(id=case["id"], entrypoints=[method], locked=True, description=description))
        requirements.append(f"{method}: {description}")
        if project["scope"] == "matched":
            path = project["struct"] + "::" + endpoint
            roots.append("crate::" + path)
            upstream.append(dict(id=case["lusterna_id"], title=case["id"], kind={"Rule": {"fns": [path]}},
                                 locked=True, natspec=description))
    write_json(directory / "spec.json", dict(format="srbl-spec-v1", properties=srbl, infer=False))
    (directory / "requirements.md").write_text("\n".join(requirements) + "\n")
    if upstream:
        write_json(directory / "lusterna.json", dict(entrypoints=roots, properties=upstream, infer=False))


def prepare(out, project=None):
    data = manifest()
    chosen = [p for p in data["projects"] if project is None or project == p["id"]]
    if not chosen:
        raise ValueError(f"No project {project}")
    out = Path(out)
    out.mkdir(parents=True)
    for item in chosen:
        materialize(out / item["id"], item)
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="Fresh output directory")
    parser.add_argument("--project", help="Materialize only this project ID")
    args = parser.parse_args()
    prepare(args.out, args.project)
