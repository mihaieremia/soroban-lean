"""Rebuild trusted Lusterna benchmark output and inspect tagged theorem dependencies."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(project, fixture, out):
    cases = json.loads((fixture / "manifest.json").read_text())["cases"]
    expected = {(c["lusterna_id"], c["id"]): c["expected"] for c in cases}
    require((fixture / "contract/src/lib.rs").read_bytes() == (project / "src/lib.rs").read_bytes(),
            "Changed Rust input")
    src = project / "lusterna/lean"
    out.mkdir(parents=True)
    for name in ("Spec", "Extraction"):
        shutil.copytree(src / name, out / name, ignore=shutil.ignore_patterns("*.olean*", "*.ilean"))
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copyfile(src / name, out / name)
    imports, checks, names = [], [], {}
    for path in sorted((out / "Spec").glob("*.lean")):
        text = path.read_text()
        tags = re.findall(r'^@\[lusterna (\d+) "([\w-]+)"\]\s*theorem (\w+)\b', text, re.M)
        if not tags:
            continue
        namespace, = re.findall(r"^namespace ([\w.]+)$", text, re.M)
        for number, title, theorem in tags:
            key = int(number), title
            verdict = expected.pop(key)
            if verdict == "Refuted":
                require(title == "allocate" and fixture.name == "additional", "Unknown refutation")
                shutil.copyfile(fixture / "Refutation.lean", out / "Refutation.lean")
                continue
            require(verdict == "Proven", "Unexpected target")
            name = namespace + "." + theorem
            require(name not in names, "Duplicate theorem")
            names[name] = title
            imports.append(f"import Spec.{path.stem}")
            checks.append(f"#print axioms {name}")
    require(not expected and names, "Incomplete annotation coverage")
    (out / "Audit.lean").write_text("\n".join(sorted(set(imports)) + checks) + "\n")
    with (out / "build.log").open("w") as log:
        subprocess.run(["lake", "build", "Spec"], cwd=out, check=True, stdout=log,
                       stderr=subprocess.STDOUT, timeout=900)
    audits = ["Audit.lean"]
    if fixture.name == "additional":
        names["allocate_refuted"] = "allocate"
        audits.append("Refutation.lean")
    result = {}
    for audit in audits:
        output = subprocess.check_output(["lake", "env", "lean", audit], cwd=out,
                                         text=True, timeout=180)
        (out / (audit + ".log")).write_text(output)
        for name, deps in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", output):
            axioms = sorted(x.strip() for x in deps.split(","))
            require(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"},
                    f"Unexpected axioms for {name}")
            result[names.pop(name)] = dict(theorem=name, axioms=axioms)
    require(not names and len(result) == len(cases), "Incomplete audit")
    (out / "audit.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["corpus", "additional"])
    parser.add_argument("project", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    replay(args.project.resolve(), Path(__file__).resolve().parent / args.suite, args.out.resolve())
