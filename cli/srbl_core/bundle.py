"""Portable exact-fee evidence. Replay executes only the installed example."""
import hashlib
import json
import os
from pathlib import Path
import tempfile
from types import SimpleNamespace
from zipfile import BadZipFile, ZipFile, ZipInfo, ZIP_DEFLATED

from . import __version__
from .check import check, result, save
from .demo import new_run, offline
from .execution import CheckError, require
from .goals import SCOPES, unique_object


REPORTS = ("report.json", "provenance.json", "evidence.json", "review-draft.json", "implementation/contract.wasm")
FORMAT = "srbl-bundle-v1"


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def _json(data):
    return json.loads(data, object_pairs_hook=unique_object)


def _encode(value):
    return json.dumps(value, sort_keys=True, indent=2).encode() + b"\n"


def _example():
    source = Path(__file__).with_name("examples.zip")
    require(source.is_file(), "install the srbl wheel containing the fee example")
    with ZipFile(source) as archive:
        return {name: archive.read(name) for name in archive.namelist() if name.startswith("fee/")}


def _validate(files, example):
    require(all(files[name] == data for name, data in example.items()), "fee source differs from installed wheel")
    record = _json(files["result.json"])
    require(record["format"] == "srbl-result-v2" and record["version"] == __version__
            and type(record["technical"]) is bool and record["exit_code"] in (0, 3),
            "expected a completed, unchanged scoped check with the same srbl version")
    for name in (*REPORTS, "decision.json"):
        if name != "decision.json" or name in record["artifacts"] or name in files:
            require(_sha(files[name]) == record["artifacts"][name], f"changed run artifact {name}")
    draft = _json(files["review-draft.json"])
    subject, inputs = draft["subject"], draft["inputs"]
    expected_goals = example["fee/goals.json"]
    if "certificate" in inputs:
        with ZipFile(Path(__file__).with_name("examples.zip")) as archive:
            expected_goals = archive.read("export/goals.json")
            require(inputs["certificate"] == _sha(archive.read("export/certificate.json")),
                    "unknown export certificate")
        require("export" in subject and subject["export"]["inputs_sha256"] == inputs["certificate"],
                "require a completed certificate check")
    require(subject["goals"] == _json(expected_goals)
            and set(subject["additional_scopes"]) <= set(SCOPES), "only exact fee goals are supported")
    # Canonical checkout layout only. Never substitute arbitrary project files.
    names = {"manifest": "exact-fee.json", "proof": "additional/ExactFee.lean",
             "signatures": "additional/Signatures.lean", "rust/contract/src/lib.rs": "contract/src/lib.rs",
             "contract": "contract/Cargo.toml", "audit": "aeneas/Cargo.toml",
             "contract/Cargo.lock": "contract/Cargo.lock", "audit/Cargo.lock": "aeneas/Cargo.lock"}
    for path in example:
        if path.startswith("fee/lean/"):
            rel = path.removeprefix("fee/")
            names[rel.replace("lean/", "binding/", 1) if rel.endswith("External.lean") else rel] = rel
    for key, rel in names.items():
        require(inputs.get(key) == _sha(example["fee/" + rel]), f"expected canonical fee input {rel}")
    require(inputs["wasm"] == _sha(files["implementation/contract.wasm"]), "changed Wasm")
    require(_json(example["fee/additional/theorems.lock.json"])["sha256"]
            == _json(files["evidence.json"])["statement_lock"], "changed fee statement lock")
    return record, draft


def bundle(args):
    example = _example()
    record = _json((args.run / "result.json").read_bytes())
    record.pop("run", None)
    files = {**example, "result.json": _encode(record)}
    for name in (*REPORTS, "decision.json"):
        if name == "decision.json" and name not in record["artifacts"]:
            continue
        path = args.run / name
        require(path.resolve().is_relative_to(args.run.resolve()) and not path.is_symlink(),
                f"expected local run file {name}")
        files[name] = path.read_bytes()
    _validate(files, example)
    index = {"format": FORMAT, "srbl": __version__, "tools": record["tools"],
             "sha256": {name: _sha(data) for name, data in files.items()}}
    files["bundle.json"] = _encode(index)
    with ZipFile(args.out, "x") as archive:
        for name in sorted(files):
            archive.writestr(ZipInfo(name), files[name], compress_type=ZIP_DEFLATED)
    return {"format": FORMAT, "path": str(args.out), "sha256": _sha(args.out.read_bytes())}


def _read(path, example):
    allowed = {*example, *REPORTS, "result.json", "bundle.json"}
    try:
        with ZipFile(path) as archive:
            names = archive.namelist()
            require(len(set(names)) == len(names) and set(names) in (allowed, allowed | {"decision.json"}),
                    "unexpected, duplicate or missing bundle member")
            require(sum(item.file_size for item in archive.infolist()) <= 8 * 1024 * 1024,
                    "fee bundle exceeds 8 MiB uncompressed")
            files = {name: archive.read(name) for name in names}
    except (BadZipFile, RuntimeError) as error:
        raise CheckError("invalid bundle archive") from error
    index = _json(files.pop("bundle.json"))
    require(index["format"] == FORMAT and index["srbl"] == __version__
            and index["sha256"] == {k: _sha(v) for k, v in files.items()}, "bundle digest or version mismatch")
    record, draft = _validate(files, example)
    require(index["tools"] == record["tools"], "inconsistent tool manifest")
    return files, record, draft


def _project(folder, home, example):
    packages = next((p / ".lake/packages" for p in (home / "examples/fee-split/lean", home / "aeneas-bridge")
                     if (p / ".lake/packages/aeneas").is_dir()), None)
    require(packages and (home / "SorobanLean/ProofAudit.lean").is_file(),
            "set --soroban-lean to a primed checkout; run lake exe cache get in examples/fee-split/lean")
    # Keep the relative dependency paths in the reviewed manifests unchanged.
    for rel in ("aeneas-bridge", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
                "SorobanLean", "SorobanLean.lean", ".lake"):
        (folder / rel).symlink_to(home / rel)
    for name, data in example.items():
        path = folder / "examples" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    root = folder / "examples/fee"
    (root / "lean/.lake").mkdir()
    (root / "lean/.lake/packages").symlink_to(packages.resolve())
    return root


def recheck(args):
    offline()
    example = _example()
    files, record, draft = _read(args.bundle, example)
    home = (args.soroban_lean or Path(os.environ.get("SRBL_HOME", "."))).resolve()
    out = new_run(args.out)
    fresh = out / "verification"
    with tempfile.TemporaryDirectory(prefix="srbl-recheck-") as work:
        folder = Path(work)
        try:
            root = _project(folder, home, example)
        except CheckError as error:
            save(out, result(2, [], [str(error)], stage="prepare", changed=[],
                             bundle_sha256=_sha(args.bundle.read_bytes())))
            raise
        artifact = folder / "original.wasm"
        artifact.write_bytes(files["implementation/contract.wasm"])
        review = None
        if "decision.json" in files:
            review = folder / "decision.json"
            review.write_bytes(files["decision.json"])
        scopes = sorted(set(draft["subject"]["additional_scopes"]) | set(args.require))
        certificate = None
        goals = root / "goals.json"
        if "certificate" in draft["inputs"]:
            # Replay only the installed policy with the pinned checker in a trusted checkout.
            certificate = home / "experiments/wasm/certificate.json"
            goals = folder / "restricted.json"
            goals.write_bytes(_encode(draft["subject"]["goals"]))
        data = check(SimpleNamespace(manifest=root / "exact-fee.json", goals=goals, certificate=certificate,
                                    signatures=None, artifact=artifact, review=review, require=scopes,
                                    technical=args.technical and record["technical"], out=fresh))
    code, diagnostics = data["exit_code"], list(data["diagnostics"])
    changed = []
    if (fresh / "review-draft.json").is_file():
        before = draft["inputs"]
        after = _json((fresh / "review-draft.json").read_bytes())["inputs"]
        changed = sorted(k for k in before.keys() | after.keys()
                         if k != "required" and before.get(k) != after.get(k))
        if changed and code != 2:
            code = 4
            diagnostics.append("replayed inputs differ: " + ", ".join(changed))
    if code == 2:
        diagnostics.append("Check tool pins, cargo fetch --locked and lake exe cache get before offline replay.")
    return save(out, result(code, data["claims"], diagnostics, verification="verification/result.json",
                            changed=changed, bundle_sha256=_sha(args.bundle.read_bytes()),
                            technical=data.get("technical", False)))
