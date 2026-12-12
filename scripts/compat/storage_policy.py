"""Generate and discharge all three storage drafts in a fresh directory."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "examples/storage-contract"
PROOF = PROJECT / "additional/StoragePolicy.lean"
INTENT = PROOF.with_suffix(".json")
PUBLIC = "storage_contract_aeneas.LimitContract."
POLICY = "storage-persistence"
ADAPTERS = {
    "read-after-write": ("ReadBackDraft", {"read": "get_limit", "write": "set_limit"}),
    "typed-slot": ("TypedSlotDraft", {"read": "get_limit", "write": "set_limit", "announce": "announce_limit"}),
    POLICY: ("PersistenceDraft", {"write": "set_limit"}),
}


def read(path):
    return json.loads(path.read_text())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def command(folder, label, args, cwd, *, negative=None, **extra):
    log = folder / (label + ".log")
    with log.open("w") as stream:
        result = subprocess.run(args, cwd=cwd, env={**os.environ, **extra}, stdout=stream,
                                stderr=subprocess.STDOUT, timeout=900)
    if negative:
        require(result.returncode == 1 and negative in log.read_text(), f"expected {negative} in {log}")
    else:
        require(result.returncode == 0, f"check failed, inspect {log}")
    return log


def select(out):
    demo = out / "demo"
    report = read(demo / "verification/report.json")
    scan = read(out / "scan/report.json")["packages"]["storage-contract"]
    require(report["status"] == "passed" and report["wasm_sha256"] == scan["wasm"]["sha256"],
            "the scan and verified example must use the same artifact")
    for endpoint in ("set_limit", "get_limit", "announce_limit"):
        roots = report["endpoint_source_candidates"][endpoint]
        require(len(roots) == 1 and roots[0]["lean"] == [PUBLIC + endpoint], "unexpected audit root")
    for name in ("srbl.json", "theorems.lock.json", "contract/src/lib.rs", "contract/Cargo.toml",
                 "lean/StorageContractProof.lean", "lean/StorageContractAeneas/Funs.lean",
                 "lean/StorageContractAeneas/FunsExternal.lean", "lean/StorageContractAeneas/TypesExternal.lean"):
        require(digest(PROJECT / name) == digest(demo / "storage" / name), f"example differs from wheel: {name}")
    plan = read(out / "plan/plan.json")
    require(plan["sources"]["scan"] == digest(out / "scan/report.json")
            and plan["sources"]["requirements"] == digest(INTENT), "stale policy inputs")
    drafts = {d["template"]: (i, d) for i, d in enumerate(plan["typed_drafts"], 1)}
    require(drafts.keys() == ADAPTERS.keys() and len(drafts) == len(plan["typed_drafts"]),
            "expected one each of the storage example templates")
    for template, (_, bindings) in ADAPTERS.items():
        spec = drafts[template][1]
        require(spec["endpoints"] == list(bindings.values()) and spec["source"].keys() == bindings.keys(),
                f"unexpected endpoints for {template}")
        for role, endpoint in bindings.items():
            require(spec["source"][role]["lean"] == ["storage_contract.LimitContract." + endpoint],
                    f"unexpected native root for {template}.{role}")
    _, draft = drafts[POLICY]
    item, = read(INTENT)
    require(draft["requirement"] == item and item["key"] == "LIMIT"
            and item["theorem"] == "StoragePolicy.checked"
            and set(draft["obligations"]) == {"success", "persistence", "preservation", "failure", "witness"},
            "unexpected policy, key, native binding or fields")
    return drafts, report


def bridge(out, controls=False):
    drafts, report = select(out)
    index, draft = drafts[POLICY]
    lean = out / "demo/storage/lean"
    source = out / "plan/TypedDrafts.lean.in"
    generated = out / "GeneratedPersistence.lean"
    generated.write_text("import StorageContractProof\n" + source.read_text()
                         + "".join(f"\nabbrev {ADAPTERS[name][0]} := Draft{i}\n" for name, (i, _) in drafts.items()))
    compiler = ["lake", "env", "lean"]
    command(out, "base", [*compiler, "-o", out / "StorageContractProof.olean", "StorageContractProof.lean"], lean)
    command(out, "draft", [*compiler, "--root", out, "-o", generated.with_suffix(".olean"), generated],
            lean, LEAN_PATH=str(out))
    log = command(out, "checked", [*compiler, "--root", PROOF.parent, PROOF], lean, LEAN_PATH=str(out))
    types = [json.loads(line.removeprefix("SRBL_THEOREM_TYPE ")) for line in log.read_text().splitlines()
             if line.startswith("SRBL_THEOREM_TYPE ")]
    hashes = {row["name"]: sha256(row["type"].encode()).hexdigest() for row in types}
    expected = ("checked", "endpoints", "laterRead", "restored", "denied", "readBack", "typedSlot")
    require(len(types) == len(expected) and set(hashes) == {"StoragePolicy." + name for name in expected},
            "missing or duplicate audited theorem")
    if controls:
        mutations(out, lean, generated, compiler)
    summary = dict(format="srbl-storage-policy-v1", status="checked", review="not_performed",
                   scope="extracted Rust audit adapter with modeled storage and atomic commit",
                   root=PUBLIC + "set_limit", getter=PUBLIC + "get_limit", draft=index,
                   announcer=PUBLIC + "announce_limit", fields=list(draft["obligations"]),
                   obligations={name: list(d["obligations"]) for name, (_, d) in drafts.items()},
                   assumptions=list(dict.fromkeys(a for _, d in drafts.values() for a in d["assumptions"]))
                   + report["assumptions"],
                   controls="passed" if controls else "not_run", theorem_types=hashes,
                   wasm_sha256=report["wasm_sha256"], lock_sha256=digest(PROJECT / "theorems.lock.json"),
                   proof_sha256=digest(PROOF), generated_sha256=digest(source),
                   plan_sha256=digest(out / "plan/plan.json"), verification="demo/verification/report.json")
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))


def mutations(out, lean, generated, compiler):
    # Both mutations must elaborate up to the check that is supposed to reject them.
    altered = out / "altered"
    altered.mkdir()
    wrong = altered / generated.name
    wrong.write_text(generated.read_text().replace("read t slot = some v", "read t slot = none"))
    command(out, "wrong-draft", [*compiler, "--root", altered, "-o", wrong.with_suffix(".olean"), wrong],
            lean, LEAN_PATH=str(out))
    command(out, "wrong-result", [*compiler, "--root", PROOF.parent, PROOF], lean,
            LEAN_PATH=os.pathsep.join(map(str, (altered, out))), negative="Type mismatch")
    copy = altered / PROOF.name
    # Inlining is extensionally equal here, but it no longer references the public root.
    copy.write_text(PROOF.read_text().replace("Result.match (LimitContract.set_limit s.val (pack v))",
        "Result.match (do let _ ← set_limit_core s.val (pack v); ok ())").replace(
        "runSet LimitContract.set_limit at h", "runSet at h"))
    command(out, "missing-root", [*compiler, "--root", altered, copy], lean, LEAN_PATH=str(out),
            negative="expected the extracted public set_limit root")
    require((out / "missing-root.log").read_text().count("error:") == 1, "unexpected earlier proof failure")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", type=Path)
    group.add_argument("--write-bridge", type=Path, help="write the example srbl stateful configuration")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    if args.write_bridge:
        names = ("readBack", "typedSlot", "checked")
        config = dict(format="srbl-stateful-bridge-v1", module="GeneratedPersistence",
                      proof=PROOF.relative_to(PROJECT).as_posix(), requirements=INTENT.relative_to(PROJECT).as_posix(),
                      drafts=[dict(template=template, alias=alias, theorem="StoragePolicy." + name,
                                   adapters={role: "StoragePolicy." + role for role in roles})
                              for (template, (alias, roles)), name in zip(ADAPTERS.items(), names)])
        with args.write_bridge.open("x") as stream:
            json.dump(config, stream, indent=2)
            stream.write("\n")
        return
    out = args.out.resolve()
    out.mkdir(parents=True)
    for name in ("LEAN_PATH", "PYTHONPATH", "CARGO_TARGET_DIR"):
        os.environ.pop(name, None)
    os.environ.update(CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    cli = os.environ.get("SRBL_BIN", "srbl")
    command(out, "demo", [cli, "demo", "storage", "--soroban-lean", ROOT, "--out", out / "demo"], ROOT)
    command(out, "scan", [cli, "scan", "--workspace", out / "demo/storage/contract", "--out", out / "scan"], ROOT)
    command(out, "plan", [cli, "plan", "--scan", out / "scan/report.json", "--requirements", INTENT,
                          "--out", out / "plan"], ROOT)
    bridge(out, args.controls)


if __name__ == "__main__":
    main()
