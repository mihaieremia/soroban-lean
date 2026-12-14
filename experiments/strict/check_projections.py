"""Replay compiler captures for branch and storage fixtures in two isolated Lean trees."""
import argparse
import os
import shutil
from check_sequence import (HERE, ROOT, Path, codec_replay, digest, inventory, require,
                            source_resolution, transition_report, type_compiler, write_json, run)


def build(root, fixture):
    (root / "src").mkdir(parents=True, exist_ok=False)
    for src, dst in (("contract.lock", "Cargo.lock"), ("Contract.toml", "Cargo.toml"), (fixture, "src/lib.rs")):
        shutil.copyfile(HERE / src, root / dst)
    inputs = dict(sources={f: digest(root / f) for f in ("Cargo.toml", "src/lib.rs")},
                  lock=digest(root / "Cargo.lock"))
    run(["stellar", "contract", "build", "--locked", "--package", "strict-registry",
         "--optimize=false", "--out-dir", root / "wasm"], root, root / "build.log",
        env=dict(os.environ, CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file"), timeout=600)
    project = dict(contract="Cargo.toml", features=[], feature_flags=[])
    transition_report.capture(root, inputs, "strict-registry", project, root / "capture", ROOT)
    return root


def dispatch_controls(dest):
    proof = dest / "replay/CodecProof.lean"
    source = dest / "KeyedDispatchChecks.lean"
    source.write_text(proof.read_text() + "\n" + (HERE / source.name).read_text() +
                      "\n" + (HERE / "KeyedPolicyChecks.lean").read_text())
    run(["lake", "env", "lean", f"--root={dest}", source], ROOT, dest / "dispatch-controls.log", timeout=180)


def replay(root, fixture, out, *, arithmetic=False):
    src = root / "src/lib.rs"
    require(digest(src) == digest(HERE / fixture), "different Rust fixture")
    wasm = root / "wasm/strict_registry.wasm"
    package = "strict-registry"
    schema = type_compiler.extract(wasm, crate=root)
    project = dict(project=dict(contract="Cargo.toml", source="src/lib.rs", features=[], feature_flags=[]),
                   endpoints=[dict(name=f["name"], abi=f) for f in inventory(wasm)])
    sources = source_resolution.resolve(dict(workspace=str(root), packages={package: project}))
    index = {k: dict(source=source_resolution.receipt(v)) for k, v in sources.items()}
    llbc = root / "capture/contract.llbc"
    dispatch = {}
    models, gaps = transition_report._projections(transition_report.read(llbc), sorted(index), index, dispatch)
    if fixture == "BranchRegistry.rs":
        expected = {"read", "replace"}
    elif fixture in ("ConstructedStorage.rs", "ComputedStorage.rs"):
        expected = {"deposit", "position", "reset"}
    elif fixture == "KeyedStorage.rs":
        expected = {"position", "exists", "clear", "save", "replace", "erase"}
    elif fixture == "WriteTtl.rs":
        expected = {"save_and_renew", "save_temp"}
    elif fixture == "TtlOperations.rs":
        expected = {"renew", "renew_code", "renew_instance", "renew_temp", "renew_limited"}
    else:
        expected = {f"{op}_{d}" for op in ("has", "get", "remove") for d in ("persistent", "temporary", "instance")}
    require(not gaps and set(models) == {package + "::" + name for name in expected}, str(gaps))
    for endpoint, model in models.items():
        name = endpoint.split("::")[-1]
        dest = out / name
        trace = {k: v for k, v in model.items() if k != "source"}
        subject = transition_report._subject(schema, trace, models)
        policy = None
        if name == "position":
            spec = transition_report.read(HERE / ("RecordArithmetic.json" if arithmetic else "KeyedStorage.json"))
            keys = sorted(index)
            row = dict(source="invariant", predicate=spec, sha256=transition_report.fingerprint(spec),
                       entrypoints=keys)
            policy = transition_report.keyed_policy.bind(
                subject, dict(repository=dict(inventory=keys), obligations=[row]))
            require(policy["status"] == "open" and len(policy["writers"]) == (2 if fixture in ("ConstructedStorage.rs", "ComputedStorage.rs") else 3), "missing policy premises")
        proof = codec_replay._replay(subject, ROOT, dest, generator=transition_report.plan,
                                     scope="decoded_storage_projection")
        require(proof["status"] == "replayed", "unreplayed transition")
        if fixture == "TtlOperations.rs":
            slots = [0, 1, 2] if name in ("renew_limited", "renew_code") else [1, 0] if name == "renew_temp" else [0, 1]
            durability = ("instance" if name in ("renew_instance", "renew_code") else
                          "temporary" if name == "renew_temp" else "persistent")
            require(trace["slots"] == slots and trace["durability"] == durability, "different TTL flow")
        if fixture == "WriteTtl.rs":
            temp = name == "save_temp"
            slots = [[2, 1], [1, 1]] if temp else [[1, 2], [2, 3, 4]]
            require(trace["slots"] == slots and trace["durability"] == ("temporary" if temp else "persistent")
                    and [w["callee"].split("::")[-1] for w in trace["writes"]] ==
                    ["set", "extend_ttl", "extend_ttl" if temp else "extend_ttl_with_limits"], "wrong renewals")
        if fixture == "ComputedStorage.rs" and name != "reset":
            prefix = "History.Writer0." if name == "position" else ""
            require("RecordProof.Ledger." + prefix + "arithmetic_exact_0" in proof["statements"],
                    "missing checked i128 correspondence")
        if fixture in ("TtlOperations.rs", "WriteTtl.rs"):
            required = ["ttl_exact", "ttl_deadline", "ttl_failure", "ttl_return", "ttl_guest_failure",
                        *(f"ttl_reject_{i}" for i in range(model["inputs"]))]
            require(set(proof["statements"]) == {"RecordProof.Ledger." + n for n in required},
                    "different TTL claim inventory")
        if fixture == "KeyedStorage.rs":
            slots = {"position": [0], "save": [0], "replace": [1], "erase": [0], "exists": [1, 0], "clear": [0, 1]}
            require(trace["slots"] == slots[name], "different key field order")
            require(all("RecordProof.Ledger." + n in proof["statements"] for n in ("key_admitted", "key_rejected")),
                    "missing keyed ABI obligations")
        if name == "read":
            require("RecordProof.Ledger.WriterHistory.history_sound" in proof["statements"], "missing history")
        if name == "position" and fixture in ("ConstructedStorage.rs", "ComputedStorage.rs"):
            policy = transition_report.keyed_policy.replayed(policy, subject, proof["statements"])
            require(all(w["status"] == "checked_under_model" for w in policy["writers"]),
                    "undischarged constructed writer")
            require(all("RecordProof.Ledger.History.policy_" + n in proof["statements"]
                        for n in ("input_0", "input_1", "all_edits", "local_history", "initialized_history", "initialized_installed", "same_contract", "history",
                                  "checked_boundaries", "snapshot_history", "snapshot_initialized")),
                    "missing constructed policy proof")
        if name == "position" and fixture == "KeyedStorage.rs":
            require([w["endpoint"].split("::")[-1] for w in subject["writers"]] == ["erase", "replace", "save"],
                    "incorrect position writers")
            require(all("RecordProof.Ledger.History." + n in proof["statements"]
                        for n in ("binding", "read_history", "return_history", "disjoint", "preserves", "adaptive_calls", "foreign_edits",
                        "dispatch_roundtrip", "dispatch_exact", "dispatch_rejected", "dispatch_bound", "dispatch_frame", "dispatch_history",
                        "installed_identity", "installed_rejected", "installed_bound", "installed_frame",
                        "installed_no_effect", "installed_separation", "installed_history")), "missing position history")
            require(all("RecordProof.Ledger.History.policy_" + n in proof["statements"]
                        for n in ("committed", "failed", "history", "writer_0", "writer_1", "writer_2")),
                    "missing policy claim")
            dispatch_controls(dest)
        if name == "replace" and fixture == "BranchRegistry.rs":
            paths = model["writes"][0]["value"][1]["paths"]
            require(len(paths) == 2 and paths[0]["pairs"] != paths[1]["pairs"], "lost branch")
        write_json(dest / "report.json", dict(proof=proof, trace=trace, policy=policy, dispatch=dispatch[endpoint],
                                              wasm=digest(wasm), llbc=digest(llbc), source=digest(src)))
        print(name, len(proof["statements"]), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--branch", type=Path)
    parser.add_argument("--operations", type=Path)
    parser.add_argument("--ttl", type=Path)
    parser.add_argument("--write-ttl", type=Path)
    parser.add_argument("--keyed", type=Path)
    parser.add_argument("--constructed", type=Path)
    parser.add_argument("--computed", type=Path)
    parser.add_argument("--arithmetic", action="store_true", help="use RecordArithmetic.json with --only constructed")
    parser.add_argument("--only", choices=["branch", "operations", "ttl", "write-ttl", "keyed", "constructed", "computed"])
    args = parser.parse_args()
    if args.arithmetic and args.only != "constructed":
        parser.error("--arithmetic requires --only constructed")
    with codec_replay.session():
        for path, label, fixture in ((args.branch, "branch", "BranchRegistry.rs"),
                                     (args.operations, "operations", "StorageOperations.rs"),
                                     (args.ttl, "ttl", "TtlOperations.rs"),
                                     (args.write_ttl, "write-ttl", "WriteTtl.rs"),
                                     (args.keyed, "keyed", "KeyedStorage.rs"),
                                     (args.computed, "computed", "ComputedStorage.rs"),
                                     (args.constructed, "constructed", "ConstructedStorage.rs")):
            if args.only and args.only != label:
                continue
            root = path.resolve() if path else build(args.out.resolve() / label, fixture)
            dest = args.out.resolve()
            replay(root, fixture, dest / (label + "-proofs") if label in ("constructed", "computed") else dest,
                   arithmetic=args.arithmetic)
