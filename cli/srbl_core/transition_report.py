"""Generate and independently replay typed ledger models from Wasm-target LLBC."""
from hashlib import sha256
import os
from pathlib import Path
import re
import tempfile

from . import codec_generator, codec_replay, keyed_history, keyed_policy, ledger_accounting, map_builder_transition, map_history
from . import map_read_transition, storage_operations, transition_chain, transition_dispatch, ttl_transition
from .evidence import fingerprint
from .execution import binaries, digest, require, run, write_json
from .lean import theorem_commands
from .pipeline import ERRORS, read
from .storage_transition import Initializer, UnsupportedTransition, extract_initializer
from .theorem_registry import dependency_commands


def project(doc, source, method, *, dispatch=None):
    if source.get("status") != "resolved" or source.get("trait_impl"):
        raise UnsupportedTransition("requires a resolved inherent method")
    scope = Initializer(doc)
    candidates = []
    for fn in scope.data["fun_decls"]:
        if not fn or not fn["item_meta"]["is_local"]:
            continue
        meta = fn["item_meta"]
        parts = meta["name"]
        if len(parts) < 3 or parts[-1].get("Ident", [None])[0] != method or "Ty" not in parts[-2].get("Impl", {}):
            continue
        span = meta["span"]["Untagged"]["data"]
        if (span["beg"]["line"], span["end"]["line"]) != (source["line"], source["end_line"]):
            continue
        file = scope.data["files"][span["file_id"]]
        if file["name"].get("Local") != source["file"] or file["crate_name"] != scope.data["crate_name"]:
            continue
        if sha256(file["contents"].encode()).hexdigest() != source["source_sha256"]:
            raise UnsupportedTransition("different source bytes")
        candidates.append(fn)
    if len(candidates) != 1:
        raise UnsupportedTransition("missing or ambiguous Wasm-target source span")
    fn = candidates[0]
    flow = transition_dispatch.validate(scope, fn, method)
    if dispatch is not None:
        dispatch.update(flow)
    ttl = ttl_transition.project(doc, fn)
    if ttl is not None:
        return ttl
    operation = storage_operations.project(doc, fn)
    if operation is not None:
        return operation
    if len(fn["signature"]["inputs"]) > 2:
        return map_builder_transition.Builder(doc).extract(fn)
    if len(fn["signature"]["inputs"]) == 2:
        model = map_read_transition.Read(doc).extract(fn)
        return dict(model, source=map_read_transition.render(model))
    return extract_initializer(doc, scope.method(fn))


def capture(workspace, inputs, package, project, dest, library):
    """Build only from the repository snapshot in a private, rlib-only tree."""
    try:
        import tomllib
    except ImportError as exc:
        raise UnsupportedTransition("rlib manifest validation requires Python 3.11 or later") from exc
    dest.mkdir(parents=True)
    artifact = (dest / "contract.llbc").resolve()
    charon = binaries()[0]
    with tempfile.TemporaryDirectory(prefix="srbl-transition-") as work:
        root = Path(work)
        for rel, pin in {**inputs["sources"], "Cargo.lock": inputs["lock"]}.items():
            require(not Path(rel).is_absolute() and ".." not in Path(rel).parts, "invalid source path")
            data = (workspace / rel).read_bytes()
            require(sha256(data).hexdigest() == pin, "changed workspace source")
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).write_bytes(data)
        manifest = root / project["contract"]
        require(manifest.resolve().is_relative_to(root) and manifest.is_file(), "missing package manifest")
        text = manifest.read_text()
        original = tomllib.loads(text)
        require(original["package"]["name"] == package, "different package")
        revised = re.sub(r'(?m)^([ \t]*crate-type[ \t]*=[ \t]*)\[[^\]]*\]', r'\g<1>["rlib"]', text)
        original.setdefault("lib", {})["crate-type"] = ["rlib"]
        require(tomllib.loads(revised) == original, "cannot isolate library target")
        manifest.write_text(revised)
        flags = ["--no-default-features"] if "--no-default-features" in project["feature_flags"] else []
        if project["features"]:
            flags.extend(["--features", ",".join(project["features"])])
        version = run(["stellar", "--version"], root, timeout=30).split()[1]
        env = dict(os.environ, STELLAR_CLI_VERSION=version, CARGO_NET_OFFLINE="true",
                   CARGO_TARGET_DIR=str(library / ".srbl/transition-build" / sha256(str(workspace).encode()).hexdigest()))
        run([charon, "cargo", "--preset=aeneas", "--duplicate-defaulted-methods", "--no-dedup-serialized-ast",
             "--dest-file", artifact, "--", "--locked", "--target", "wasm32v1-none", "--lib",
             "--package", package, *flags], root, dest / "charon.log", env=env, timeout=600)
        require(manifest.read_text() == revised and digest(root / "Cargo.lock") == inputs["lock"],
                "changed extraction manifest or lock")
        write_json(dest / "build.json", dict(manifest=project["contract"], rlib=digest(manifest),
                   flags=flags, stellar=version, charon=run([charon, "version"], root, timeout=30).strip()))
    return read(artifact)


_LAWS = """
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.TypedStorage

theorem rollback (ctx : Context) (s t : State) (e : HostError)
    (failed : runTx (initializeLedger ctx) s = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl :=
  failed_storage failed
"""
_PAIR = """
theorem committed (ctx : Context) (s mid t : State)
    (first : (cell0 ctx).put value0 s = .ok mid)
    (second : (cell1 ctx).put value1 mid = .ok t) :
    runTx (initializeLedger ctx) s = (.ok (), t) ∧
    (cell1 ctx).read t = .ok (some value1) ∧
    ((cell0 ctx).slot ≠ (cell1 ctx).slot → (cell0 ctx).read t = .ok (some value0)) := by
  obtain ⟨run, last, prev, _⟩ := pair_commit (M := Unit) (U := Unit) _ _ _ _ first second
  exact ⟨run, last, prev⟩

theorem second_failure (ctx : Context) (s mid : State) (e : HostError)
    (first : (cell0 ctx).put value0 s = .ok mid)
    (second : (cell1 ctx).put value1 mid = .error e) :
    runTx (initializeLedger ctx) s = (.error e, rollbackChild s mid) :=
  (pair_second_failure _ _ _ _ first second).1
"""


def plan(subject):
    from .storage_transition import render
    schema, model = subject["schema"], subject["transition"]
    result = codec_generator.plan(schema)
    require(not result["diagnostics"], "incomplete codec schema")
    writes = model["writes"]
    if model["format"] == "srbl-ttl-v1":
        generated, names, laws, assumption = ttl_transition.plan(model, schema, result)
    elif model["format"] == "srbl-storage-operation-v1":
        generated, names, laws, assumption = storage_operations.plan(model, schema, result)
        if any(storage_operations.checked_fields(w) for w in [model, *subject.get("writers", [])]):
            generated = "import SorobanLean.SDK.CheckedRecord\n" + generated
            assumption += " Checked i128 results fit the modeled width. Compiler lowering remains assumed."
        if subject.get("writers"):
            extra, history = keyed_history.generate(model, subject["writers"], schema, result)
            generated = "import SorobanLean.SDK.KeyedInvariant\nimport SorobanLean.SDK.KeyedInterleave\nimport SorobanLean.SDK.InstalledHistory\n" + generated
            names += extra
            laws += history
            if subject.get("record_policy"):
                claims, uses_products, policy = keyed_policy.generate(subject)
                generated = "import SorobanLean.SDK.InstalledInvariant\n" + generated
                if uses_products:
                    generated = "import SorobanLean.SDK.RecordBounds\n" + generated
                names += claims
                laws += policy
                if "History.policy_all_edits" in claims:
                    generated = "import SorobanLean.SDK.SnapshotRead\n" + generated
                    assumption += (" The record slot denotes the same-named getter. Absence and decoding failure "
                                   "do not satisfy the policy. Local writers and their installed same-contract calls are checked. "
                                   "Initial and snapshot preservation premises remain open.")
                else:
                    assumption += (" The record slot denotes the same-named getter. Absence and decoding failure "
                               "do not satisfy the policy. Initial, successful edit, boundary and same-contract "
                               "preservation premises remain open.")
            assumption += (" Histories use decoded arguments, a fixed context and the listed local writers. "
                           "Adaptive scripts require a successful child slot frame or a distinct-contract direct edit. "
                           "Canonical dispatch covers selected writer names and runtime arguments at a supplied "
                           "contract ID. Installed dispatch checks the restored code bytes and digest at each call. History boundaries are supplied snapshots. Ledger authenticity, SHA-256 correspondence, VM execution and general external dispatch remain open.")
    elif model["format"] == "srbl-map-builder-v1":
        inputs, output = _check_builder(schema, result, model)
        generated = "import SorobanLean.SDK.GuestArguments\n" + map_builder_transition.render(model)
        names = ["populated", "failed_save"]
        laws = map_builder_transition.laws(model)
        extra, abi = map_builder_transition.abi_laws(model, inputs, output)
        names += extra + ["abi_export", "abi_export_full"]
        laws += abi + map_builder_transition.export_law(model, inputs)
        assumption = ("Modeled guest argument admission in a supplied frame and ordered Map.set calls. "
                      "Boxed input export permits frame extension. Actual intermediate allocation and trap lowering remain open.")
        if "loaded" in model:
            generated = "import SorobanLean.SDK.MapReadback\n" + generated
            names += ["missing_map", "load_failure", "untouched", "raw_post"]
            laws += map_builder_transition.loaded_laws(model) + map_builder_transition.raw_post(model)
            assumption += " Typed readback requires a canonical map. Raw readback needs only an ordered map at the same key."
        sums, accounting = map_builder_transition.accounting_laws(model, schema, inputs)
        if sums:
            generated = "import SorobanLean.SDK.TypedMapAccounting\n" + generated
            names += sums
            laws += accounting
            for index, init in enumerate(subject.get("writers", [])):
                related, proof = ledger_accounting.generate(model, init, index, inputs, sums)
                names += related
                laws += proof
            if subject.get("writers"):
                generated = "import SorobanLean.SDK.LazyMapRead\n" + generated
                assumption += (" Ledger comparisons use extracted persistent i128 cells. "
                               "Their relationship to each field is conditional on prior agreement.")
            assumption += (" Field sums use mathematical integers over canonical records. "
                           "Reconciliation requires separately established external totals.")
    elif model["format"] == "srbl-map-read-v1":
        generated = map_read_transition.render(model)
        names = map_read_transition.NAMES
        method = model["endpoint"].split("::")[-1]
        functions = [fn for fn in schema.get("functions", []) if fn["name"] == method]
        record = model["record"].split("::")[-1]
        require(len(functions) == 1 and
                [p["type"] for p in functions[0]["inputs"]] == ["Address"] and
                functions[0]["outputs"] == [{"kind": "Option", "args": [record]}],
                "read ABI does not match extracted address and optional record")
        slots = [result["abi_codecs"].get(f"{method}::{side}:0") for side in ("input", "output")]
        require(all(slots), "missing read ABI codec")
        laws = map_read_transition.laws(model, *slots)
        if subject.get("writers"):
            writer_slots = {}
            for writer in subject["writers"]:
                if writer["format"] == "srbl-map-builder-v1":
                    writer_slots[writer["endpoint"]] = _check_builder(schema, result, writer)
                    if "loaded" in writer:
                        generated = "import SorobanLean.SDK.MapReadback\n" + generated
                    generated = "import SorobanLean.SDK.MapBuilder\n" + generated
            extra, chained = transition_chain.generate(model, subject["writers"], *slots, writer_slots)
            generated = "import SorobanLean.SDK.WriteSequence\n" + generated
            names = names + extra
            laws += chained
            history_names, history_laws = map_history.generate(model, subject["writers"], *slots)
            if history_names:
                generated = "import SorobanLean.SDK.EndpointHistory\n" + generated
                names += history_names
                laws += history_laws
        assumption = ("Outer map admission and ordered raw entries. "
                      "Only the requested record is decoded. Conversion panic is a modeled failure. Guest export uses the supplied frame. "
                      "Edit laws assume a typed initial map and successful modeled batch, independent of Rust writers.")
    else:
        generated = render(writes, model["endpoint"].split("::")[0])
        names = ["rollback"]
        laws = _LAWS
        if len(writes) == 2:
            names += ["committed", "second_failure"]
            laws += "\n" + _PAIR
        generated = "import SorobanLean.SDK.WriteSequence\n" + generated
        names.append("final_values")
        laws += transition_chain.final_values(writes)
        assumption = "Ordered decoded writes projected from Wasm-target rlib LLBC."
    if any("loaded" in w for w in subject.get("writers", [])):
        assumption += " Typed writer chains assume a canonical map. Raw chains assume ordering and a successful writer return. Histories use decoded writer inputs, a fixed context and an initially present ordered map."
    result["theorems"] = ["RecordProof.Ledger." + name for name in names]
    header, body = generated.split("namespace RecordProof.Ledger", 1)
    result["source"] = "\n".join([header.replace("import CodecProof\n", ""),
        result["source"].split("end SrblTypes\n", 1)[0], "end SrblTypes",
        "namespace RecordProof.Ledger" + body, laws,
        "end RecordProof.Ledger", theorem_commands(result["theorems"], True),
        dependency_commands(result["theorems"]), "#assert_module_standard_axioms", ""])
    result["assumptions"].append(assumption + " Extraction, SDK, production host and linked Wasm correspondence remain open.")
    return result


def _subject(schema, model, projections):
    subject = dict(schema=schema, transition=model)
    if model["format"] == "srbl-storage-operation-v1" and model["operation"] == "get":
        writers = [w for _, w in sorted(projections.items()) if keyed_history.matches(w, model)]
        if writers:
            subject["writers"] = [{k: v for k, v in w.items() if k != "source"} for w in writers]
    if model["format"] == "srbl-map-builder-v1":
        initializers = [w for _, w in sorted(projections.items()) if ledger_accounting.matching_cells(w, model)[1]]
        if initializers:
            subject["writers"] = [{k: v for k, v in w.items() if k != "source"} for w in initializers]
    if model["format"] == "srbl-map-read-v1":
        writers = [w for _, w in sorted(projections.items()) if transition_chain.matching_slot(w, model) is not None]
        if writers:
            subject["writers"] = [{k: v for k, v in w.items() if k != "source"} for w in writers]
    return subject


def _projections(doc, keys, index, dispatches=None):
    models, gaps = {}, {}
    for key in keys:
        try:
            flow = {} if dispatches is None else dispatches.setdefault(key, {})
            models[key] = project(doc, index[key]["source"], key.split("::")[-1], dispatch=flow)
        except ERRORS + (IndexError, AttributeError, RecursionError) as exc:
            gaps[key] = str(exc) or "unsupported projection"
    return models, gaps


def _reason(exc, out):
    return str(exc).replace(str(out.resolve()), "<run>")[:500] or "unsupported projection"


def _writer_artifact(schema, package, path):
    pin = digest(path)
    require(path.suffix == ".wasm" and package["wasm"] == schema["wasm_sha256"] == pin and
            package["schema"] == fingerprint(schema), "different writer dispatch artifact")
    return pin


def attach(report, out, library, workspace, name, project_info, package):
    """Emit one disposition for every discovered endpoint, with no assurance promotion."""
    base = out / "correspondence" / package["directory"]
    dest = base / "transitions"
    index = report["repository"]["endpoint_index"]
    keys = sorted(k for k in report["repository"]["inventory"] if k.startswith(name + "::"))
    rows = {k: dict(status="open", correspondence="open", format="srbl-transition-evidence-v2") for k in keys}
    if not keys:
        return rows
    try:
        require(package.get("codec_status") == "replayed", "complete package codec replay unavailable")
        schema = read(base / "schema.json")
        doc = capture(workspace, report["inputs"], name, project_info["project"], dest, library)
        require([t["key"] for t in doc["translated"]["target_information"]] == ["wasm32v1-none"],
                "different extraction target")
    except ERRORS + (IndexError, AttributeError) as exc:
        for row in rows.values():
            row["diagnostic"] = _reason(exc, out)
        return rows
    dispatches = {}
    projections, gaps = _projections(doc, keys, index, dispatches)
    for i, key in enumerate(keys):
        row = rows[key]
        if dispatches.get(key):
            row["dispatch"] = dispatches[key]
        if key in gaps:
            row["diagnostic"] = gaps[key]
            continue
        try:
            model = projections[key].copy()
            folder = dest / str(i)
            folder.mkdir()
            source = model.pop("source")
            (folder / "GeneratedLedger.lean").write_text(source)
            write_json(folder / "trace.json", model)
            row.update(status="projected", directory=str(i), writes=len(model["writes"]),
                       trace=digest(folder / "trace.json"), generated=digest(folder / "GeneratedLedger.lean"))
            if model["format"] in ("srbl-storage-operation-v1", "srbl-ttl-v1"):
                row.update(operation=model["operation"], durability=model["durability"])
            subject = _subject(schema, model, projections)
            policy = keyed_policy.bind(subject, report)
            if policy is not None:
                row["record_policy"] = policy
            if subject.get("writers"):
                row["chains"] = [w["endpoint"] for w in subject["writers"]]
                if model["format"] == "srbl-storage-operation-v1":
                    wasm = Path(project_info["wasm"]["path"]).resolve()
                    require(wasm.is_relative_to(out.resolve()), "writer Wasm outside run")
                    row["dispatch_wasm"] = dict(path=str(wasm.relative_to(out.resolve())),
                                                sha256=_writer_artifact(schema, package, wasm))
            proof = codec_replay._replay(subject, library, folder / "proof",
                                         generator=plan, scope="decoded_storage_projection")
            require(proof["status"] == "replayed", "transition replay incomplete")
            if policy:
                row["record_policy"] = keyed_policy.replayed(policy, subject, proof["statements"])
            write_json(folder / "proof/report.json", proof)
            row.update(status="checked_under_model", statements=proof["statements"],
                       proof=proof["proof"], assumptions=proof["assumptions"])
        except ERRORS + (IndexError, AttributeError, RecursionError) as exc:
            row["diagnostic"] = _reason(exc, out)
    return rows


def inspect(folder, report, package, base, check):
    """Regenerate from pinned compiler bytes. Do not execute saved Lean or scripts."""
    from .theorem_registry import _audited
    root = base / "transitions"
    rows = {k: v.get("transition") for k, v in report["strict"]["endpoints"].items()
            if k.startswith(package + "::")}
    if not any(rows.values()) and not root.exists():
        return  # Historical strict receipts without transition evidence.

    def pinned(path):
        pin = report["artifacts"].get(str(path.relative_to(folder)))
        require(pin and path.resolve().is_relative_to(folder.resolve()) and digest(path) == pin,
                f"changed transition artifact {path.name}")
        return path

    doc = None
    for i, key in enumerate(sorted(rows)):
        row = rows[key]
        require(row and row["correspondence"] == "open" and
                row["status"] in ("open", "projected", "checked_under_model"), "invalid transition level")
        if row["status"] == "open":
            require(row.get("diagnostic") and not row.get("statements"), "unexplained transition gap")
            if not row.get("dispatch"):
                continue
        if doc is None:
            doc = read(pinned(root / "contract.llbc"))
            require([t["key"] for t in doc["translated"]["target_information"]] == ["wasm32v1-none"],
                    "wrong transition target")
            pinned(root / "build.json")
            dispatches = {}
            projections, _ = _projections(doc, sorted(rows), report["repository"]["endpoint_index"], dispatches)
        if "dispatch" in row or row.get("format") == "srbl-transition-evidence-v2":
            require(row.get("dispatch") and row["dispatch"] == dispatches[key], "different dispatcher evidence")
        if row["status"] == "open":
            continue
        require(row["directory"] == str(i), "different transition ordinal")
        dest = root / str(i)
        require(key in projections, "unresolved projected endpoint")
        model = projections[key].copy()
        generated = pinned(dest / "GeneratedLedger.lean")
        trace = pinned(dest / "trace.json")
        require(model.pop("source") == generated.read_text() and row["generated"] == digest(generated)
                and row["trace"] == digest(trace) and fingerprint(model) == fingerprint(read(trace))
                and row["writes"] == len(model["writes"]), "different transition projection")
        require(row.get("operation") == model.get("operation") and
                row.get("durability") == model.get("durability"), "different storage operation")
        if row["status"] == "projected":
            require(row.get("diagnostic") and not row.get("statements"), "unexplained proof gap")
            continue
        proof = dest / "proof"
        receipt = read(pinned(proof / "report.json"))
        subject = _subject(read(pinned(base / "schema.json")), model, projections)
        require(row.get("chains", []) == [w["endpoint"] for w in subject.get("writers", [])],
                "different transition chains")
        if model["format"] == "srbl-storage-operation-v1" and subject.get("writers"):
            artifact = row["dispatch_wasm"]
            path = Path(artifact["path"])
            require(not path.is_absolute() and ".." not in path.parts, "invalid writer Wasm path")
            pin = _writer_artifact(subject["schema"], report["strict"]["packages"][package], pinned(folder / path))
            require(artifact["sha256"] == pin, "different writer Wasm digest")
        policy = keyed_policy.bind(subject, report)
        require(row.get("record_policy") == keyed_policy.replayed(policy, subject, receipt["statements"]),
                "different record policy")
        expected = plan(subject)
        require(receipt["schema_sha256"] == fingerprint(subject), "changed transition subject")
        require(receipt["scope"] == "decoded_storage_projection" and receipt["status"] == "replayed"
                and receipt["host_correspondence"] == receipt["sdk_correspondence"] == "open"
                and receipt["assumptions"] == row["assumptions"] == expected["assumptions"]
                and receipt["statements"] == row["statements"]
                and sorted(row["statements"]) == sorted(expected["theorems"]), "different transition claims")
        sources = [pinned(proof / stage / "CodecProof.lean") for stage in ("initial", "replay")]
        logs = [pinned(proof / stage / "CodecProof.log") for stage in ("initial", "replay")]
        require(sources[0].read_text() == expected["source"] and
                digest(sources[0]) == row["proof"] == receipt["proof"], "different transition proof")
        _, _, uses = _audited(*sources, *logs, row["statements"])
        require(receipt["theorem_dependencies_sha256"] == fingerprint(uses), "changed transition theorem edges")
        for stage in ("initial", "replay"):
            checked = read(pinned(proof / stage / "checked.json"))
            for field in ("statements", "dependencies", "theorem_dependencies_sha256", "proof", "lean_toolchain"):
                require(checked[field] == receipt[field], f"different transition {field}")
        for src, pin in receipt["dependencies"].items():
            check(src, pin)


def _check_builder(schema, result, model):
    method = model["endpoint"].split("::")[-1]
    functions = [fn for fn in schema.get("functions", []) if fn["name"] == method]
    expected = [t.split("::")[-1] for t in model["inputs"]]
    require(len(functions) == 1 and not functions[0]["outputs"] and
            [arg["type"] for arg in functions[0]["inputs"]] == expected and
            all(f"{method}::input:{i}" in result["abi_codecs"] for i in range(len(expected))),
            "map writer ABI mismatch")
    bindings = result["abi_codecs"]
    require(f"{method}::output:0" in bindings, "missing unit return codec")
    return [bindings[f"{method}::input:{i}"] for i in range(len(expected))], bindings[f"{method}::output:0"]
