"""Bind repository evidence to scanned artifacts. Never promote projections to correspondence."""
import json
from pathlib import Path
import subprocess

from . import host
from .evidence import fingerprint
from .execution import digest, require, write_json
from .pipeline import ERRORS, read
from .repository_report import assurance


def contract_invariant(spec, scan, library, directory):
    from .invariant_compiler import check_contract
    from .storage_binding import bind
    endpoints = sorted(pkg + "::" + ep["name"] for pkg, project in scan["packages"].items()
                       for ep in project["endpoints"])
    require(endpoints and len(endpoints) == len(set(endpoints)), "expected unique ABI endpoints")
    directory.mkdir(parents=True)
    bindings = _attempt(lambda: bind(scan, library, directory / "bindings"))
    result = check_contract(spec, endpoints, directory / "proof", library,
                            bindings=bindings if "endpoints" in bindings else None, scan=scan)
    # The induction proof is conditional on the transition premises. Keep the
    # requested invariant open until each extracted transition discharges them.
    row = dict(id=spec["name"], source="invariant", kind="accounting", intent="locked",
               proof="open", status="open", entrypoints=endpoints, correspondence="open",
               diagnostics=[*bindings.get("diagnostics", []), *result.get("diagnostics", []),
                            "Contract invariant requires source proofs of the transition premises."],
               assumptions=result.get("assumptions", []), checks=[], predicate=spec,
               sha256=fingerprint(spec), model_status=result.get("model_status", "open"),
               model_evidence=dict(statements=result.get("statements", {}),
                                   replay=result.get("model_replay", {}).get("status", "open"),
                                   obligations=result["obligations"],
                                   storage_composition=result.get("storage_composition", {})),
               model_report=f"stateful/{directory.name}/proof/invariant.json",
               dependencies_sha256=fingerprint({k: p["wasm"]["sha256"] for k, p in scan["packages"].items()}))
    write_json(directory / "result.json", row)
    return row, 3


def _attempt(action):
    try:
        return action()
    except ERRORS + (subprocess.CalledProcessError,) as exc:
        return dict(status="open", diagnostics=[str(exc)])


def inventories(workspace, directory):
    from . import sdk_inventory, host_dependencies
    metadata = subprocess.run(["cargo", "metadata", "--offline", "--locked", "--format-version", "1"],
                              cwd=workspace, capture_output=True, timeout=120)
    require(metadata.returncode == 0, metadata.stderr.decode(errors="replace")[-2000:])
    packages = json.loads(metadata.stdout)["packages"]
    rows = []
    for package in sorted(packages, key=lambda x: x["id"]):
        name = package["name"]
        if name not in ("soroban-sdk", "soroban-env-host"):
            continue
        root = Path(package["manifest_path"]).parent
        module = sdk_inventory if name == "soroban-sdk" else host_dependencies
        data = _attempt(lambda: module.inventory(root))
        path = directory / f"inventory-{len(rows)}.json"
        write_json(path, data)
        rows.append(dict(crate=name, version=package["version"], file=path.name,
                         sha256=digest(path), diagnostics=data.get("diagnostics", [])))
    return dict(crates=rows, scope="Cargo resolution including native dependencies; source candidates only")


def _package(name, project, workspace, library, directory):
    from . import macro_resolution, type_compiler, codec_replay, theorem_registry, codec_correspondence
    directory.mkdir()
    wasm = Path(project["wasm"]["path"])
    pin = project["wasm"]["sha256"]
    require(digest(wasm) == pin, "scanned Wasm changed")
    crate = (workspace / project["project"]["contract"]).parent
    imports = _attempt(lambda: host.report(wasm))
    write_json(directory / "host.json", imports)
    capture = _attempt(lambda: macro_resolution.capture(workspace, name, directory / "macro",
                        default_features="--no-default-features" not in project["project"].get("feature_flags", []),
                        features=project["project"].get("features", []),
                        target_dir=library / ".srbl/strict-build" / fingerprint(str(workspace))))
    if capture.get("status") == "captured":
        require(capture["features"] == sorted(project["project"]["features"]) and
                capture["sdk_version"] in project["project"]["sdk"], "different expansion build configuration")
    expanded = directory / "macro/expanded.rs" if capture.get("status") == "captured" else None
    if expanded:
        require(digest(expanded) == capture["expanded_sha256"], "changed expansion")
    schema = _attempt(lambda: type_compiler.extract(wasm, crate=crate, expanded=expanded))
    write_json(directory / "schema.json", schema)
    codecs = _attempt(lambda: codec_replay.replay_wasm(
        wasm, library, directory / "codecs", crate=crate, expanded=expanded)) if (
        schema.get("wasm_sha256") == pin) else dict(status="open", diagnostics=["schema unavailable"])
    if codecs.get("statements"):
        require(codecs["schema_sha256"] == fingerprint(schema), "codec schema changed")
    if expanded:
        macro_resolution.validate_capture(directory / "macro", capture["sha256"])
    traits = _attempt(lambda: codec_correspondence.replay(
        schema, expanded.read_text(), library, directory / "traits", macro=capture)) if (
        expanded and schema.get("types")) else dict(status="open", diagnostics=["no expanded custom types"])
    if traits.get("statements"):
        require(traits["model_statements"] == codecs.get("statements"), "different concrete codec statements")
    sdk = project["project"]["sdk"]
    from . import native_codec
    native = _attempt(lambda: native_codec.replay(library, directory, sdk, codecs))
    guest = _attempt(lambda: native_codec.replay(library, directory, sdk, codecs, address=True))
    registry = {}
    if len(sdk) == 1 and capture.get("sha256") and codecs.get("statements"):
        registry = _attempt(lambda: theorem_registry.register_codec(
            library, library / ".srbl/theorem-registry", capture, codecs, directory / "codecs", sdk[0],
            workspace=workspace, capture_dir=directory / "macro"))
    require(digest(wasm) == pin, "Wasm changed during strict verification")
    if expanded:
        require(digest(expanded) == capture["expanded_sha256"], "changed expansion during replay")
    return dict(wasm=pin, sdk=sdk, native_codec=native, guest_address=guest, expansion=capture.get("sha256"), schema=fingerprint(schema),
                imports=[dict(symbol=r["module"] + "." + r["export"], name=r.get("name"),
                              status=r["status"], limitations=r["limitations"], correspondence="open")
                         for r in imports.get("imports", [])],
                import_inventory="scanned" if imports.get("wasm_sha256") == pin else "open",
                trait_status=traits.get("status", "open"),
                trait_statements={key: pin for key, pin in traits.get("statements", {}).items()
                                  if key not in traits.get("model_statements", {})},
                trait_obligations=traits.get("unresolved", []),
                registry_status=registry.get("status", "open"), registry_reason=registry.get("reason"),
                codec_status=codecs.get("status", "open"), statements=codecs.get("statements", {}),
                assumptions=[*codecs.get("assumptions", []), *traits.get("assumptions", []),
                             *native.get("assumptions", []), *guest.get("assumptions", [])], registry=registry.get("entries", {}),
                diagnostics=[d for stage in (imports, schema, capture, codecs, registry, traits, native, guest)
                             for d in stage.get("diagnostics", [])])


def dependency_summary(binding):
    graph = binding.get("dependency_graph", {})
    return dict(status=graph.get("status", "open"), sha256=graph.get("sha256"),
                nodes=len(graph.get("nodes", [])), unresolved=len(graph.get("unresolved", [])))


def assessment(report, packages, storage, transfer=None):
    evidence = assurance(report)
    index = report["repository"].get("endpoint_index", {})
    endpoints = {}
    for name, scopes in evidence["endpoints"].items():
        package = packages.get(name.split("::")[0], {})
        closure = index.get(name, {}).get("closure", {})
        binding = storage.get("endpoints", {}).get(name, {})
        gaps = []
        if not scopes["source"] or any(scopes[k] for k in ("adapter", "model", "unresolved")):
            gaps.append("source")
        if closure.get("status") != "complete" or closure.get("unresolved") or (
                dependency_summary(binding)["status"] != "resolved" or dependency_summary(binding)["unresolved"]):
            gaps.append("helper closure")
        if package.get("import_inventory") != "scanned":
            gaps.append("import inventory")
        if binding.get("operations") or binding.get("status") != "checked_under_model":
            gaps.append("storage correspondence")
        # No complete certificates currently flow into the repository runner.
        # An empty import table does not establish guest entry/return semantics.
        semantics = package.get("sdk_semantics") or {}
        if semantics.get("semantics") != "modeled":
            gaps.append(f"SDK {', '.join(semantics.get('sdk') or []) or 'undetected'} semantics "
                        f"({semantics.get('semantics', 'undetected')})")
        gaps.extend(["SDK correspondence", "production host"])
        compiled_ids = {row["claim"] for row in (transfer or {}).get("claims", [])
                        if row["endpoint"] == name and row["status"] == "proved_under_assumptions"
                        and row.get("statements", {}).get("compiled_claim")}
        if not compiled_ids or compiled_ids != set(scopes["source"]) or (
                transfer.get("coverage", {}).get(name) != "covered"):
            gaps.append("compiled execution")
        else:
            gaps.append("compiled execution assumptions")
        claims = []
        for row in report["obligations"]:
            if name not in row["entrypoints"]:
                continue
            scope = next((k for k, ids in scopes.items() if row["id"] in ids), "unresolved")
            model = row.get("model_evidence", {})
            checked = bool(model.get("statements") and model.get("replay") == "passed")
            level = {"source": "L3", "model": "L2"}.get(scope, "L2" if checked else "L0")
            claims.append(dict(id=row["id"], level=level,
                               compiled="conditional" if row["id"] in compiled_ids else "open",
                               model_evidence=checked, model_statements=model.get("statements", {}),
                               scope=scope, replay=row.get("replay"), status=row["status"],
                               sdk_semantics=semantics.get("semantics", "undetected"),
                               assumptions=list(dict.fromkeys([*row.get("assumptions", []),
                                            *(a for c in row.get("checks", []) if c.get("endpoint") == name
                                              for a in c.get("assumptions", [])),
                                            *([semantics["assumption"]] if semantics.get("assumption") else [])]))))
        endpoints[name] = dict(open=gaps, claims=claims, closure=closure.get("status", "open"),
                               storage_status=binding.get("status", "open"),
                               storage_statements=binding.get("statements", {}),
                               storage_diagnostics=binding.get("diagnostics", []),
                               opaque=binding.get("subject", {}).get("opaque_callees", []),
                               dependencies=dependency_summary(binding),
                               assumptions=[*report["assumptions"], *package.get("assumptions", []),
                                            *binding.get("assumptions", [])])
    return endpoints


def attach(report, out, args):
    root = out / "correspondence"
    root.mkdir()
    scan = read(out / "scan/report.json")
    workspace = Path(scan["workspace"])
    library = args.soroban_lean.resolve()
    inventory = _attempt(lambda: inventories(workspace, root))
    packages = {}
    from . import codec_replay, transition_report
    transitions = {}
    with codec_replay.session():
        for i, (name, project) in enumerate(sorted(scan["packages"].items())):
            dest = root / str(i)
            from .sdk_versions import toolchain
            with toolchain(project.get("toolchain_applied")):
                packages[name] = dict(_attempt(lambda: _package(name, project, workspace, library, dest)),
                                      directory=str(i))
            packages[name]["sdk_semantics"] = project.get("sdk_selection") or dict(
                semantics="undetected", sdk=project["project"].get("sdk") or [],
                assumption="SDK semantics were not detected for this package; claims use the SDK 30 models.")
            transitions.update(transition_report.attach(report, out, library, workspace, name, project, packages[name]))
            wasm = Path(project["wasm"]["path"]).resolve()
            require(wasm.is_relative_to(out.resolve()) and digest(wasm) == project["wasm"]["sha256"],
                    "strict check requires original scanned Wasm")
            report["artifacts"][str(wasm.relative_to(out.resolve()))] = digest(wasm)
    from .storage_binding import bind
    prior = out / "stateful/0/bindings/report.json"
    storage = read(prior) if prior.is_file() else _attempt(lambda: bind(scan, library, root / "storage"))
    from . import sdk_links
    sdk_links.resolve(root, library / ".srbl/sdk-index", inventory, packages, storage)
    transfer = (_attempt(lambda: compiled(report, out, library, root / "compiled"))
                if assurance(report)["counts"]["source"] else
                dict(status="open", diagnostics=["no source proof to transfer"]))
    endpoints = assessment(report, packages, storage, transfer)
    for key, row in endpoints.items():
        row["transition"] = transitions.get(key, dict(status="open", correspondence="open",
                                                       diagnostic="unresolved package"))
    strict = dict(format="srbl-correspondence-v1", status="incomplete", inventory=inventory,
                  endpoints=endpoints, packages=packages, compiled=transfer, storage=storage.get("status", "open"),
                  storage_report=str(prior.relative_to(out)) if prior.is_file() else "correspondence/storage.json")
    write_json(root / "storage.json", storage)
    write_json(root / "report.json", strict)
    for path in sorted(root.rglob("*")):
        if path.is_file() and path.suffix in (".lean", ".log", ".json", ".rs", ".mir", ".txt", ".llbc") and not (
                {"target", ".lake"} & set(path.relative_to(root).parts)):
            require(path.resolve().is_relative_to(root.resolve()), "invalid correspondence artifact")
            report["artifacts"][str(path.relative_to(out))] = digest(path)
    report["strict"] = strict
    if report["exit_code"] == 0:
        report.update(status="incomplete", exit_code=3)
    report["diagnostics"].append("Strict correspondence remains open. See correspondence/report.json.")


def compiled(report, out, library, destination):
    """Run the restricted transfer against an immutable pre-verdict snapshot."""
    import shutil
    import sys
    import tempfile
    from .hybrid import _receipt
    script = library / "scripts/compat/compiled_claim.py"
    require(script.is_file(), "missing compiled transfer tool")
    destination.mkdir()
    with tempfile.TemporaryDirectory(prefix="srbl-compiled-") as work:
        subject = Path(work).resolve()
        for rel, pin in report["artifacts"].items():
            src = (out / rel).resolve()
            dst = (subject / rel).resolve()
            require(src.is_relative_to(out.resolve()) and dst.is_relative_to(subject), "invalid subject path")
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
            require(digest(dst) == pin, "compiled subject changed")
        receipt = dict(report, sha256=fingerprint(report))
        write_json(subject / "hybrid.json", receipt)
        write_json(destination / "subject.json", receipt)
        _receipt(subject)
        with (destination / "transfer.log").open("w") as log:
            rc = subprocess.run([sys.executable, "-B", script, "--run", subject, "--out", destination / "proof",
                                 "--all", "--require-total", "--jobs", "2"],
                                stdout=log, stderr=subprocess.STDOUT, timeout=3600).returncode
        require(rc in (0, 3), "compiled transfer did not finish")
        result = read(destination / "proof/report.json")
        require(result.get("receipt") == receipt["sha256"] == _receipt(subject)["sha256"],
                "compiled evidence is unbound")
    return dict(status=result["status"], claims=[
        {k: row[k] for k in ("claim", "endpoint", "status", "statements") if k in row}
        for row in result["claims"]], coverage={name: row["status"]
                                                 for name, row in result["input_coverage"].items()})


def replay_view(report, folder, obligations=()):
    """Compare LLBC after checking each run's exact bytes and output path.

    Charon embeds an absolute dest_file. Only that field may be relocated.
    Original hashes remain in the receipt and are validated before comparison.
    The caller supplies a private copy of the invariant obligations.
    """
    import copy
    strict = copy.deepcopy(report.get("strict"))
    storage = (strict or {}).get("storage_report", "stateful/0/bindings/report.json")
    if not storage or storage not in report["artifacts"]:
        return strict
    bindings = read(folder / storage)
    require(digest(folder / storage) == report["artifacts"][storage], "changed storage evidence")
    normalized = {}

    def relocated(pin):
        if pin not in normalized:
            matches = [r for r, h in report["artifacts"].items() if h == pin and r.endswith("/contract.llbc")]
            if len(matches) != 1:
                return pin
            rel, = matches
            path = folder / rel
            require(digest(path) == pin, "changed dependency artifact")
            artifact = read(path)
            options = artifact["translated"]["options"]
            if options.get("dest_file") != str(path.resolve()):
                return pin
            options["dest_file"] = rel
            normalized[pin] = fingerprint(artifact)
        return normalized[pin]

    for key, row in (strict or {}).get("endpoints", {}).items():
        transition = row.get("transition", {})
        if transition.get("status") != "checked_under_model":
            continue
        package = strict["packages"][key.split("::")[0]]
        base = folder / "correspondence" / package["directory"] / "transitions"
        proof = base / transition["directory"] / "proof/report.json"
        for path, field in ((base / "build.json", "build_sha256"), (proof, "replay_sha256")):
            pin = report["artifacts"].get(str(path.relative_to(folder)))
            require(pin and path.resolve().is_relative_to(folder.resolve()) and digest(path) == pin,
                    "changed transition replay input")
            transition[field] = pin

    for name, binding in bindings.get("endpoints", {}).items():
        graph = binding.get("dependency_graph")
        if not graph or not graph.get("llbc_sha256"):
            continue
        endpoint = (strict or {}).get("endpoints", {}).get(name, {})
        original = fingerprint(graph)
        pin = graph.pop("sha256")
        require(pin == fingerprint(graph), "changed endpoint graph")
        graph["llbc_sha256"] = relocated(graph["llbc_sha256"])
        graph["sha256"] = fingerprint(graph)
        if endpoint.get("dependencies"):
            require(endpoint["dependencies"]["sha256"] == pin, "mismatched dependency graph")
            endpoint["dependencies"]["sha256"] = graph["sha256"]
        for item in obligations:
            for premise in item.get("model_evidence", {}).get("obligations", []):
                if premise.get("endpoint") != name or premise["kind"] != "simulation":
                    continue
                require(premise["dependency_graph_sha256"] == original, "mismatched simulation graph")
                premise["dependency_graph_sha256"] = fingerprint(graph)
                subject = premise.get("storage_subject")
                if subject:
                    require(subject == binding.get("subject"), "mismatched simulation subject")
                    subject["llbc_sha256"] = relocated(subject["llbc_sha256"])
    return strict


def _inspect_invariant(folder, report, row):
    """Match the visible open obligations to the audited invariant module and both runs."""
    from .theorem_registry import _audited

    def pinned(rel):
        path = (folder / rel).resolve()
        require(path.is_relative_to(folder.resolve()) and str(rel) in report["artifacts"] and
                digest(path) == report["artifacts"][str(rel)], "missing or changed invariant proof")
        return path

    path = Path(row["model_report"])
    model = read(pinned(path))
    if row.get("source") != "invariant" and model.get("format") != "srbl-contract-invariant-v1":
        return model
    require(model["format"] == "srbl-contract-invariant-v1" and
            row["entrypoints"] == model["inventory"] == sorted(report["repository"]["inventory"]) and
            row["sha256"] == model["spec_sha256"] == fingerprint(row["predicate"]) and
            row["assumptions"] == model["assumptions"] and row["model_status"] == model["model_status"],
            "different invariant subject")
    evidence = row["model_evidence"]
    require(all(evidence[key] == model[key] for key in ("statements", "obligations", "storage_composition"))
            and evidence["replay"] == model["model_replay"]["status"] == "passed",
            "different invariant obligation or replay summary")
    paths = [o for o in model["obligations"] if o["kind"].startswith("path_")]
    if paths or "path_inventory_sha256" in model:
        require(fingerprint(paths) == model["path_inventory_sha256"], "changed invariant paths")
    sources = [pinned(path.parent / stage / "Invariant.lean") for stage in ("", "replay")]
    logs = [pinned(path.parent / stage / "Invariant.log") for stage in ("", "replay")]
    require(digest(sources[0]) == model["proof_sha256"], "different invariant proof source")
    _, hashes, graph = _audited(*sources, *logs, model["statements"])
    require(graph == model["dependencies"] and all(model["model_replay"][k] == v for k, v in hashes.items()),
            "different invariant replay evidence")
    return model


def inspect(folder, report):
    """Check current source and dependency pins without invoking a compiler."""
    from .macro_resolution import validate_capture
    require("strict" in report and "repository" in report, "requires a strict repository run")
    strict = report["strict"]
    require(strict["format"] == "srbl-correspondence-v1" and
            "correspondence/report.json" in report["artifacts"] and
            read(folder / "correspondence/report.json") == strict, "missing or different strict report")
    require(sorted(strict["endpoints"]) == sorted(report["repository"]["inventory"]),
            "strict endpoint inventory differs")
    config = report["config"]
    workspace, library = Path(config["workspace"]), Path(config["soroban_lean"])
    changed = set()

    def check(root, path, pin):
        try:
            if digest(root / path) == pin:
                return
        except OSError:
            pass
        changed.add(str(root / path))

    for path, pin in report["inputs"]["sources"].items():
        check(workspace, path, pin)
    check(workspace, "Cargo.lock", report["inputs"]["lock"])
    for key in ("design", "spec"):
        if report["inputs"][key]:
            check(workspace, config[key], report["inputs"][key])
    for name, row in strict["packages"].items():
        base = folder / "correspondence" / row["directory"]
        require(base.resolve().is_relative_to(folder.resolve()), "invalid package artifact path")
        from . import transition_report
        transition_report.inspect(folder, report, name, base, lambda src, pin: check(library, src, pin))
        if row.get("expansion"):
            capture = validate_capture(base / "macro", row["expansion"])
            require(capture["package"] == name, "different macro subject")
            for path, pin in capture["inputs"].items():
                check(workspace, path, pin)
        for kind, subdir in (("native_codec", "native"), ("guest_address", "guest-address")):
            native = row.get(kind, {})
            if not native.get("sha256"):
                continue
            from .native_codec import validate
            directory = base / subdir
            def load_native(file, pin):
                path = directory / file
                require(report["artifacts"].get(str(path.relative_to(folder))) == pin and digest(path) == pin,
                        "changed native SDK evidence")
                return read(path)
            binding = load_native("bindings.json", native["sha256"])
            extraction = load_native("report.json", binding["sdk_report_sha256"])
            require(binding["slots"] == native["slots"] and binding["statements"] == native["statements"]
                    and binding["status"] == native["status"], "changed native SDK summary")
            validate(binding, base / "schema.json", read(base / "codecs/report.json"), extraction["pins"],
                     address=kind == "guest_address")
            for file, pin in native["checker"].items():
                check(library / "experiments/sdk-val-extraction", file, pin)
            for src, pin in extraction["pins"]["sources"].items():
                check(library, src, pin)
            for module, pin in binding["imports"].items():
                check(library, module.replace(".", "/") + ".lean", pin)
        for stage in ("codecs", "traits"):
            path = base / stage / "report.json"
            if str(path.relative_to(folder)) in report["artifacts"]:
                for src, pin in read(path)["dependencies"].items():
                    check(library, src, pin)
    for row in report["obligations"]:
        if row.get("source") == "invariant" and row.get("model_report"):
            require(row.get("model_evidence"), "missing invariant obligation summary")
        if row.get("model_evidence"):
            model = _inspect_invariant(folder, report, row)
            for src, pin in model["direct_imports"].items():
                check(library, src, pin)
    return dict(status="changed" if changed else strict["status"], changed=sorted(changed),
                endpoints=strict["endpoints"], receipt=report["sha256"],
                exit_code=4 if changed else report["exit_code"] or 3)
