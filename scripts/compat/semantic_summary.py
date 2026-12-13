"""Join typed discovery records without treating lexical matches as certificates."""
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import subprocess

from srbl_core import host_dependencies
from srbl_core.execution import digest, require, write_json

ROOT = Path(__file__).resolve().parents[2]
INDEX = Path(__file__).with_name("SemanticIndex.lean")


def lean_index(output):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with (output / "lean-build.log").open("w") as log:
        subprocess.run(["lake", "build", "SorobanLean"], cwd=ROOT, env=env, stdout=log,
                       stderr=subprocess.STDOUT, check=True, timeout=1800)
    command = ["lake", "env", "lean", str(INDEX.resolve())]
    log = subprocess.check_output(command, cwd=ROOT, env=env, text=True, timeout=600)
    rows = [json.loads(s.removeprefix("SRBL_DECL ")) for s in log.splitlines() if s.startswith("SRBL_DECL ")]
    decls = {row["name"]: row for row in rows}
    require(rows and len(decls) == len(rows), "empty or ambiguous Lean inventory")
    references = defaultdict(list)
    for row in rows:
        if row["kind"] == "theorem":
            for ref in row["statement_references"]:
                references[ref].append(row["name"])
    for name in decls:
        decls[name]["referenced_by_theorem_types"] = sorted(references[name])
    modules = sorted({row["module"] for row in rows})
    artifacts = {m: digest(ROOT / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean")) for m in modules}
    result = dict(olean_sha256=artifacts, index_sha256=digest(INDEX), counts=dict(Counter(r["kind"] for r in rows)),
                  scope="Imported non-internal SDK and Host names, including generated declarations. "
                        "A reference does not discharge a correspondence obligation.",
                  declarations={k: decls[k] for k in sorted(decls)})
    write_json(output / "lean.json", result)
    return result


def _model(qualified, declarations):
    # Only use namespace-qualified name candidates. Never transfer evidence
    # based on this association, including across SDK releases.
    pieces = qualified.split("::")
    if len(pieces) < 3 or pieces[0] != "soroban_sdk":
        return None
    owner, method = pieces[-2:]
    owner = {"Vec": "Vector"}.get(owner, owner)
    candidate = f"SorobanLean.SDK.{owner}.{method}"
    if declarations.get(candidate, {}).get("kind") == "definition":
        return candidate


def join(output, rows, host, lean):
    declarations = lean["declarations"]
    imports = {i["name"]: i for i in host["imports"]}
    methods = {}
    observations, conversions = Counter(), Counter()
    seen_imports = set()
    for name, config in rows.items():
        if config["status"] != "indexed":
            continue
        path = output / config["file"]
        require(digest(path) == config["sha256"], "changed SDK capture")
        typed = json.loads(path.read_bytes())
        require(typed["pins"]["host_catalog_sha256"] == host["host_catalog_sha256"], "catalog mismatch")
        for item in typed["symbols"]:
            method = methods.setdefault(item["sha256"], dict(symbol=item["symbol"], kind=item["kind"],
                lean_name_candidate=_model(item["symbol"], declarations), configurations={},
                source_correspondence="open", host_correspondence="open", replay="required"))
            require(method["symbol"] == item["symbol"] and name not in method["configurations"],
                    "duplicate SDK identity")
            edges = [imports[dep]["import_id"] for dep in item["host_dependencies"]]
            method["configurations"][name] = dict(disposition=item["disposition"], host_import_candidates=edges)
            observations[item["disposition"]] += 1
            if item["symbol"].endswith("::try_from_val"):
                conversions[item["disposition"]] += 1
            seen_imports.update(edges)
    write_json(output / "registry.json", methods)
    by_import = {i["import_id"]: dict(lean_model=i["lean_model"], found=i["lean_model"] in declarations,
                                      correspondence="open") for i in host["imports"]}
    return dict(observations=dict(observations), try_from_val_observations=dict(conversions),
                host_imports_with_sdk_candidate_edges=len(seen_imports),
                host_imports_without_sdk_candidate_edges=sorted(set(by_import) - seen_imports),
                distinct_declaration_fingerprints=len(methods),
                declaration_fingerprints_with_lean_name_candidate=sum(bool(r["lean_name_candidate"]) for r in methods.values()),
                models=by_import, found_host_models=sum(r["found"] for r in by_import.values()))


def summarize(args, source, rows):
    output = args.out
    host = host_dependencies.inventory(args.host, compiler=not args.host_source_only)
    require(host["version"] == "30.0.1" and host["host_catalog_sha256"] == source["host_catalog_sha256"],
            "expected matching protocol 30 host inventory")
    write_json(output / "host.json", host)
    from guest_inventory import capture
    guest = capture(args, rows, host)
    lean = lean_index(output)
    joined = join(output, rows, host, lean)
    counts = dict(Counter(r["status"] for r in rows.values()))
    files = {path: digest(output / path) for path in ("lean.json", "source.json", "matrix.json",
                                                       "host.json", "registry.json")}
    if guest["status"] == "indexed":
        files["guest.json"] = digest(output / "guest.json")
    report = dict(schema="srbl-semantic-inventory-v1", guest=guest, sdk_version=source["sdk_version"],
                  host_version=host["version"], host_identity=host["identity"],
                  configurations=counts, expected_configurations=len(rows),
                  requested_feature_selections=sum(len(r["requested"]) for r in rows.values()),
                  source_diagnostics=source["diagnostics"], host=host["coverage"], lean=lean["counts"],
                  host_body_count=len(host["nodes"]),
                  host_imports_with_unresolved_nodes=sum(bool(r["unresolved_nodes"]) for r in host["imports"]),
                  sha256=files, **joined, correspondence="open",
                  limitations=["Each configuration counts declaration observations separately.",
                               "Rustdoc excludes hidden and private items. Source candidates can include inactive branches.",
                               "THIR precedes monomorphization. Opaque, external, trait and indirect calls need review.",
                               "Lean references and matching names are inventory only. No import is certified here."])
    write_json(output / "summary.json", report)
    print(json.dumps({k: v for k, v in report.items() if k != "models"}, sort_keys=True))
    return 3 if counts.get("open") or source["diagnostics"] or not counts.get("indexed") else 0
