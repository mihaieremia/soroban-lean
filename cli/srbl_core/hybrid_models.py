"""Stateful obligations share a fresh scanner inventory with source verification."""
from argparse import Namespace
from pathlib import Path

from . import storage_workflow, transfer
from .evidence import fingerprint
from .execution import require, write_json
from .manifest import shape, string
from .pipeline import ERRORS

FORMAT = "srbl-hybrid-spec-v1"
STORAGE = {"srbl-storage-invariant-v1", "srbl-slots-v1"}


def split(document, scan):
    """Separate explicitly scoped model checks from source requirements."""
    if document is None:
        return None, []
    require(isinstance(document, dict), "expected a specification object")
    if document.get("format") in STORAGE:
        require(len(scan["packages"]) == 1, "use srbl-hybrid-spec-v1 to choose a state package")
        package, = scan["packages"]
        document = dict(format=FORMAT, stateful=[dict(id=document["id"], kind="storage",
                                                       package=package, specification=document)])
    if document.get("format") != FORMAT:
        return document, []
    require(document.keys() <= {"format", "stateful", "source"} and
            isinstance(document.get("stateful"), list) and document["stateful"],
            "expected one or more stateful checks")
    source = document.get("source")
    require("source" not in document or isinstance(source, dict), "expected a source specification")
    ids = set()
    for item in document["stateful"]:
        require(isinstance(item, dict) and item.get("kind") in ("storage", "transfer"), "unknown check")
        storage = item["kind"] == "storage"
        shape(item, ("id", "kind", "package", "specification" if storage else "endpoint"), "stateful check")
        require(string(item["id"]) and item["id"] not in ids, "invalid or duplicate check ID")
        ids.add(item["id"])
        require(item["package"] in scan["packages"], "unknown stateful package")
        if storage:
            spec = item["specification"]
            require(isinstance(spec, dict) and spec.get("format") in STORAGE and item["id"] == spec["id"],
                    "expected an identified storage invariant with matching ID")
        else:
            require(string(item["endpoint"]), "expected a transfer endpoint")
    return source, document["stateful"]


def verify(item, scan, library, directory, *, inferred=False):
    directory.mkdir(parents=True)
    package = item["package"]
    project = scan["packages"][package]
    doc = directory / "requirement.json"
    write_json(doc, item)
    artifact = directory / "binding"
    try:
        if item["kind"] == "transfer":
            result = transfer.check(scan, library, artifact, package, item["endpoint"])
        else:
            path = directory / "spec.json"
            write_json(path, item["specification"])
            result = storage_workflow.verify(Namespace(spec=path, package=package, soroban_lean=library,
                workspace=Path(scan["workspace"]), out=artifact), inventory=scan)
    except ERRORS as error:
        result = dict(exit_code=3, status="open", diagnostics=[str(error)])
    successful = (result.get("replay") == "passed" and result.get("theorem_types") and
                  result.get("sha256") and result["status"] in ("checked_under_model", "refuted_under_model"))
    status = result["status"] if successful else "open"
    endpoints = [item["endpoint"]] if item["kind"] == "transfer" else list(result.get("bindings", {}))
    summary = dict(id=item["id"], source=item["kind"], intent="locked", proof=status, status=status,
                   entrypoints=[package + "::" + name for name in endpoints], correspondence="open",
                   diagnostics=result.get("diagnostics", []), assumptions=result.get("assumptions", []),
                   theorem_types=result.get("theorem_types", {}), replay=result.get("replay"),
                   checks=[], predicate=item, sha256=fingerprint(item), receipt=result.get("sha256"),
                   model_report=f"stateful/{directory.name}/binding/report.json",
                   dependencies_sha256=fingerprint(dict(lock=scan["lockfile"]["after_sha256"],
                                                         wasm=project["wasm"]["sha256"])))
    for key in ("successful_calls", "history_accounting"):
        if key in result:
            summary[key] = result[key]
    if inferred:
        summary.update(intent="inferred", locked=False)
    if "counterexample" in result:
        summary["counterexample"] = result["counterexample"]
    if not (artifact / "report.json").is_file():
        artifact.mkdir(exist_ok=True)
        write_json(artifact / "report.json", result)
    write_json(directory / "result.json", summary)
    return summary, result["exit_code"] if successful else 3
