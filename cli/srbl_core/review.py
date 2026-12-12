"""Bind a human decision to one set of reviewed inputs, independently of proof verdicts."""
import hashlib
import json
from pathlib import Path
import re

from .evidence import fingerprint, resolved
from .execution import CheckError, digest, require
from .goals import unique_object
from .lean import statement_hashes
from .manifest import proof_names, shape, string


def _imports(log):
    """Cover transitive Lake dependencies, including definitions outside the project."""
    for line in reversed(log.read_text().splitlines()):
        if line.startswith("{") and '"importArts"' in line:
            sources = {}
            for name, files in json.loads(line, object_pairs_hook=unique_object)["importArts"].items():
                root, sep, rel = files[0][0].rpartition("/.lake/build/lib/lean/")
                path = Path(root) / Path(rel).with_suffix(".lean")
                sources[f"import/{name}"] = digest(path) if sep and path.is_file() else None
            return sources
    return {}


def build_review(run, goals, signatures, *, required=()):
    """Only call during a fresh check. Never load a verdict from a saved draft."""
    def read(name):
        return json.loads((run / name).read_bytes(), object_pairs_hook=unique_object)

    report, evidence, provenance = map(read, ("report.json", "evidence.json", "provenance.json"))
    require(report["version"] == 1 and report["status"] == "passed"
            and evidence["format"] == "srbl-evidence-v1"
            and provenance["format"] == "srbl-provenance-v1", "expected completed source verification")
    require(report["wasm_sha256"] == evidence["wasm_sha256"] == provenance["wasm_sha256"],
            "inconsistent Wasm inputs")
    inputs = dict(evidence["review"]["inputs"])
    imports = _imports(run / "lean-imports.log")
    inputs.update(imports)
    inputs.update({f"model/{k}": v for k, v in evidence["models"].items()})
    inputs.update({f"tool/{k}": fingerprint(v) for k, v in provenance["tools"].items()})
    for mode, package in provenance["packages"].items():
        inputs.update({f"{mode}/source/{k}": v for k, v in package["sources"].items()})
    signatures = signatures if signatures and signatures.is_file() else None
    inputs.update(build=provenance["fingerprint"], goals=fingerprint(goals), required=fingerprint(sorted(set(required))),
                  signatures=digest(signatures) if signatures else None)
    if "wasm_trace" in report:
        inputs["wasm_trace"] = report["wasm_trace"]["sha256"]
    missing = []
    lock = evidence["statement_lock"] or {}
    if not signatures:
        missing.append("independent signature required")
    else:
        try:
            sig_imports = _imports(run / "signature-imports.log")
            if not sig_imports or not all(sig_imports.values()):
                missing.append("independent signature imports unavailable")
            inputs["signature_imports"] = fingerprint(sig_imports)
            for name, sha in sig_imports.items():
                if name not in imports or imports[name] != sha:
                    inputs[f"signature/{name}"] = sha
            actual = statement_hashes(run / "signatures.log", evidence["theorems"])
            inputs.update({f"signature/{name}": sha for name, sha in actual.items()})
            if not lock or actual != lock:
                missing.append("signature differs from checked statement")
        except (CheckError, FileNotFoundError):
            missing.append("independent signature unavailable")
    if not imports or not evidence["models"] or not all(imports.values()) or not all(evidence["models"].values()):
        missing.append("imported model sources unavailable")
    if provenance["package"] != goals["package"]:
        missing.append("unconfirmed package identity")
    for goal in goals["goals"]:
        prop = evidence["properties"].get(goal["id"])
        if not prop or goal["kind"] != prop["kind"] or set(goal["endpoints"]) != set(prop["endpoints"]):
            missing.append(f"{goal['id']}: missing matching property")
            continue
        for name in proof_names(prop):
            if name not in evidence["theorems"] or not lock.get(name):
                missing.append(f"{name}: checked statement lock required")
    inputs.update({f"statement/{k}": v for k, v in lock.items()})
    subject = {"goals": goals, "additional_scopes": sorted(set(required)),
               "assumptions": evidence["assumptions"], "properties": evidence["properties"],
               "theorems": evidence["theorems"], "tools": provenance["tools"],
               "endpoints": {name: {k: entry[k] for k in ("kind", "root", "obligations")}
                             for name, entry in provenance["endpoints"].items()},
               "obligations": provenance["obligations"]}
    return {"format": "srbl-review-v2", "subject": subject, "inputs": inputs, "missing": sorted(set(missing)),
            "author": "", "reviewer": "", "decision": "pending", "rationale": ""}


def assess_review(draft, review_path, *, expected_digest=None):
    """A protected pin authorizes reviewed bytes. Only the checker evaluates required evidence."""
    missing = list(draft["missing"])
    if review_path is None:
        return {"status": "required", "missing": [*missing, "independent review required"],
                "changed": [], "diff": {}}
    raw = review_path.read_bytes()
    review = json.loads(raw, object_pairs_hook=unique_object)
    shape(review, draft, "review")
    require(review["format"] == draft["format"] and isinstance(review["inputs"], dict)
            and isinstance(review["subject"], dict) and isinstance(review["missing"], list)
            and all(isinstance(review[k], str) for k in ("author", "reviewer", "decision", "rationale")),
            "expected srbl-review-v2")
    before, after = dict(review["inputs"]), dict(draft["inputs"])
    require(not {"review", "subject", "missing"}.intersection(before), "reserved input key")
    for key in ("subject", "missing"):
        before[key], after[key] = fingerprint(review[key]), fingerprint(draft[key])
    if expected_digest:
        require(string(expected_digest) and re.fullmatch("[0-9a-f]{64}", expected_digest),
                "expected a lowercase SHA-256 review pin")
        before["review"], after["review"] = expected_digest, hashlib.sha256(raw).hexdigest()
    else:
        missing.append("protected review pin required")
    diff = {k: {"old": before.get(k), "new": after.get(k)} for k in sorted(before.keys() | after.keys())
            if k not in before or k not in after or before[k] != after[k]}
    if review["decision"] != "approved" or not resolved(review["rationale"]):
        missing.append("explicit approval with rationale required")
    if not all(resolved(review[k]) for k in ("author", "reviewer")) or (
            review["author"].strip().casefold() == review["reviewer"].strip().casefold()):
        missing.append("independent author and reviewer required")
    return {"status": "changed" if diff else "required" if missing else "accepted",
            "changed": list(diff), "diff": diff, "missing": missing}
