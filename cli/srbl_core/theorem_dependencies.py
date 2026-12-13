"""Compatibility keys and transitive invalidation for the offline proof registry.

The caller supplies complete snapshots keyed by stable theorem ID. An unchanged
snapshot is eligible for replay. It is never proof of a theorem by itself.
"""

from graphlib import CycleError, TopologicalSorter
import hashlib
import json
import re

from .evidence import resolved
from .execution import CheckError, require
from .manifest import shape, string, string_list


_DIGESTS = ("rust_sha256", "expansion_sha256")
_VERSIONS = ("sdk_version", "host_version", "compiler_version", "target", "lean_toolchain")
_FIELDS = (*_DIGESTS, *_VERSIONS, "features")


def _digest(name, value):
    require(string(value) and re.fullmatch("[0-9a-f]{64}", value), f"invalid {name}")


def _normalize(fields):
    shape(fields, _FIELDS, "theorem profile")
    for name in _DIGESTS:
        _digest(name, fields[name])
    for name in _VERSIONS:
        require(resolved(fields[name]), f"unresolved theorem profile field {name}")
    require(string_list(fields["features"]), "expected a list of Cargo features")
    return {**fields, "features": sorted(set(fields["features"]))}


def profile(**fields):
    """Use fully resolved, package-qualified Cargo features for the selected target."""
    return _normalize(fields)


def _json(value):
    try:
        return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
    except (TypeError, ValueError, RecursionError) as error:
        raise CheckError("invalid theorem metadata") from error


def fingerprint(fields):
    """Digest the validated build profile, independent of dictionary and feature order."""
    payload = _json(["srbl-theorem-profile-v1", _normalize(fields)])
    return hashlib.sha256(payload.encode()).hexdigest()


def changes(previous, current):
    old, new = _normalize(previous), _normalize(current)
    return sorted(key for key in _FIELDS if old[key] != new[key])


def _snapshot(rows):
    require(isinstance(rows, dict) and all(map(string, rows)), "expected a theorem ID mapping")
    result = {}
    for name, row in rows.items():
        require(isinstance(row, dict) and all(map(string, row)), f"invalid theorem record {name}")
        _digest("statement_sha256", row.get("statement_sha256"))
        if "proof_sha256" in row:
            _digest("proof_sha256", row["proof_sha256"])
        require(string_list(row.get("assumptions")), f"invalid assumptions for {name}")
        deps = row.get("dependencies")
        require(string_list(deps) and len(deps) == len(set(deps)), f"expected distinct dependencies for {name}")
        result[name] = dict(row, profile=_normalize(row.get("profile")),
                            assumptions=sorted(row["assumptions"]), dependencies=sorted(deps))
        _json(result[name])
    return result


def invalidate(before, after):
    """Return all IDs needing replay or retirement, with deterministic reasons.

    Additions always need replay. Changes in any extra record field also invalidate
    the record, so omit transient metadata such as timestamps from both snapshots.
    Unresolved edges and cycles invalidate even an otherwise identical snapshot.
    """
    old, new = _snapshot(before), _snapshot(after)
    reasons = {name: ["removed"] for name in old.keys() - new.keys()}
    graph = TopologicalSorter()
    for name, row in new.items():
        graph.add(name, *row["dependencies"])
        missing = ["missing dependency: " + dep for dep in row["dependencies"] if dep not in new]
        if name not in old:
            reasons[name] = ["added", *missing]
            continue
        prev = old[name]
        changed = ["profile." + key for key in changes(prev["profile"], row["profile"])]
        changed.extend(key for key in (prev.keys() | row.keys()) - {"profile"}
                       if key not in prev or key not in row or _json(prev[key]) != _json(row[key]))
        if changed or missing:
            reasons[name] = changed + missing

    # Process acyclic dependencies first, even if a separate component is cyclic.
    # TopologicalSorter creates implicit vertices for missing targets. Report the
    # unresolved edge against the caller without inventing a theorem for the target.
    try:
        graph.prepare()
    except CycleError:
        pass
    pending = set(new)
    while graph.is_active():
        batch = graph.get_ready()
        for name in batch:
            if name in new:
                pending.remove(name)
                for dep in new[name]["dependencies"]:
                    if dep in new and dep in reasons:
                        reasons.setdefault(name, []).append("invalid dependency: " + dep)
        graph.done(*batch)
    for name in pending:
        reasons.setdefault(name, []).append("cycle or depends on cycle")
    return {name: sorted(reasons[name]) for name in sorted(reasons)}
