"""Content-addressed, local hints for proof search across compatible subjects.

The index has no authority over a theorem or a verdict. The caller publishes
after clean replay, and checks each retrieved proposal on the current subject.
A local lemma retains its original proof steps and surrounding context.
"""
from heapq import nsmallest
import json
import os
from pathlib import Path
import re
import tempfile

from .evidence import fingerprint
from .execution import CheckError, require
from .goals import unique_object
from .manifest import shape

FORMAT = "srbl-strategy-v1"
DIGEST = re.compile("[0-9a-f]{64}")
MAX_BYTES = 65536
MAX_BUCKET = 256


def _bucket(directory, compatibility):
    require(isinstance(compatibility, dict) and compatibility, "missing strategy compatibility")
    home = Path(directory)
    bucket = home / fingerprint(compatibility)
    for path in (home, bucket):
        require(not path.is_symlink() and (not path.exists() or path.is_dir()),
                "expected a local strategy directory")
    return bucket


def _validate(proposal, provenance, root):
    from .proof_repair import render

    require(isinstance(provenance, dict) and provenance.get("replay") == "passed",
            "strategy requires clean replay")
    require({"statement_sha256", "proof_sha256", "candidate_key"} <= provenance.keys(),
            "incomplete strategy provenance")
    for key, value in provenance.items():
        if key == "replay":
            continue
        require(isinstance(key, str) and (key.endswith("_sha256") or key == "candidate_key"),
                "unexpected strategy provenance")
        require(isinstance(value, str) and DIGEST.fullmatch(value), f"invalid strategy {key}")
    render(proposal, root)  # Restrict both writes and reads to the current proof grammar.
    return [step for step in proposal["steps"]
            if (isinstance(step, dict) and "have" in step)
            or (isinstance(step, str) and step.startswith("lemma_"))]


def publish(directory, compatibility, proposal, provenance):
    """Atomically publish one replayed recipe. Concurrent writers need no shared catalog."""
    bucket = _bucket(directory, compatibility)
    lemmas = _validate(proposal, provenance, "Strategy.root")
    entry = dict(format=FORMAT, compatibility=compatibility, proposal=proposal,
                 provenance=provenance, lemmas=lemmas)
    key = fingerprint(entry)
    raw = json.dumps(entry, sort_keys=True, allow_nan=False).encode()
    require(len(raw) <= MAX_BYTES, "oversized strategy")
    bucket.mkdir(parents=True, exist_ok=True)
    target = bucket / (key + ".json")
    tmp = tempfile.NamedTemporaryFile(dir=bucket, delete=False)
    path = Path(tmp.name)
    try:
        with tmp:
            tmp.write(raw)
        os.replace(path, target)
    finally:
        path.unlink(missing_ok=True)
    return key


def _read(path, root):
    require(not path.is_symlink() and path.is_file() and DIGEST.fullmatch(path.stem),
            "invalid strategy path")
    with path.open("rb") as stream:
        raw = stream.read(MAX_BYTES + 1)
    require(len(raw) <= MAX_BYTES, "oversized strategy")
    try:
        row = json.loads(raw, object_pairs_hook=unique_object)
        shape(row, ("format", "compatibility", "proposal", "provenance", "lemmas"), "strategy")
        require(row["format"] == FORMAT and fingerprint(row) == path.stem
                and fingerprint(row["compatibility"]) == path.parent.name, "strategy identity changed")
        lemmas = _validate(row["proposal"], row["provenance"], root)
        require(fingerprint(lemmas) == fingerprint(row["lemmas"]), "inconsistent strategy lemmas")
    except (TypeError, ValueError, RecursionError) as error:
        raise CheckError("malformed strategy") from error
    return dict(id=path.stem, proposal=row["proposal"], provenance=row["provenance"], lemmas=lemmas)


def candidates(directory, compatibility, root, limit=4, *, lemma=None):
    """Rank distinct proposals by length then digest within one dependency bucket.

    Supply a helper claim object or a built-in lemma name for targeted retrieval.
    The whole recipe is returned because local lemmas can depend on earlier steps.
    """
    require(type(limit) is int and 1 <= limit <= 12, "invalid strategy limit")
    bucket = _bucket(directory, compatibility)
    rows = []
    for path in nsmallest(MAX_BUCKET, bucket.glob("*.json")):
        row = _read(path, root)
        if lemma is None or any(fingerprint(step["claim"] if isinstance(step, dict) else step)
                                == fingerprint(lemma) for step in row["lemmas"]):
            rows.append(row)
    result, seen = [], set()
    for row in sorted(rows, key=lambda r: (len(r["proposal"]["steps"]), r["id"])):
        key = fingerprint(row["proposal"])
        if key not in seen:
            seen.add(key)
            result.append(row)
            if len(result) == limit:
                break
    return result
