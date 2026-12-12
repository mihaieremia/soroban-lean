"""Generate explicit formal bindings from an unambiguous extraction inventory."""

import json

from . import direct
from .execution import require, write_json
from .goals import load_goals, unique_object
from .lean import write_statement_candidate
from .manifest import IDENT, load


def statements(args):
    if not args.formal_goals and not args.inventory:
        return write_statement_candidate(args.manifest, args.out.resolve(), args.workspace, args.signatures)
    require(args.formal_goals and args.inventory and args.signatures and not args.workspace,
            "supply --formal-goals, --inventory and --signatures for a single contract")
    _, manifest = load(args.manifest)
    goals = load_goals(args.formal_goals)
    roots = method_roots(args.inventory, (e for p in manifest["properties"] for e in p["endpoints"]))
    spec = direct.specification(manifest, args.formal_goals, args.signatures, roots)
    require(direct.validate(spec, manifest, goals, args.formal_goals, args.signatures),
            "goals and signatures must match the selected formal properties")
    out = args.out.resolve()
    result = write_statement_candidate(args.manifest, out, signatures=args.signatures)
    path = out / "formal-spec.json"
    write_json(path, spec)
    return dict(result, formal_spec=str(path), status="candidate_checked")


def method_roots(inventory, endpoints):
    rows = json.loads(inventory.read_bytes(), object_pairs_hook=unique_object)
    require(isinstance(rows, list) and all(isinstance(r, dict) for r in rows), "expected rust-inventory.json")
    roots = {}
    for ep in sorted(set(endpoints)):
        matches = [r for r in rows if r.get("name") == ep and r.get("local") is True
                   and r.get("public") is True and r.get("body_available") is True]
        candidates = matches[0].get("lean_candidates") if len(matches) == 1 else None
        require(isinstance(candidates, list) and len(candidates) == 1
                and isinstance(candidates[0], str) and IDENT.fullmatch(candidates[0]),
                f"{ep}: expected one extracted public method and one generated Lean definition")
        roots[ep] = candidates[0]
    return roots
