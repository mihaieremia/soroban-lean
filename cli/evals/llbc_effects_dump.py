#!/usr/bin/env python3
"""Dump the text reader's per-endpoint effects from one kept `srbl repo` run.

Run with the case venv's python in isolated mode, so srbl_core is the wheel
under test:  <venv>/bin/python -I llbc_effects_dump.py <run dir> <out.json>

The run's scan report must still name an existing workspace. The text reader
is not changed: state_candidates.extract is wrapped only to observe what it
returns for each endpoint while state_candidates.analyze runs as usual.
"""
import json
import sys
from pathlib import Path


def canonical(analysis, name):
    """Effects of one endpoint as comparable records, in program order."""
    method = (analysis or {}).get("endpoints", {}).get(name) or {}
    fields = (analysis or {}).get("fields", {})
    out = []
    for e in method.get("effects", []) or []:
        op = e.get("op")
        if op in ("get", "has", "set", "remove"):
            info = fields.get(e.get("field"), {})
            out.append(dict(kind="storage", op=op, storage=info.get("storage"), key=info.get("key"),
                            type=info.get("type"), arg=e.get("address")))
        elif op == "map_set":
            out.append(dict(kind="map_set", op=op, variable=e.get("variable")))
        elif op == "require_auth":
            out.append(dict(kind="auth", op=op, arg=e.get("address")))
        elif op == "token_call":
            out.append(dict(kind="token", op=e.get("method"), arg=e.get("token")))
        elif op == "opaque":
            out.append(dict(kind="opaque", op=e.get("kind"), text=" ".join(str(e.get("text", "")).split())))
        elif op == "let":
            continue
        else:
            out.append(dict(kind="other", op=op))
    return out


def main(run_dir, out_path):
    from srbl_core import helper_closure, source_resolution, state_candidates

    run_dir = Path(run_dir)
    scan = json.loads((run_dir / "scan" / "report.json").read_text())
    if not Path(scan.get("workspace", "")).is_dir():
        raise SystemExit(f"workspace {scan.get('workspace')} is gone; keep the work directory")
    resolved = source_resolution.resolve(scan)
    closures = helper_closure.resolve(scan)
    seen = []
    original = state_candidates.extract

    def observe(source, name, closure, guarded=False):
        result = original(source, name, closure, guarded)
        seen.append((name, result[0]))
        return result

    state_candidates.extract = observe
    targets = sorted(t for t, site in resolved.items() if isinstance(site, dict))
    endpoints = {}
    for target in targets:
        seen.clear()
        try:
            state_candidates.analyze(scan, resolved, closures, selected=[target])
        except Exception as error:  # noqa: BLE001 - recorded per endpoint, the dump goes on
            endpoints[target] = dict(error=f"{type(error).__name__}: {error}")
            continue
        name = target.split("::", 1)[1]
        analyses = [a for n, a in seen if n == name]
        chosen = next((a for a in analyses if a.get("status") == "supported"), analyses[0] if analyses else None)
        endpoints[target] = dict(extracted=bool(chosen and chosen.get("status") == "supported"),
                                 effects=canonical(chosen, name))
    Path(out_path).write_text(json.dumps(dict(format="srbl-effects-dump-v1", reader="text",
                                              endpoints=endpoints), indent=1, sort_keys=True) + "\n")


if __name__ == "__main__":
    main(*sys.argv[1:3])
