#!/usr/bin/env python3
"""Dump per-endpoint effects from one kept `srbl repo` run.

Run with the case venv's python in isolated mode, so srbl_core is the wheel
under test:
  <venv>/bin/python -I llbc_effects_dump.py [--arm text|llbc] <run dir> <out.json>

For `--arm text`, state_candidates.extract is wrapped only to observe what it
returns for each endpoint while state_candidates.analyze runs as usual.
For `--arm llbc`, effects are read from `effects-llbc.json` (or `llbc_effects.extract`)
and normalized through `llbc_effects.records` when available.
"""
import argparse
import json
from pathlib import Path


def canonical_records(effects, fields=None):
    """Normalize a list of effect records into comparable dicts, in program order."""
    from dataclasses import asdict, is_dataclass

    fields = fields or {}
    out = []
    for e in effects or []:
        if is_dataclass(e) and not isinstance(e, type):
            op = getattr(e, "op", None)
            e = asdict(e)
            e["op"] = op
        op = e.get("op")
        if op in ("get", "has", "set", "remove"):
            info = fields.get(e.get("field"), {})
            out.append(dict(
                kind="storage",
                op=op,
                storage=e.get("storage") or info.get("storage"),
                key=e.get("key") or info.get("key") or e.get("field"),
                type=e.get("type") or info.get("type"),
                arg=e.get("address"),
            ))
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


def canonical(analysis, name):
    """Effects of one endpoint as comparable records, in program order."""
    method = (analysis or {}).get("endpoints", {}).get(name) or {}
    fields = (analysis or {}).get("fields", {})
    return canonical_records(method.get("effects", []), fields)


def _term_arg(term):
    if isinstance(term, dict):
        if "arg" in term:
            return term["arg"]
        if "ctor" in term and term.get("fields"):
            first = next(iter(term["fields"].values()), None)
            return _term_arg(first)
    return None


def _key_name(key):
    if isinstance(key, dict) and "ctor" in key and key.get("variant"):
        variant = key["variant"]
        enum_name = key["ctor"].rsplit("::", 1)[-1]
        key_str = f"{enum_name}::{variant}" if enum_name and enum_name != variant else variant
        return variant, key_str
    return None, None


def _ir_effects_to_records(ep):
    """Fallback conversion from SPEC.md IR paths to canonical effect records."""
    if not ep or ep.get("paths") is None:
        return None
    out = []
    for path in ep["paths"]:
        for eff in path.get("effects", []):
            kind = eff.get("effect")
            if kind in ("read", "write"):
                field_name, ctor_name = _key_name(eff.get("key"))
                key_args = (eff.get("key") or {}).get("fields") or {}
                arg = _term_arg(next(iter(key_args.values()), None)) if key_args else None
                out.append(dict(
                    kind="storage",
                    op=eff.get("op"),
                    storage=eff.get("durability"),
                    key=ctor_name or field_name,
                    type=eff.get("ty"),
                    arg=arg,
                ))
            elif kind == "auth":
                out.append(dict(kind="auth", op="require_auth", arg=_term_arg(eff.get("address"))))
            elif kind == "token":
                out.append(dict(kind="token", op=eff.get("method"), arg=_term_arg(eff.get("token"))))
            elif kind in ("ttl", "event", "external_call", "opaque"):
                out.append(dict(kind="opaque", op=eff.get("reason") or kind, text=str(eff.get("reason") or kind)))
    return out


def _dump_text(run_dir):
    from srbl_core import helper_closure, source_resolution, state_candidates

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
    # Group targets so no two targets in the same batch share a short endpoint name.
    batches = []
    for target in targets:
        short = target.split("::", 1)[1]
        for batch, names in batches:
            if short not in names:
                batch.append(target)
                names.add(short)
                break
        else:
            batches.append(([target], {short}))

    def _record(target):
        name = target.split("::", 1)[1]
        analyses = [a for n, a in seen if n == name]
        chosen = next((a for a in analyses if a.get("status") == "supported"), analyses[0] if analyses else None)
        endpoints[target] = dict(extracted=bool(chosen and chosen.get("status") == "supported"),
                                 effects=canonical(chosen, name))

    endpoints = {}
    for batch, _ in batches:
        seen.clear()
        try:
            state_candidates.analyze(scan, resolved, closures, selected=batch)
            for target in batch:
                _record(target)
        except Exception:  # noqa: BLE001 - fall back to per-target isolation on batch error
            for target in batch:
                seen.clear()
                try:
                    state_candidates.analyze(scan, resolved, closures, selected=[target])
                except Exception as error:  # noqa: BLE001
                    endpoints[target] = dict(error=f"{type(error).__name__}: {error}")
                else:
                    _record(target)
    return endpoints


def _fields_from_ir(ep):
    """Build {field_name: {storage, key, type}} from IR path effects."""
    fields = {}
    for path in (ep or {}).get("paths") or []:
        for eff in path.get("effects", []):
            if eff.get("effect") in ("read", "write"):
                variant, key_str = _key_name(eff.get("key"))
                if variant:
                    for name in (variant, variant[0].lower() + variant[1:]):
                        entry = fields.setdefault(name, {})
                        if eff.get("durability") and "storage" not in entry:
                            entry["storage"] = eff["durability"]
                        if key_str and "key" not in entry:
                            entry["key"] = key_str
                        if eff.get("ty") and "type" not in entry:
                            entry["type"] = eff["ty"]
    return fields


def _dump_llbc(run_dir):
    ir_path = run_dir / "effects-llbc.json"
    llbc_mod = None
    try:
        from srbl_core import llbc_effects as llbc_mod
    except ImportError:
        llbc_mod = None

    if ir_path.is_file():
        ir = json.loads(ir_path.read_text())
    elif llbc_mod is not None and (run_dir / "scan" / "report.json").is_file():
        scan = json.loads((run_dir / "scan" / "report.json").read_text())
        ir = llbc_mod.extract(scan)
    else:
        raise SystemExit(f"neither {ir_path} nor llbc_effects.extract is available")

    endpoints = {}
    for target, ep in sorted((ir.get("endpoints") or {}).items()):
        effects = None
        if ep and ep.get("paths") is not None:
            if llbc_mod is not None and hasattr(llbc_mod, "records"):
                fields = _fields_from_ir(ep)
                effects = []
                for _, recs in llbc_mod.records(ep):
                    effects.extend(canonical_records(recs, fields))
            else:
                effects = _ir_effects_to_records(ep)
        endpoints[target] = dict(
            extracted=bool(ep and ep.get("status") == "extracted"),
            llbc_status=ep.get("status") if ep else None,
            llbc_issues=list(ep.get("issues") or []) if ep else [],
            effects=effects,
        )
    return endpoints


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm", choices=("text", "llbc"), default="text")
    parser.add_argument("run_dir", type=Path)
    parser.add_argument("out_path", type=Path)
    args = parser.parse_args(argv)
    endpoints = _dump_text(args.run_dir) if args.arm == "text" else _dump_llbc(args.run_dir)
    args.out_path.write_text(json.dumps(
        dict(format="srbl-effects-dump-v1", reader=args.arm, endpoints=endpoints),
        indent=1, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
