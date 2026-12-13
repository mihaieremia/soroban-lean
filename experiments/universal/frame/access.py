"""Audit direct HostImpl field borrows in the pinned x.3 LLBC components."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from check import HERE, ROOT, declarations, inventory, read, require, sha


def walk(x, normal=True):
    if isinstance(x, list):
        for v in x:
            yield from walk(v, normal)
    if isinstance(x, dict):
        yield x
        for key, v in x.items():
            if normal and key in ("on_unwind", "on_failure"):
                continue
            yield from walk(v, normal)


def load(path, lock):
    doc = read(path)
    t = doc["translated"]
    del t["options"]["dest_dir"], t["options"]["dest_file"]
    require(sha(json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()) == read(lock)["mir"],
            f"unexpected MIR: {path}")
    return t


def fields(t, layout):
    """Resolve each direct projection by ADT identity and local def/use."""
    host, = [i for i, decl in enumerate(t["type_decls"]) if decl and decl["item_meta"]["name"] ==
             [{"Ident": [key, 0]} for key in ("soroban_env_host", "host", "HostImpl")]]
    # Charon interns ADT type nodes. Its string and constant tables use
    # overlapping IDs, so only consider actual type entries.
    ids = set()
    bools = {}
    for node in walk(t, False):
        item = node.get("Value")
        if not isinstance(item, list) or len(item) != 2 or not isinstance(item[0], int):
            continue
        idx, val = item
        if isinstance(val, dict) and val.get("Adt", {}).get("id") == host:
            ids.add(idx)
        if isinstance(val, list) and val and isinstance(val[0], dict) and "Bool" in val[0]:
            bools[idx] = val[0]["Bool"]
    require(ids, "missing HostImpl type references")
    result = []
    writes = []
    for fid, f in enumerate(t["fun_decls"]):
        if not f or not isinstance(f["body"], dict) or "Structured" not in f["body"]:
            continue
        nodes = list(walk(f["body"]["Structured"]["body"]))
        refs = {}
        for node in nodes:
            if "Projection" not in node:
                continue
            base, field = node["Projection"]
            if not isinstance(field, dict) or "Field" not in field:
                continue
            ty = base["ty"]
            index = ty["Value"][0] if "Value" in ty else ty["Deduplicated"]
            if index not in ids:
                continue
            _, slot = field["Field"]
            target, = [a["Assign"][0]["kind"]["Local"] for a in nodes
                       if "Assign" in a and a["Assign"][1].get("Ref", {}).get("place", {}).get("kind") is node]
            require(target not in refs, "reused reference destination")
            refs[target] = layout[slot]
        if not refs:
            continue
        method = f["item_meta"]["name"][-1]["Ident"][0]
        borrows = {}
        guards = {}
        aliases = {}
        pointers = {}
        for node in nodes:
            if "Call" in node:
                c = node["Call"]
                ptr = c["call"]["func"]["Regular"]["kind"]
                if "Fun" not in ptr:
                    continue
                target = t["fun_decls"][ptr["Fun"]]["item_meta"]["name"][-1]["Ident"][0]
                args = c["call"]["args"]
                local = args[0].get("Move", {}).get("kind", {}).get("Local") if args else None
                if local in refs:
                    field = refs.pop(local)
                    result.append((method, field, target))
                    borrows[c["dest"]["kind"]["Local"]] = field
                elif target == "deref_mut" and local in aliases:
                    pointers[c["dest"]["kind"]["Local"]] = aliases[local]
                elif target == "with_shadow_mode":
                    writes.append("shadow")
            if "Assign" in node:
                dest, rhs = node["Assign"]
                dst = dest["kind"].get("Local")
                if "Ref" in rhs and "Local" in rhs["Ref"]["place"]["kind"]:
                    origin = rhs["Ref"]["place"]["kind"]["Local"]
                    if origin in guards:
                        aliases[dst] = guards[origin]
                if "Use" in rhs:
                    arg = rhs["Use"][0]
                    if "Move" in arg and "Projection" in arg["Move"]["kind"]:
                        source, field = arg["Move"]["kind"]["Projection"]
                        loc = source["kind"].get("Local")
                        if loc in borrows and field == {"Field": [0, 0]}:
                            guards[dst] = borrows[loc]
                    if "Projection" in dest["kind"]:
                        source, access = dest["kind"]["Projection"]
                        root = source["kind"].get("Local")
                        if root in pointers:
                            require(access == "Deref" and pointers[root] == "disable_tracing",
                                    "unexpected direct host assignment")
                            const = arg["Const"]
                            writes.append(bools[const["Value"][0] if "Value" in const else const["Deduplicated"]])
        require(not refs, f"unresolved HostImpl projections in {fid}")
    return result, writes


def project(base, diagnostics):
    _, layout = inventory(base)
    hits = []
    writes = []
    for file, pin in [(base / "state/state.llbc", "state/pins.json"),
                      (base / "trace/trace.llbc", "trace/pins.json"),
                      (diagnostics / "diag.llbc", "failure/diagnostic-pins.json")]:
        found, steps = fields(load(file, HERE.parent / pin), list(layout))
        hits.extend(found)
        writes.extend(steps)
    require(len(writes) == 3 and writes[1] == "shadow" and
            type(writes[0]) is bool and type(writes[2]) is bool, "unexpected direct writes")
    return hits, writes


def generate(hits, writes):
    rows = ",\n   ".join("(" + ", ".join(map(json.dumps, row)) + ")" for row in hits)
    return f"""import SorobanLean.ProofAudit
namespace X3Direct
def sites : List (String × String × String) :=
  [{rows}]
def debug (first last : Bool) (shadow : Bool → Bool) (flag : Bool) : Bool :=
  let enter := if first then {str(writes[0]).lower()} else flag
  let next := shadow enter
  if last then {str(writes[2]).lower()} else next
end X3Direct
#assert_module_standard_axioms
"""


def check(out, base, diagnostics):
    pins = read(HERE / "access-pins.json")
    out.mkdir(parents=True)
    hits, writes = project(base, diagnostics)
    generated = out / "Direct.lean"
    generated.write_text(generate(hits, writes))
    require(sha(generated.read_bytes()) == pins["generated"], "access changed")
    for path, digest in pins["sources"].items():
        require(sha((ROOT / path).read_bytes()) == digest, f"source changed: {path}")
    env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="2")
    env.pop("LEAN_SRC_PATH", None)
    (out / "SorobanLean").mkdir()
    for name, folder in (("SorobanLean/ProofAudit", ROOT), ("Direct", out), ("AccessProof", HERE)):
        log = out / (Path(name).name + ".log")
        with log.open("w") as stream:
            subprocess.run(["lean", "--root=" + str(folder), "-o", out / (name + ".olean"),
                            folder / (name + ".lean")], cwd=ROOT, env=env, stdout=stream,
                           stderr=subprocess.STDOUT, check=True, timeout=180)
    require(declarations(log.read_text()) == pins["statements"], "statement drift")
    report = dict(format="srbl-x3-field-access-v1", status="conditional_segment",
                  production_import_equivalence="open", import_id="x.3", sites=hits,
                  debug_assignments=writes, pins=pins,
                  assumptions=["Trusted direct-projection scan on three pinned normal LLBC graphs.",
                               "External calls, aliases and unexpanded helpers can have additional effects.",
                               "Debug transitions conditional on entry and individual borrow results."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("out", "replay", "diagnostics"):
        parser.add_argument("--" + key, required=True, type=Path)
    args = parser.parse_args()
    print(check(args.out.resolve(), args.replay.resolve(), args.diagnostics.resolve()))
