"""Generic LLBC lowering passes run before Aeneas to unblock translation.

These extraction-only passes operate on Charon LLBC JSON without any
per-contract special cases:
1. `devirtualize_fnptr`: specializes `fn(...) -> ...` function-pointer arguments
   whose call sites pass concrete `FnDef`s, eliminating `FnPtr` arrow types with
   locally quantified regions (`RegionsHierarchy.ml`).
2. `rewrite_global_reads`: lowers `Assign(pl, Use(Read(Global gid)))` for local
   `NamedConst` globals whose initializer is a zero-arg `Fun` call into direct
   `Call` statements (`InterpStatements.ml` `Unimplemented`).
3. `lower_nested_loops`: lowers `Break(k > 0)` and `Return` inside nested loops
   into `Break 0` plus boolean flag locals (`PrePasses.ml` `Breaks to outer
   loops` / `Returns inside of nested loops`).
"""
import copy
import json
from pathlib import Path

from .execution import digest, write_json

RECORD = "contract.lower.json"

_UNIT_TY = {
    "Adt": {
        "id": 0,
        "generics": {"regions": [], "types": [], "const_generics": [], "trait_refs": []},
        "builtin": "Tuple",
    }
}
_UNIT_AGG = {
    "Aggregate": [
        {"Adt": [{"id": 0, "generics": {"regions": [], "types": [], "const_generics": [], "trait_refs": []}, "builtin": "Tuple"}, None, None]},
        [],
    ]
}


def _max_id(o):
    best = 0
    if isinstance(o, dict):
        if isinstance(o.get("id"), int):
            best = max(best, o["id"])
        v = o.get("Value")
        if isinstance(v, list) and len(v) == 2 and isinstance(v[0], int):
            best = max(best, v[0])
        for val in o.values():
            best = max(best, _max_id(val))
    elif isinstance(o, list):
        for val in o:
            best = max(best, _max_id(val))
    return best


def _operand_local(op):
    if not isinstance(op, dict):
        return None
    p = op.get("Move") or op.get("Copy") or op.get("Read")
    if isinstance(p, list):
        p = p[0]
    if isinstance(p, dict):
        return p.get("kind", {}).get("Local")
    return None


def devirtualize_fnptr(data):
    """Specialize static FnDef-to-FnPtr arguments and replace FnPtr types with Unit."""
    tr = data["translated"]
    funs = {f["def_id"]: f for f in tr["fun_decls"] if f}

    orphaned_types = {}
    fnptr_ids = set()

    def collect_nested_values(o):
        if isinstance(o, dict):
            v = o.get("Value")
            if isinstance(v, list) and len(v) == 2 and isinstance(v[0], int):
                orphaned_types.setdefault(v[0], v[1])
            for key, val in o.items():
                if key != "span":
                    collect_nested_values(val)
        elif isinstance(o, list):
            for val in o:
                collect_nested_values(val)

    def find_fnptr_tys(o):
        if isinstance(o, dict):
            v = o.get("Value")
            if isinstance(v, list) and len(v) == 2 and isinstance(v[1], dict) and "FnPtr" in v[1]:
                fnptr_ids.add(v[0])
                collect_nested_values(v[1])
                v[1] = copy.deepcopy(_UNIT_TY)
                return
            for key, val in o.items():
                if key != "span":
                    find_fnptr_tys(val)
        elif isinstance(o, list):
            for val in o:
                find_fnptr_tys(val)

    find_fnptr_tys(tr)
    if not fnptr_ids:
        return 0

    materialized = set()

    def fix_orphans(o, in_span=False):
        if in_span:
            return
        if isinstance(o, dict):
            if len(o) == 1 and "Deduplicated" in o:
                tid = o["Deduplicated"]
                if tid in orphaned_types and tid not in materialized:
                    materialized.add(tid)
                    val = orphaned_types[tid]
                    fix_orphans(val, False)
                    del o["Deduplicated"]
                    o["Value"] = [tid, val]
                    return
            for key, val in o.items():
                fix_orphans(val, key == "span")
        elif isinstance(o, list):
            for val in o:
                fix_orphans(val, False)

    fix_orphans(tr)

    spec_map = {}

    def scan_and_rewrite_casts(f):
        if not (isinstance(f.get("body"), dict) and "Structured" in f["body"]):
            return
        local_fndef = {}

        def walk(blk):
            for s in blk["statements"]:
                k = s["kind"]
                if isinstance(k, dict) and "Assign" in k:
                    pl, rv = k["Assign"]
                    if isinstance(rv, dict) and "UnaryOp" in rv:
                        op, opnd = rv["UnaryOp"]
                        if isinstance(op, dict) and op.get("Cast") == "FnDefToFnPtr":
                            c = opnd.get("Const", {})
                            val = c.get("Value", [None, None])[1] if "Value" in c else None
                            if isinstance(val, list) and val and isinstance(val[0], dict) and "FnDef" in val[0]:
                                fndef = val[0]["FnDef"]
                                target = fndef.get("kind", {}).get("Fun")
                                if target is not None and "Local" in pl["kind"]:
                                    local_fndef[pl["kind"]["Local"]] = target
                                    k["Assign"][1] = copy.deepcopy(_UNIT_AGG)
                elif isinstance(k, dict) and "Call" in k:
                    c = k["Call"]["call"]
                    callee = c.get("func", {}).get("Regular", {}).get("kind", {}).get("Fun")
                    if callee is not None:
                        for idx, arg in enumerate(c["args"]):
                            loc = _operand_local(arg)
                            if loc in local_fndef:
                                spec_map.setdefault((callee, idx + 1), set()).add(local_fndef[loc])
                elif isinstance(k, dict) and "Switch" in k:
                    sw = k["Switch"]
                    if isinstance(sw, dict) and isinstance(sw.get("branches"), list):
                        for b in sw["branches"]:
                            walk(b)
                elif isinstance(k, dict) and "Loop" in k:
                    walk(k["Loop"])

        walk(f["body"]["Structured"]["body"])

    for f in funs.values():
        scan_and_rewrite_casts(f)

    rewritten = 0
    for (callee_fid, arg_idx), targets in spec_map.items():
        if len(targets) != 1:
            continue
        target_fid = next(iter(targets))
        f = funs.get(callee_fid)
        if not (f and isinstance(f.get("body"), dict) and "Structured" in f["body"]):
            continue
        alias = {arg_idx}

        def prop(blk):
            nonlocal rewritten
            for s in blk["statements"]:
                k = s["kind"]
                if isinstance(k, dict) and "Assign" in k:
                    pl, rv = k["Assign"]
                    if isinstance(rv, dict) and "Use" in rv:
                        u = rv["Use"][0] if isinstance(rv["Use"], list) else rv["Use"]
                        src = _operand_local(u)
                        if src in alias and "Local" in pl["kind"]:
                            alias.add(pl["kind"]["Local"])
                elif isinstance(k, dict) and "Call" in k:
                    c = k["Call"]["call"]
                    dyn = c.get("func", {}).get("Dynamic")
                    if isinstance(dyn, list) and len(dyn) == 2:
                        loc = _operand_local(dyn[0])
                        if loc in alias:
                            c["func"] = {
                                "Regular": {
                                    "kind": {"Fun": target_fid},
                                    "generics": {
                                        "regions": dyn[1].get("regions", []),
                                        "types": [],
                                        "const_generics": [],
                                        "trait_refs": [],
                                    },
                                }
                            }
                            rewritten += 1
                elif isinstance(k, dict) and "Switch" in k:
                    sw = k["Switch"]
                    if isinstance(sw, dict) and isinstance(sw.get("branches"), list):
                        for b in sw["branches"]:
                            prop(b)
                elif isinstance(k, dict) and "Loop" in k:
                    prop(k["Loop"])

        prop(f["body"]["Structured"]["body"])
    return rewritten


def _is_promoted_const(fun):
    return any(
        isinstance(p, dict) and isinstance(p.get("Builtin"), list) and p["Builtin"] and p["Builtin"][0] == "PromotedConst"
        for p in fun.get("item_meta", {}).get("name", [])
    )


def rewrite_global_reads(data):
    """Lower Read(Global gid) inside PromotedConst functions into direct Call statements."""
    tr = data["translated"]
    gmap = {g["def_id"]: g for g in tr.get("global_decls", []) if g}
    funs = {f["def_id"]: f for f in tr["fun_decls"] if f}
    next_id = _max_id(data) + 1000
    rewritten = 0

    def walk(o):
        nonlocal next_id, rewritten
        if isinstance(o, dict):
            if "kind" in o and isinstance(o["kind"], dict) and "Assign" in o["kind"]:
                pl, rv = o["kind"]["Assign"]
                if isinstance(rv, dict) and "Use" in rv and isinstance(rv["Use"], list):
                    opnd = rv["Use"][0]
                    if isinstance(opnd, dict) and "Read" in opnd:
                        rd = opnd["Read"]
                        if isinstance(rd, dict) and "Global" in rd.get("kind", {}):
                            gid = rd["kind"]["Global"]["id"]
                            g = gmap.get(gid)
                            val = (
                                g.get("value", {}).get("Value", [None, None])[1]
                                if g and isinstance(g.get("value"), dict)
                                else None
                            )
                            if isinstance(val, list) and val and isinstance(val[0], dict) and "Call" in val[0]:
                                fn_ref, _ = val[0]["Call"]
                                init_fid = fn_ref.get("kind", {}).get("Fun")
                                init_fn = funs.get(init_fid)
                                if (
                                    init_fn
                                    and init_fn.get("item_meta", {}).get("is_local")
                                    and isinstance(init_fn.get("body"), dict)
                                    and "Structured" in init_fn["body"]
                                ):
                                    next_id += 2
                                    o["kind"] = {
                                        "Call": {
                                            "call": {
                                                "func": {"Regular": copy.deepcopy(fn_ref)},
                                                "args": [],
                                                "safety": "Inherit",
                                            },
                                            "dest": pl,
                                            "on_unwind": {
                                                "span": o["span"],
                                                "id": next_id - 1,
                                                "statements": [
                                                    {
                                                        "span": o["span"],
                                                        "id": next_id,
                                                        "kind": "UnwindTerminate",
                                                        "comments_before": [],
                                                    }
                                                ],
                                            },
                                        }
                                    }
                                    rewritten += 1
            for v in o.values():
                walk(v)
        elif isinstance(o, list):
            for v in o:
                walk(v)

    for f in tr["fun_decls"]:
        if f and isinstance(f.get("body"), dict) and "Structured" in f["body"]:
            walk(f["body"]["Structured"]["body"])
    return rewritten


def _has_nested_break_or_ret(blk, loop_depth=0):
    for s in blk.get("statements", []):
        k = s.get("kind")
        if isinstance(k, dict):
            if "Break" in k and k["Break"] > 0:
                return True
            if "Continue" in k and k["Continue"] > 0:
                return True
            if "Loop" in k and _has_nested_break_or_ret(k["Loop"], loop_depth + 1):
                return True
            if "Switch" in k:
                sw = k["Switch"]
                if isinstance(sw, dict) and isinstance(sw.get("branches"), list):
                    for b in sw["branches"]:
                        if _has_nested_break_or_ret(b, loop_depth):
                            return True
        elif k == "Return" and loop_depth > 0:
            return True
    return False


def _lower_fun_loops(fun, next_id):
    body = fun["body"]["Structured"]
    if not _has_nested_break_or_ret(body["body"]):
        return 0, next_id
    locs = body["locals"]["locals"]
    next_id += 1
    bool_ty_id = next_id
    bool_ty_first = {"Value": [bool_ty_id, {"Scalar": "Bool"}]}
    bool_ty_dedup = {"Deduplicated": bool_ty_id}
    bool_ty_used = False

    def get_bool_ty():
        nonlocal bool_ty_used
        if not bool_ty_used:
            bool_ty_used = True
            return bool_ty_first
        return bool_ty_dedup

    root_span = locs[0]["span"]
    if isinstance(root_span, dict) and "Value" in root_span:
        root_span = {"Deduplicated": root_span["Value"][0]}

    def new_bool_local():
        idx = len(locs)
        locs.append({
            "index": idx,
            "name": None,
            "span": root_span,
            "ty": get_bool_ty(),
            "mutable": True,
            "borrowck_constraints": [],
            "drop_flag_for": None,
        })
        return idx

    def mk_stmt(kind):
        nonlocal next_id
        next_id += 1
        return {"span": root_span, "id": next_id, "kind": kind, "comments_before": []}

    def mk_bool_lit(val):
        nonlocal next_id
        next_id += 1
        return {"Value": [next_id, [{"Bool": val}, get_bool_ty()]]}

    def mk_assign_bool(idx, val):
        return mk_stmt({
            "Assign": [
                {"kind": {"Local": idx}, "ty": get_bool_ty()},
                {"Use": [{"Const": mk_bool_lit(val)}, "Yes"]},
            ]
        })

    def mk_if(idx, then_stmts):
        nonlocal next_id
        next_id += 2
        b0 = {"span": root_span, "id": next_id - 1, "statements": then_stmts}
        b1 = {"span": root_span, "id": next_id, "statements": []}
        return mk_stmt({
            "Switch": {
                "data": {
                    "scrutinee": {"Value": {"Read": {"kind": {"Local": idx}, "ty": get_bool_ty()}}},
                    "branches": [[mk_bool_lit(True), 0]],
                    "fallback": 1,
                },
                "branches": [b0, b1],
            }
        })

    ret_flag = None

    def transform_block(blk, loop_depth, break_flags):
        nonlocal ret_flag
        out = []
        for s in blk["statements"]:
            k = s["kind"]
            if k == "Return" and loop_depth > 0:
                if ret_flag is None:
                    ret_flag = new_bool_local()
                out.append(mk_assign_bool(ret_flag, True))
                out.append(mk_stmt({"Break": 0}))
                continue
            if isinstance(k, dict) and "Break" in k and k["Break"] > 0:
                target = loop_depth - 1 - k["Break"]
                if target not in break_flags:
                    break_flags[target] = new_bool_local()
                out.append(mk_assign_bool(break_flags[target], True))
                out.append(mk_stmt({"Break": 0}))
                continue
            if isinstance(k, dict) and "Switch" in k:
                sw = k["Switch"]
                if isinstance(sw, dict) and isinstance(sw.get("branches"), list):
                    sw["branches"] = [transform_block(b, loop_depth, break_flags) for b in sw["branches"]]
                out.append(s)
                continue
            if isinstance(k, dict) and "Loop" in k:
                inner_flags = {}
                k["Loop"] = transform_block(k["Loop"], loop_depth + 1, inner_flags)
                if ret_flag is not None:
                    out.append(mk_assign_bool(ret_flag, False))
                for fl in inner_flags.values():
                    out.append(mk_assign_bool(fl, False))
                out.append(s)
                if ret_flag is not None:
                    then_s = [mk_stmt({"Break": 0})] if loop_depth > 0 else [mk_stmt("Return")]
                    out.append(mk_if(ret_flag, then_s))
                for tgt, fl in sorted(inner_flags.items()):
                    if tgt < loop_depth - 1:
                        break_flags[tgt] = fl
                    out.append(mk_if(fl, [mk_stmt({"Break": 0})]))
                continue
            out.append(s)
        return {"span": blk["span"], "id": blk["id"], "statements": out}

    old_n = len(locs)
    new_body = transform_block(body["body"], 0, {})
    if len(locs) > old_n:
        lives = [mk_stmt({"StorageLive": i}) for i in range(old_n, len(locs))]
        new_body["statements"] = lives + new_body["statements"]
    body["body"] = new_body
    return 1, next_id


def lower_nested_loops(data):
    """Lower Break(k > 0) and Return inside nested loops to Break 0 + bool flags."""
    next_id = _max_id(data) + 10000
    changed = 0
    for f in data["translated"]["fun_decls"]:
        if f and isinstance(f.get("body"), dict) and "Structured" in f["body"]:
            c, next_id = _lower_fun_loops(f, next_id)
            changed += c
    return changed


def lower(llbc):
    """Apply all generic LLBC lowering passes in place if any blocker pattern is found."""
    llbc = Path(llbc)
    raw = llbc.read_text()
    data = json.loads(raw)
    counts = {
        "fnptr": devirtualize_fnptr(data),
        "global_reads": rewrite_global_reads(data),
        "nested_loops": lower_nested_loops(data),
    }
    if not any(counts.values()):
        return None
    before_sha = digest(llbc)
    llbc.write_text(json.dumps(data))
    after_sha = digest(llbc)
    record = {
        "name": "llbc_lower",
        "charon_llbc_sha256": before_sha,
        "lowered_llbc_sha256": after_sha,
        "counts": counts,
    }
    write_json(llbc.with_name(RECORD), record)
    return record
