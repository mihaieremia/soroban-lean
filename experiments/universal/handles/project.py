"""Checked structural projection for the pinned precise-drop LLBC only."""
import re

TARGET = "soroban_env_host::vm::dispatch::get_ledger_sequence"


def require(test, label):
    if not test:
        raise ValueError(label)


def place(p):
    k = p["kind"]
    if "Local" in k:
        return f"r{k['Local']}"
    base, proj = k["Projection"]
    return place(base) + ("*" if proj == "Deref" else "." + str(proj["Field"][1]))


def arg(x):
    if "Move" in x:
        return place(x["Move"])
    if "Copy" in x:
        return place(x["Copy"][0])
    ty, n = x["Const"]["Untagged"][0]["Integer"]["Unsigned"]
    require(ty == "Usize", "unexpected literal")
    return str(int(n))


def callee(k, d):
    if "Fun" in k:
        return k["Fun"]
    info, method = k["Trait"]
    trait = info["Untagged"]["trait_decl_ref"]["id"]
    return d["trait_decls"][trait]["methods"][method]["skip_binder"]["name"]


def body(d, i):
    return d["fun_decls"][i]["body"]["Structured"]["body"]


def ops(block):
    return [s["kind"] for s in block["statements"]
            if not ("StorageLive" in s["kind"] or "StorageDead" in s["kind"])]


def function(d, i):
    """Retain local register edges and both switch outcomes."""
    out = []
    for k in ops(body(d, i)):
        if k == "Return":
            out.append("ret")
        elif "Call" in k:
            c = k["Call"]
            f = callee(c["call"]["func"]["Regular"]["kind"], d)
            out.append(f"{place(c['dest'])}={f} " + " ".join(map(arg, c["call"]["args"])))
        elif "Drop" in k:
            c = k["Drop"]
            require(c["kind"] == "Precise", "drop precision")
            out.append(f"drop {callee(c['fn_ptr']['kind'], d)} {place(c['place'])}")
        elif "Switch" in k:
            s = k["Switch"]
            t = s["data"]
            [(b, idx)] = t["branches"]
            yes, no = s["branches"]
            require(b["Untagged"][0] == {"Bool": False} and idx == 1 and t["fallback"] == 0
                    and not ops(yes) and len(ops(no)) == 2 and ops(no)[1] == "Return"
                    and ops(no)[0]["Assign"][1]["Aggregate"][1] == [], "switch shape")
            out.append("returnUnless " + arg(t["scrutinee"]["Value"]))
        else:
            p, v = k["Assign"]
            if "Use" in v:
                rhs = arg(v["Use"][0])
            elif "Ref" in v:
                rhs = "&" + place(v["Ref"]["place"])
            elif "Aggregate" in v:
                rhs = "(" + ",".join(map(arg, v["Aggregate"][1])) + ")"
            else:
                op, x, y = v["BinaryOp"]
                rhs = f"{arg(x)} {op} {arg(y)}"
            out.append(place(p) + "=" + rhs)
    return ";".join(out)


def traces(d):
    prefix = ops(body(d, 11))[2:6]
    for k, dst, src in ((prefix[0], "r5", "r1"), (prefix[2], "r3", "r4*")):
        p, v = k["Assign"]
        require(place(p) == dst and place(v["Ref"]["place"]) == src, "caller borrow")
    for k, fid, dst, src in ((prefix[1], 20, "r4", "r5"), (prefix[3], 21, "r2", "r3")):
        c = k["Call"]
        require(c["call"]["func"]["Regular"]["kind"] == {"Fun": fid}
                and place(c["dest"]) == dst and list(map(arg, c["call"]["args"])) == [src],
                "clone origin")

    def walk(block, paths):
        for k in ops(block):
            if k == "Return":
                for path in paths:
                    yield path, True
                return
            if "Switch" in k:
                cont = []
                for branch in k["Switch"]["branches"]:
                    for path, returned in walk(branch, paths):
                        if returned:
                            yield path, True
                        else:
                            cont.append(path)
                paths = cont
            elif "Assign" in k:
                require(k["Assign"][0]["kind"] != {"Local": 2}, "overwritten handle")
            else:
                if "Call" in k:
                    c = k["Call"]
                    fid = c["call"]["func"]["Regular"]["kind"]["Fun"]
                    require((c["dest"]["kind"] == {"Local": 2}) == (fid == 21), "clone destination")
                    event = {20: ".load", 21: ".clone"}.get(fid, ".other")
                else:
                    c = k["Drop"]
                    host = c["fn_ptr"]["kind"] == {"Fun": 41}
                    require(c["kind"] == "Precise" and host == (c["place"]["kind"] == {"Local": 2}),
                            "wrong Host drop")
                    event = ".release" if host else ".other"
                paths = [p + (event,) for p in paths]
        for path in paths:
            yield path, False

    paths = []
    for path, returned in walk(body(d, 11), [()]):
        require(returned, "fallthrough")
        paths.append(path)
    require(paths, "empty callback")
    return paths


def emit(d):
    require(d["target_information"][0]["value"]["target_pointer_size"] == 8, "usize")
    for i, expected in {
        11: TARGET, 20: "soroban_wasmi::func::caller::_::data",
        21: "soroban_env_host::host::_::clone", 41: "soroban_env_host::host::Host::_::DropGlue",
        48: "alloc::rc::_::clone", 498: "alloc::rc::_::inner",
        499: "alloc::rc::RcInnerPtr::inc_strong", 500: "alloc::rc::_::from_inner_in",
        516: "alloc::rc::Rc::_::DropGlue", 517: "core::ptr::non_null::_::as_ref",
        518: "core::hint::assert_unchecked", 519: "core::num::_::wrapping_add",
        520: "core::cell::_::set", 521: "core::intrinsics::unlikely", 522: "core::intrinsics::abort",
        523: "alloc::rc::RcInnerPtr::strong", 524: "alloc::rc::RcInnerPtr::dec_strong",
        529: "alloc::rc::_::strong_ref", 536: "alloc::rc::_::drop", 538: "core::cell::_::get",
        543: "alloc::rc::_::drop_slow",
    }.items():
        name = "::".join(e["Ident"][0] if "Ident" in e else e.get("Builtin", ["_"])[0]
                         for e in d["fun_decls"][i]["item_meta"]["name"])
        require(name == expected, f"function {i}")
    for i, expected in {
        21: "r4=&r1*.0;r3=&r4*;r2=48 r3;r0=(r2);ret",
        41: "r0=();drop 516 r1*.0;ret",
        48: "r5=&r1*;r4=498 r5;r3=&r4*;r2=499 r3;r6=r1*.0;r8=&r1*.2;r7=clone r8;r0=500 r6 r7;ret",
        498: "r3=&r1*.0;r2=517 r3;r0=&r2*;ret",
        500: "r3=r1;r4=();r5=r2;r0=(r3,r4,r5);ret",
        516: "r0=();r2=&r1*;r3=536 r2;drop drop_glue r1*.2;ret",
        523: "r4=&r1*;r3=strong_ref r4;r2=&r3*;r0=538 r2;ret",
        529: "r2=&r1*.0;r0=&r2*;ret",
    }.items():
        require(function(d, i) == expected, f"pointer path {i}")

    def literals(i, template):
        m = re.fullmatch(r"(\d+)".join(map(re.escape, template.split("#"))), function(d, i))
        require(m, f"register flow {i}")
        return m.groups()

    invalid, step, abort = literals(499,
        "r0=();r3=&r1*;r2=strong r3;r6=r2;r5=r6 Ne #;r4=518 r5;r8=r2;r7=519 r8 #;"
        "r12=&r1*;r11=strong_ref r12;r10=&r11*;r13=r7;r9=520 r10 r13;r16=r7;"
        "r15=r16 Eq #;r14=521 r15;returnUnless r14;r17=522 ")
    decrease, = literals(524, "r0=();r5=&r1*;r4=strong_ref r5;r3=&r4*;r8=&r1*;r7=strong r8;"
                         "r9=r7 {'Sub': 'Panic'} #;r6=r9;r2=520 r3 r6;r0=();ret")
    last, = literals(536, "r0=();r5=&r1*;r4=498 r5;r3=&r4*;r2=524 r3;r10=&r1*;r9=498 r10;"
                     "r8=&r9*;r7=523 r8;r6=r7 Eq #;returnUnless r6;r12=&r1*;r11=543 r12;r0=();ret")
    paths = traces(d)
    rows = ",\n   ".join("[" + ", ".join(p) + "]" for p in paths)
    return len(paths), f"""namespace HostHandles
abbrev Count := BitVec 64
inductive Step where
  | invalid | abort (stored : Count) | lastOwner | ok (stored : Count)
def inc (n : Count) : Step :=
  if n ≠ {invalid} then
    let stored := n + {step}
    if stored = {abort} then .abort stored else .ok stored
  else .invalid
def dec (n : Count) : Step :=
  if n < {decrease} then .invalid else
    let stored := n - {decrease}
    if stored = {last} then .lastOwner else .ok stored
inductive Event where
  | load | clone | other | release
def paths : List (List Event) :=
  [{rows}]
end HostHandles
"""
