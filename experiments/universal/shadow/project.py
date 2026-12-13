"""Register-sensitive projection of the two shadow closures and their borrow guards."""
from pathlib import Path
import json


def require(ok, label):
    if not ok:
        raise ValueError(label)


def place(p):
    k = p["kind"]
    if "Local" in k:
        return f"r{k['Local']}"
    if "Global" in k:
        return f"g{k['Global']['id']}"
    base, proj = k["Projection"]
    if proj == "Deref":
        return place(base) + "*"
    tag, field = proj["Field"]
    return place(base) + ("" if tag is None else f":{tag}") + f".{field}"


def literal(c):
    k = c["Untagged"][0]
    if "Bool" in k:
        return str(k["Bool"]).lower()
    if "Discriminant" in k:
        return ":" + str(k["Discriminant"][1])
    ty, value = k["Integer"]["Signed"]
    require(ty == "Isize", "unexpected literal")
    return str(int(value))


def arg(x):
    for kind in ("Read", "Move"):
        if kind in x:
            return place(x[kind])
    if "Copy" in x:
        return place(x["Copy"][0])
    return literal(x["Const"])


def callee(k, d):
    if "Fun" in k:
        return str(k["Fun"])
    info, method = k["Trait"]
    trait = info["Untagged"]["trait_decl_ref"]["id"]
    return d["trait_decls"][trait]["methods"][method]["skip_binder"]["name"]


def registers(d, block):
    rows = []
    for s in block["statements"]:
        k = s["kind"]
        if "StorageLive" in k or "StorageDead" in k:
            continue
        if k == "Return":
            rows.append("return")
        elif "PlaceMention" in k:
            rows.append(place(k["PlaceMention"]))
        elif "Assign" in k:
            p, v = k["Assign"]
            if "Use" in v:
                rhs = arg(v["Use"][0])
            elif "Ref" in v:
                rhs = "&" + place(v["Ref"]["place"])
            elif "Aggregate" in v:
                adt, xs = v["Aggregate"]
                t, variant, _ = adt["Adt"]
                rhs = str(t["id"]) + ("" if variant is None else ":" + str(variant))
                rhs += "(" + ",".join(map(arg, xs)) + ")"
            else:
                op, x, y = v["BinaryOp"]
                rhs = f"{arg(x)} {op} {arg(y)}"
            rows.append(place(p) + "=" + rhs)
        elif "Call" in k:
            c = k["Call"]
            f = callee(c["call"]["func"]["Regular"]["kind"], d)
            rows.append(place(c["dest"]) + "=call" + f + "(" + ",".join(map(arg, c["call"]["args"])) + ")")
        elif "Drop" in k:
            c = k["Drop"]
            require(c["kind"] == "Precise", "drop precision")
            rows.append(f"drop{callee(c['fn_ptr']['kind'], d)}({place(c['place'])})")
        elif "Assert" in k:
            rows.append("assert " + arg(k["Assert"]["assert"]["cond"]))
        else:
            c = k["Switch"]
            t = c["data"]
            scrut = t["scrutinee"]
            val = arg(scrut["Value"]) if "Value" in scrut else "tag " + place(scrut["Discriminant"])
            branches = {literal(x): n for x, n in t["branches"]}
            rows.append([val, branches, t["fallback"], *[registers(d, b) for b in c["branches"]]])
    return rows


def inventory(d):
    rows = {}
    for i in [11, 20, 21, 26, 27, 28, 29, 34, 35, 37, 42, 56, 66, 73, 76]:
        f = d["fun_decls"][i]
        meta = f["item_meta"]
        loc = meta["span"]["Untagged"]["data"]
        name = "::".join(e["Ident"][0] if "Ident" in e else e.get("Builtin", ["_"])[0]
                         for e in meta["name"])
        path = d["files"][loc["file_id"]]["name"]["Local"]
        rows[str(i)] = [name, path.split("/")[-1], loc["beg"]["line"],
                        registers(d, f["body"]["Structured"]["body"])]
    return rows


def lower(rows):
    """Lower the checked control skeleton. Keep both limit calls on extracted dimensions."""
    saved = rows["11"][3][3].split("=")[1]
    entry = rows["26"][3]
    bit = entry[8].split("=")[1]
    cpu, mem = (["cpu_insns", "mem_bytes"][int(entry[i].split(".")[1])] for i in [11, 19])
    c, m = (entry[i].split("(")[1][:-1] for i in [12, 20])
    free, = rows["56"][3][2][1]
    base = rows["76"][3][0].split("=")[1]
    sub = rows["56"][3][4].split()[-1]
    add = rows["73"][3][7].split()[-1]
    return f"""import ShadowFlow

namespace ShadowBudget.Extracted
open BudgetWriteback Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget

def checks (b : BudgetImpl) : Result Status := do
  let first ← b.{cpu}.check_budget_limit {c}
  match first with
  | .Err e => Result.ok (.Err e)
  | .Ok _ => b.{mem}.check_budget_limit {m}

def beginMode (p : Nat) (h : Heap) : Result (Bool × Bool × Heap) :=
  if (h p).flag = {free} then do
    let locked := setFlag h p ({base} - {sub})
    let b := (locked p).value
    let updated := {{b with is_in_shadow_mode := {bit}}}
    let written := setValue locked p updated
    let status ← checks updated
    let released := setFlag written p (({base} - {sub}) + {add})
    match status with
    | .Err _ => Result.ok (false, b.is_in_shadow_mode, released)
    | .Ok _ => Result.ok (true, b.is_in_shadow_mode, released)
  else Result.ok (false, {saved}, h)

def endMode (p : Nat) (prev : Bool) (h : Heap) : Heap :=
  if (h p).flag = {free} then
    let locked := setFlag h p ({base} - {sub})
    let written := setValue locked p {{(locked p).value with is_in_shadow_mode := prev}}
    setFlag written p (({base} - {sub}) + {add})
  else h

def run (p : Nat) (f : Heap → Status × Heap) (h : Heap) : Result Heap := do
  let (go, prev, started) ← beginMode p h
  let current := if go then (f started).2 else started
  Result.ok (endMode p prev current)

end ShadowBudget.Extracted
#assert_module_standard_axioms
"""


def emit(d):
    target, = d["target_information"]
    require(target["key"] == "x86_64-unknown-linux-gnu" and target["value"]["target_pointer_size"] == 8,
            "host target")
    rows = inventory(d)
    require(rows == json.loads(Path(__file__).with_name("registers.json").read_text()),
            "shadow register flow")
    return lower(rows)
