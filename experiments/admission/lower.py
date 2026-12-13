"""Finite lowering of the one guarded enum transmute absent from Aeneas."""
import re


def lower(raw):
    name = "soroban_env_common.val.Tag"
    values, = re.findall(r'@\[discriminant u8 \[([0-9,]+)\],\s+rust_type "soroban_env_common::val::Tag"', raw)
    tags = re.findall(r'^\| (\w+) : soroban_env_common\.val\.Tag$', raw, re.M)
    codes = dict(zip(map(int, values.split(",")), tags, strict=True))
    if len(codes) != 35 or [codes[i] for i in (15, 63, 80, 127)] != [
            "SmallCodeUpperBound", "ObjectCodeLowerBound", "ObjectCodeUpperBound", "Bad"]:
        raise ValueError("unexpected Tag representation")
    branches = ["  match tag.val with"]
    for i in [*range(15), *range(64, 80)]:
        branches.append(f"  | {i} => ok .{codes[i]}")
    branches.append("  | _ => ok .Bad")
    stub = f"def {name}.from_u8\n  (tag : Std.U8) : Result {name} := do\n  sorry"
    if raw.count(stub) != 1 or raw.count("sorry") != 1 or "axiom " in raw:
        raise ValueError("unexpected partial translation")
    return raw.replace(stub, stub.split(" := do")[0] + " :=\n" + "\n".join(branches))
