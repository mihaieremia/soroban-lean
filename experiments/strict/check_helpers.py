"""Check nested helper effects using a fresh Wasm-target extraction and the direct model lock."""
import json
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from srbl_core.execution import digest, require
from srbl_core.transition_report import capture, project, plan, _subject
from srbl_core.storage_transition import UnsupportedTransition


def check(doc):
    code = (HERE / "HelperRegistry.rs").read_text()
    data = doc["translated"]
    require(data["files"][0]["contents"] == code, "different helper fixture")
    source = dict(file="src/lib.rs", source_sha256=digest(HERE / "HelperRegistry.rs"),
                  line=24, end_line=26, status="resolved")
    def extract():
        return project(doc, source, "initialize")

    model = extract()
    pins = json.loads((HERE.parent / "sdk-record-extraction/pins.json").read_text())
    from hashlib import sha256
    require(sha256(model["source"].encode()).hexdigest() == pins["generated_ledger"],
            "helper writes differ from the frozen direct initializer")
    helpers = {c["callee"].split("::")[-1]: c for c in model["calls"] if "definition" in c}
    require(list(helpers) == ["initialize", "accounts", "save", "put", "supply", "zero"], "unresolved helper")
    require(helpers["accounts"]["callee"] == "strict_registry::setup::inner::Writes::accounts",
            "different inherent method")
    generic = [c for c in model["calls"] if c.get("conversion_bounds")]
    require(len(generic) == 4 and generic[0]["type_arguments"] == generic[1]["type_arguments"]
            and generic[2]["type_arguments"] == generic[3]["type_arguments"]
            and generic[0]["type_arguments"] != generic[2]["type_arguments"], "mixed generic applications")
    for w, leaf in zip(model["writes"], ("accounts", "supply"), strict=True):
        require(w["callers"] == [model["declaration"], helpers["initialize"]["declaration"],
                                  helpers[leaf]["declaration"], helpers["save"]["declaration"],
                                  helpers["put"]["declaration"]], "different call path")

    def rejected(table, key, change, reason, action=extract):
        old, table[key] = table[key], change
        try:
            action()
        except UnsupportedTransition as exc:
            require(reason in str(exc), f"unexpected diagnostic: {exc}")
        else:
            raise ValueError(f"accepted {reason}")
        finally:
            table[key] = old

    functions = data["fun_decls"]
    zero = functions[helpers["zero"]["declaration"]]
    rejected(zero, "body", "Opaque", "opaque helper")
    leaf = functions[helpers["accounts"]["declaration"]]
    rejected(leaf["signature"], "inputs", [], "arity mismatch")
    rejected(leaf["signature"]["inputs"][0]["Untagged"]["Ref"], 2, "Mut", "mutable helper")
    parent = functions[helpers["initialize"]["declaration"]]
    ops = parent["body"]["Structured"]["body"]["statements"]
    call = next(op["kind"]["Call"] for op in ops if op["id"] == helpers["supply"]["statement"])
    rejected(call["call"]["func"]["Regular"]["kind"], "Fun", parent["def_id"], "recursive")
    supply = functions[helpers["supply"]["declaration"]]
    save = next(op["kind"]["Call"]["call"]["func"]["Regular"] for op in
                supply["body"]["Structured"]["body"]["statements"] if op["id"] == generic[2]["statement"])
    gen = save["generics"]
    rejected(gen, "types", [], "type arity mismatch")
    rejected(gen, "trait_refs", [], "bound arity mismatch")
    rejected(gen, "types", generic[0]["type_arguments"], "helper bound mismatch")
    ref = gen["trait_refs"][0]["skip_binder"]["Untagged"]
    rejected(ref, "kind", {"Clause": []}, "unresolved helper implementation")
    applied = ref["kind"]["TraitImpl"]["generics"]["types"]
    rejected(applied, 2, applied[0], "implementation substitution mismatch")
    def read_flow():
        return project(doc, dict(source, line=28, end_line=30), "read")

    reader = read_flow()
    path = {c["callee"].split("::")[-1]: c for c in reader["calls"] if "definition" in c}
    require(list(path) == ["read", "load", "find"], "missing read helper")
    for call, helper in (("storage::Persistent::get", "load"), ("map::Map::get", "find")):
        site, = [c for c in reader["calls"] if c["callee"].endswith(call)]
        require(site["callers"] == [reader["declaration"], path["read"]["declaration"],
                                     path[helper]["declaration"]], "different read call path")
    loader = functions[path["load"]["declaration"]]
    lookup = functions[path["find"]["declaration"]]
    rejected(loader, "body", "Opaque", "opaque helper", read_flow)
    rejected(loader["signature"], "output", lookup["signature"]["output"], "read helper type mismatch", read_flow)
    rejected(lookup["signature"]["inputs"], 1, lookup["signature"]["inputs"][0],
             "read helper type mismatch", read_flow)
    schema = json.loads((HERE.parent / "sdk-record-extraction/schema.json").read_bytes())
    reader.pop("source")
    proof = plan(_subject(schema, reader, {"init": model}))
    require(len(proof["theorems"]) == 12, "missing read or chain theorem")

    literal = next(s["kind"]["Assign"][1]["Use"][0]["Const"]["Untagged"][0]["Integer"]["Signed"]
                   for s in zero["body"]["Structured"]["body"]["statements"] if "Assign" in s["kind"])
    literal[1] = "7"
    require("def value1 : BitVec 128 := 7" in extract()["source"], "helper return ignored")
    print("Nine helpers, two ordered writes, twelve rejections and changed return checked.")
    return proof


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        (root / "src").mkdir()
        for src, dst in (("contract.lock", "Cargo.lock"), ("Contract.toml", "Cargo.toml"),
                         ("HelperRegistry.rs", "src/lib.rs")):
            (root / dst).write_bytes((HERE / src).read_bytes())
        inputs = dict(sources={f: digest(root / f) for f in ("Cargo.toml", "src/lib.rs")},
                      lock=digest(root / "Cargo.lock"))
        project_info = dict(contract="Cargo.toml", features=[], feature_flags=[])
        check(capture(root, inputs, "strict-registry", project_info, root / "capture", root))
