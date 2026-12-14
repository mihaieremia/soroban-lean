#!/usr/bin/env python3
"""Stage a fresh pure collection extraction with typed checks for every SDK external.

Usage after srbl init and srbl extract in a trusted, primed project:
    python3 /path/to/aeneas-bridge/scripts/bind_collections.py extracted/ContractAeneas lean
    (cd lean && lake build ContractAeneas)

Pass --namespace NAME when the project's shim crate is not soroban-sdk-aeneas-shim; NAME is
the crate's Lean namespace (for example aeneas_pool_shim), which Aeneas uses for the externals.

The second step is mandatory. Staging creates candidate bindings and grants no proof credit.
Only the pinned Aeneas split-file format and the pure CollectionExternals model are supported.
"""
import argparse
from pathlib import Path
import re
import shutil


DEFAULT_NAMESPACE = "soroban_sdk_aeneas_shim"


def checks(template, namespace=DEFAULT_NAMESPACE):
    source = template.read_text()
    names = re.findall(r"^axiom\s+(\S+)", source, re.M)
    if not names or len(names) != source.count("@[rust_") or len(names) != source.count("\naxiom "):
        raise ValueError(f"unrecognized declarations in {template}")
    yield "open Aeneas Aeneas.Std Result\n"
    for block in re.split("^axiom ", source, flags=re.M)[1:]:
        statement = " ".join(block.split("\n\n", 1)[0].split())
        name, signature = statement.split(" ", 1)
        if not re.fullmatch(re.escape(namespace) + r"\.(?:Env|(?:BytesN?|Vec|Map)(?:\.\w+)?)", name):
            raise ValueError(f"unsupported external: {name}")
        # Convert the template's axiom declaration to a type check on the
        # actual binding. Preserve explicit and implicit parameter order.
        match = re.fullmatch(r"((?:[({]\w+ : (?:Type _|Std\.Usize)[)}] )*): (.+)", signature)
        if not match:
            raise ValueError(f"unsupported signature: {statement}")
        binders, result = match.groups()
        if binders:
            if result == "Type":
                binders = re.sub(r"\((\w+) :", r"(_\1 :", binders)
            result = f"∀ {binders.rstrip()}, {result}"
        yield f"example : {result} := @{name}\n"


def stage(extracted, lean, namespace=DEFAULT_NAMESPACE):
    module = extracted.name
    if not re.fullmatch(r"[a-zA-Z_]\w*", namespace):
        raise ValueError(f"invalid shim namespace: {namespace}")
    if not re.fullmatch(r"[a-zA-Z_]\w*", module) or not (lean / "lakefile.toml").is_file():
        raise ValueError("expected an extracted module and initialized Lean project")
    generated = {"Types.lean", "Funs.lean"}
    templates = {"TypesExternal_Template.lean", "FunsExternal_Template.lean"}
    if {p.name for p in extracted.glob("*.lean")} != generated | templates:
        raise ValueError("expected a fresh split-file extraction with two SDK templates")
    types_header = ("import SorobanCollectionExternals\n" if namespace == DEFAULT_NAMESPACE else
                    f"import SorobanCollectionModel\n\nbind_soroban_collections {namespace}\n\n")
    files = {
        "TypesExternal.lean": types_header,
        "FunsExternal.lean": f"import {module}.Types\n",
    }
    for name in files:
        files[name] += "".join(checks(extracted / name.replace(".lean", "_Template.lean"), namespace))
    dest = lean / module
    dest.mkdir()
    for name in generated:
        shutil.copyfile(extracted / name, dest / name)
    for name, contents in files.items():
        (dest / name).write_text(contents)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("extracted", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("--namespace", default=DEFAULT_NAMESPACE,
                        help="Lean namespace of the shim crate (default: %(default)s)")
    args = parser.parse_args()
    stage(args.extracted, args.lean, args.namespace)
