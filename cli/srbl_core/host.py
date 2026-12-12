"""Read core Wasm function imports. This is an inventory, never validation or execution."""
import hashlib
from io import BytesIO
import json
from pathlib import Path

from .execution import require


class Reader(BytesIO):
    def take(self, n):
        value = self.read(n)
        require(len(value) == n, "truncated Wasm")
        return value

    def uint(self):
        value = 0
        for shift in range(0, 35, 7):
            byte = self.take(1)[0]
            value |= (byte & 127) << shift
            if byte < 128:
                require(value < 2**32, "invalid Wasm u32")
                return value
        raise ValueError("invalid Wasm u32")

    def vector(self):
        return self.take(self.uint())


def imports(data):
    reader = Reader(data)
    require(reader.take(8) == b"\0asm\1\0\0\0", "expected core Wasm")
    types = []
    seen = set()
    while tag := reader.read(1):
        block = Reader(reader.vector())
        if tag not in (b"\1", b"\2"):
            continue
        require(tag not in seen, "duplicate Wasm section")
        seen.add(tag)
        for _ in range(block.uint()):
            if tag == b"\1":
                require(block.take(1) == b"\x60", "expected function type")
                params, result = block.vector(), block.vector()
                require(set(params + result) <= set(b"\x7f\x7e\x7d\x7c"), "unsupported Wasm value type")
                types.append((params, result))
            else:
                module, name = block.vector().decode(), block.vector().decode()
                require(block.take(1) == b"\0", "expected function import")
                idx = block.uint()
                require(idx < len(types), "missing Wasm type")
                yield module, name, types[idx]
        require(not block.read(1), "trailing Wasm section data")


def report(wasm=None):
    catalog = json.loads(Path(__file__).with_name("host30.json").read_text())
    rows = []
    result = dict(protocol=30, catalog_size=len(catalog), imports=rows, correspondence="open")
    if wasm is None:
        entries = [(mod, export, None) for mod, export in (key.split(".") for key in catalog)]
    else:
        data = wasm.read_bytes()
        result["wasm_sha256"] = hashlib.sha256(data).hexdigest()
        entries = imports(data)
    for module, export, signature in entries:
        row = dict(module=module, export=export, status="unknown")
        rows.append(row)
        key = f"{module}.{export}"
        if key not in catalog:
            continue
        name, args, returns, model = catalog[key]
        row.update(name=name, args=args, returns=returns)
        if signature is not None and signature != (b"\x7e" * len(args), b"\x7e"):
            row.update(status="signature_mismatch")
        elif model:
            row.update(status="model_reference", lean="SorobanLean." + model)
        else:
            row.update(status="unmapped")
    result["model_references"] = sum("lean" in row for row in rows)
    return result


def bindings(data):
    lines = ["import SorobanLean", "", "-- Decoded model aliases only. ABI correspondence is open.",
             "namespace CandidateHost"]
    names = {r["name"]: r["lean"] for r in data["imports"] if "lean" in r}
    for name, ref in sorted(names.items()):
        lines.append(f"abbrev {name} := @{ref}")
    return "\n".join([*lines, "end CandidateHost", "#assert_module_standard_axioms", ""])
