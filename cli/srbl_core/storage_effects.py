"""Conservative source inventory for straight-line Soroban storage methods.

This is a proposal for a state model, never a proof of Rust semantics. Keys
are source spellings, before SDK serialization. Local map mutations are not
ledger writes until the map is explicitly stored. The caller should supply
the ABI inventory and separately check correspondence to extracted code.
"""
from hashlib import sha256
import re

from . import effect_records
from .infer import _Unsupported, _check, _tokens, method_parser


_INTS = {f"{s}{n}" for s in ("u", "i") for n in (32, 64, 128)}
_SCALARS = _INTS | {"Address", "bool", "Symbol", "Bytes", "String"}


def _type(p, *, scalar=False):
    if p.accept("soroban_sdk"):
        p.expect("::")
    name = p.name()
    if name == "Map" and not scalar:
        p.expect("<")
        key = _type(p, scalar=True)
        p.expect(",")
        value = _type(p, scalar=True)
        p.expect(">")
        return f"Map<{key},{value}>"
    _check(name in _SCALARS)
    return name


def result_types(output):
    """Flat ABI order. Only numeric scalar and product results enter the slot checker."""
    if output is None:
        return []
    if not isinstance(output, str):
        return None
    if output in _INTS:
        return [output]
    if output.startswith("(") and output.endswith(")"):
        parts = output[1:-1].split(",")
        if 2 <= len(parts) <= 12 and all(t in _INTS for t in parts):
            return parts
    return None


def matches_output(row, outputs):
    types = result_types(row.get("output"))
    if types is None:
        return False
    expected = types if len(types) <= 1 else [{"tuple": {"value_types": types}}]
    return outputs == expected


def _key(p):
    p.expect("&")
    first = p.name()
    if p.accept("::"):
        variant = p.name()
        return variant[0].lower() + variant[1:], first + "::" + variant
    _check(re.fullmatch(r"[A-Z][A-Z_0-9]*", first))
    return first, first


class _Method:
    def __init__(self, p, address_keys):
        self.address_keys = address_keys
        self.p = p
        self.types = {}
        self.stores = {}
        self.effects = []
        self.inputs = {}
        self.fields = {}

    def signature(self):
        p = self.p
        p.expect("(")
        self.env = p.name()
        p.expect(":")
        if p.accept("soroban_sdk"):
            p.expect("::")
        p.expect("Env")
        while p.accept(",") and p.peek() != ")":
            name = p.name()
            _check(name != self.env and name not in self.inputs)
            p.expect(":")
            self.inputs[name] = self.types[name] = _type(p)
        p.expect(")")
        self.output = None
        if p.accept("->"):
            if p.accept("("):
                parts = [_type(p, scalar=True)]
                while p.accept(",") and p.peek() != ")":
                    parts.append(_type(p, scalar=True))
                p.expect(")")
                self.output = "(" + ",".join(parts) + ")"
                _check(result_types(self.output))
            elif p.accept("Option"):
                p.expect("<")
                self.output = f"Option<{_type(p)}>"
                p.expect(">")
            else:
                self.output = _type(p)
        p.expect("{")

    def storage(self):
        p = self.p
        name = p.name()
        if name != self.env:
            _check(name in self.stores)
            return self.stores[name]
        p.expect(".", "storage", "(", ")", ".")
        durability = p.name()
        _check(durability in ("persistent", "instance", "temporary"))
        p.expect("(", ")")
        return durability

    def atom(self, expected):
        p = self.p
        word = p.take()
        if word in self.types:
            kind = self.types[word]
            if p.tokens[p.i:p.i+2] == [".", "clone"]:
                p.expect(".", "clone", "(", ")")
        elif word in ("true", "false"):
            kind = "bool"
        else:
            match = re.fullmatch(r"([0-9][0-9_]*)([iu](?:32|64|128))?", word)
            _check(match)
            kind = match[2] or expected
            _check(kind in _INTS and (expected is None or expected == kind))
            digits = match[1].replace("_", "")
            _check(len(digits) <= 39 and int(digits) < 2 ** (int(kind[1:]) - (kind[0] == "i")))
        _check(expected is None or kind == expected)
        return kind

    def expression(self, expected=None):
        p = self.p
        start = p.i
        parens = p.accept("(")
        kind = self.atom(expected)
        if p.accept("."):
            _check(kind in _INTS and p.take() in ("checked_add", "checked_sub"))
            p.expect("(")
            self.atom(kind)
            p.expect(")", ".", "unwrap", "(", ")")
        elif p.peek() in ("+", "-"):
            _check(kind in _INTS)
            p.take()
            self.atom(kind)
        if parens:
            p.expect(")")
        return kind, "".join(p.tokens[start:p.i])

    def access(self, storage, expected=None):
        p = self.p
        p.expect(".")
        op = p.take()
        _check(op in ("get", "has", "set", "remove"))
        if op == "get" and p.accept("::"):
            p.expect("<", "_", ",")
            annotated = _type(p)
            p.expect(">")
            _check(expected in (None, annotated, f"Option<{annotated}>"))
            if expected is None:
                expected = annotated
        p.expect("(")
        if p.peek() == "&" and self.inputs.get(p.tokens[p.i+1]) == "Address":
            _check(self.address_keys)
            p.expect("&")
            arg = p.name()
            field = key = storage + "[Address]"
            item = dict(op=op, field=field, address=arg)
        else:
            field, key = _key(p)
            _check(key not in self.inputs)
            item = dict(op=op, field=field)
        kind = result = None
        if op == "set":
            p.expect(",", "&")
            kind, item["value"] = self.expression()
        p.expect(")")
        if op == "get":
            _check(expected)
            if p.accept("."):
                mode = p.take()
                _check(mode in ("unwrap", "unwrap_or"))
                p.expect("(")
                if mode == "unwrap_or":
                    _, item["default"] = self.expression(expected)
                p.expect(")")
                kind = result = expected
            else:
                _check(expected.startswith("Option<"))
                kind, result = expected[7:-1], expected
        elif op == "has":
            result = "bool"
        _check(result == expected)
        _merge(self.fields, field, dict(key=key, storage=storage, type=kind))
        self.effects.append(item)
        return result

    def map_access(self, reading):
        p = self.p
        var = p.name()
        _check(self.types.get(var, "").startswith("Map<"))
        key, value = self.types[var][4:-1].split(",")
        p.expect(".", "get" if reading else "set", "(")
        _, index = self.expression(key)
        if reading:
            p.expect(")", ".", "unwrap_or", "(")
            self.expression(value)
            p.expect(")")
            return value
        p.expect(",")
        _, expr = self.expression(value)
        p.expect(")")
        self.effects.append(dict(op="map_set", variable=var, index=index, value=expr))

    def binding(self):
        p = self.p
        p.accept("mut")
        name = p.name()
        _check(name != self.env and name not in self.stores and name not in self.types)
        expected = _type(p) if p.accept(":") else None
        p.expect("=")
        start = p.i
        from_storage = p.peek() == self.env or p.peek() in self.stores
        if from_storage:
            storage = self.storage()
            if p.peek() == ";":
                _check(expected is None)
                self.stores[name] = storage
                return
            actual = self.access(storage, expected)
            _check(actual)
            self.effects[-1]["bind"] = name
        elif p.peek() == "Map":
            p.expect("Map", "::", "new", "(", "&", self.env, ")")
            _check(expected and expected.startswith("Map<"))
            actual = expected
        elif self.types.get(p.peek(), "").startswith("Map<"):
            actual = self.map_access(True)
        else:
            actual, _ = self.expression(expected)
        _check(expected is None or actual == expected)
        self.types[name] = actual
        if not from_storage:
            self.effects.append(dict(op="let", bind=name, value="".join(p.tokens[start:p.i])))

    def result_expression(self, ty, index):
        """Keep terminal reads ordered with writes, including reads inside tuples."""
        p = self.p
        if p.peek() != self.env and p.peek() not in self.stores:
            return self.expression(ty)[1]
        _check(ty in _INTS)
        storage = self.storage()
        _check(self.access(storage, ty) == ty)
        # This temporary is an inventory label, never a source identifier.
        name = f"__srbl_result_{index}"
        while name in p.tokens or name in self.types:
            name += "_"
        self.effects[-1].update(bind=name, result_index=index)
        self.types[name] = ty
        return name

    def parse(self):
        self.signature()
        p = self.p
        returned = False
        results = []
        while not p.accept("}"):
            if p.accept("let"):
                self.binding()
            elif (self.address_keys and self.inputs.get(p.peek()) == "Address" and
                  p.tokens[p.i+1:p.i+3] == [".", "require_auth"]):
                address = p.name()
                p.expect(".", "require_auth", "(", ")")
                self.effects.append(dict(op="require_auth", address=address))
            elif p.peek() == self.env or p.peek() in self.stores:
                storage = self.storage()
                returning = p.tokens[p.i+1:p.i+2] in (["get"], ["has"])
                actual = self.access(storage, self.output if returning else None)
                if actual is not None or p.peek() == "}":
                    p.expect("}")
                    returned = actual is not None
                    break
            elif self.types.get(p.peek(), "").startswith("Map<"):
                self.map_access(False)
            else:
                _check(self.output)
                explicit = p.accept("return")
                parts = result_types(self.output)
                if parts and len(parts) > 1:
                    p.expect("(")
                    for index, ty in enumerate(parts):
                        if index:
                            p.expect(",")
                        results.append(self.result_expression(ty, index))
                    p.accept(",")
                    p.expect(")")
                else:
                    results.append(self.result_expression(self.output, 0))
                if explicit:
                    p.accept(";")
                p.expect("}")
                returned = True
                break
            p.expect(";")
        _check(returned == (self.output is not None))

        def touched(*ops):
            return sorted({e["field"] for e in self.effects if e["op"] in ops})

        locals_ = {k: v for k, v in self.types.items() if k not in self.inputs}
        return dict(env=self.env, inputs=self.inputs, local_types=locals_, output=self.output, effects=self.effects,
                    reads=touched("get", "has"), writes=touched("set", "remove"),
                    **({"result_expressions": results} if results else {}))


def _merge(fields, name, entry):
    old = fields.get(name)
    if old:
        if (old["key"] != entry["key"] or old["storage"] != entry["storage"] or
                old["type"] and entry["type"] and old["type"] != entry["type"]):
            raise ValueError(f"conflicting key, durability or type for {name}")
        entry = dict(entry, type=old["type"] or entry["type"])
    fields[name] = entry


def extract(source: str, endpoints=None, *, address_keys=False) -> dict:
    """Inventory all supplied ABI names, defaulting to visible public functions."""
    fields, methods, errors = {}, {}, []
    try:
        tokens = list(_tokens(source))
        names = [name for i, name in enumerate(tokens) if i >= 2 and tokens[i-2:i] == ["pub", "fn"]]
        if endpoints is not None:
            if isinstance(endpoints, str):
                raise ValueError("expected an iterable of ABI endpoint names")
            names = list(endpoints)
        if not names or not all(isinstance(n, str) and n for n in names) or len(set(names)) != len(names):
            raise ValueError("expected unique public endpoint names")
    except (_Unsupported, ValueError) as error:
        names = []
        errors.append(str(error) or "unsupported Rust source")
    for name in names:
        try:
            parser = _Method(method_parser(source, name), address_keys)
            method = parser.parse()
            merged = fields.copy()
            for field, info in parser.fields.items():
                _merge(merged, field, info)
            fields = merged
            methods[name] = method
        except (_Unsupported, ValueError) as error:
            errors.append(f"{name}: {str(error) or 'unsupported storage method'}")
            methods[name] = dict(status="blocked")
    for name, info in fields.items():
        if not info["type"]:
            errors.append(f"{name}: missing storage value type")
    if not fields:
        errors.append("no typed storage fields found")
    # The shapes consumers rely on. A producer change that breaks them fails
    # here, loudly, instead of as a KeyError in whichever consumer runs first.
    for method in methods.values():
        effect_records.validate(method.get("effects", ()))
    return dict(format="srbl-storage-effects-v1", source_sha256=sha256(source.encode()).hexdigest(),
                status="blocked" if errors else "supported", correspondence="open",
                fields=fields, endpoints=methods, diagnostics=errors)
