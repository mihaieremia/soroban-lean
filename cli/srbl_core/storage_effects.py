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


def _type(p, *, scalar=False, structs=False):
    """Scalar or Map type. structs admits one named user type, e.g. a contracttype record."""
    if p.accept("soroban_sdk"):
        p.expect("::")
    name = p.name()
    if name == "Map" and not scalar:
        p.expect("<")
        key = _type(p, scalar=True)
        p.expect(",")
        value = _type(p, scalar=True, structs=structs)
        p.expect(">")
        return f"Map<{key},{value}>"
    _check(name in _SCALARS or structs and _struct(name) and p.peek() not in ("<", "::"))
    return name


def _value_type(p):
    """An ABI value type for the extended subset: scalar, struct, Map, or an opaque container.

    BytesN<N>, Vec<T> and Option<T> carry values through unchanged; nothing in
    the extended subset does arithmetic on them (expressions need an integer
    for every operator), so admitting the spelling never admits a computation.
    """
    if p.accept("soroban_sdk"):
        p.expect("::")
    name = p.peek()
    if name == "BytesN":
        p.take()
        p.expect("<")
        size = p.take()
        _check(re.fullmatch(r"[1-9][0-9]{0,3}", size))
        p.expect(">")
        return f"BytesN<{size}>"
    if name in ("Vec", "Option"):
        p.take()
        p.expect("<")
        inner = _value_type(p)
        p.expect(">")
        return f"{name}<{inner}>"
    if name == "Result":
        # Named so the gap is actionable: Err returns roll the call back, which needs Ok-path bodies.
        raise ValueError("Result<T, E> outputs are outside the extended subset")
    return _type(p, structs=True)


def _struct(name):
    return bool(re.fullmatch(r"[A-Z]\w*", name)) and name not in _SCALARS and name not in (
        "Map", "Vec", "Option", "Result", "Env", "Self")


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


def abi_shape(ty):
    """The contract-spec ABI shape of an extracted value type, or None.

    Scalars are lower-case names, contracttypes `{"udt": {"name": …}}`, and
    BytesN, Vec, Option and Map nest the same way the scan reports them.
    """
    if not isinstance(ty, str):
        return None
    if ty in _SCALARS:
        return ty.lower()
    m = re.fullmatch(r"BytesN<([1-9][0-9]*)>", ty)
    if m:
        return {"bytes_n": {"n": int(m[1])}}
    for name, slot in (("Vec", "vec"), ("Option", "option")):
        if ty.startswith(name + "<") and ty.endswith(">"):
            inner = abi_shape(ty[len(name) + 1:-1])
            if inner is None:
                return None
            return {slot: {"element_type" if slot == "vec" else "value_type": inner}}
    if ty.startswith("Map<") and ty.endswith(">"):
        key, _, value = ty[4:-1].partition(",")
        k, v = abi_shape(key), abi_shape(value)
        return None if k is None or v is None else {"map": {"key_type": k, "value_type": v}}
    if _struct(ty):
        return {"udt": {"name": ty}}
    return None


def _error_shape(name):
    """ABI shapes of a contracterror: the SDK maps a type named exactly `Error` to the builtin."""
    shapes = [{"udt": {"name": name}}]
    if name == "Error":
        shapes.append("error")
    return shapes


def matches_output(row, outputs):
    if row.get("error_type"):
        # The Ok path only: the ABI must be Result<ok, error>, never a bare value.
        if len(outputs) != 1 or not isinstance(outputs[0], dict) or set(outputs[0]) != {"result"}:
            return False
        result = outputs[0]["result"]
        output = row.get("output")
        ok = "void" if output is None else abi_shape(output)
        return (ok is not None and result.get("ok_type") == ok
                and result.get("error_type") in _error_shape(row["error_type"]))
    types = result_types(row.get("output"))
    if types is None:
        # A pass-through value (struct, Option, Vec, BytesN): the exact ABI shape.
        shape = abi_shape(row.get("output"))
        return shape is not None and outputs == [shape]
    expected = types if len(types) <= 1 else [{"tuple": {"value_types": types}}]
    return outputs == expected


def _key(p):
    p.expect("&")
    return _key_name(p)


def _key_name(p):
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

    def type_(self):
        return _type(self.p)

    def input_type(self):
        return _type(self.p)

    def signature(self):
        p = self.p
        p.expect("(")
        self.env = p.name()
        p.expect(":")
        self.env_type()
        while p.accept(",") and p.peek() != ")":
            name = p.name()
            _check(name != self.env and name not in self.inputs)
            p.expect(":")
            self.inputs[name] = self.types[name] = self.input_type()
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
            else:
                self.output = self.output_type()
        p.expect("{")

    def env_type(self):
        p = self.p
        if p.accept("soroban_sdk"):
            p.expect("::")
        p.expect("Env")

    def output_type(self):
        p = self.p
        if p.accept("Option"):
            p.expect("<")
            output = f"Option<{_type(p)}>"
            p.expect(">")
            return output
        return _type(p)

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

    unwraps = ("unwrap", "unwrap_or")
    key_argument = None

    def key(self):
        return _key(self.p)

    def diverges(self, mode):
        raise _Unsupported

    def value_reference(self):
        self.p.expect("&")

    def key_type(self):
        self.p.expect("_")

    def ttl(self, storage):
        return False

    def extra(self):
        """Hook for statements outside the base subset. Consumes the statement if True."""
        return False

    def access(self, storage, expected=None):
        p = self.p
        p.expect(".")
        if p.peek() == "extend_ttl" and self.ttl(storage):
            return None
        op = p.take()
        _check(op in ("get", "has", "set", "remove"))
        if op == "get" and p.accept("::"):
            p.expect("<")
            self.key_type()
            p.expect(",")
            annotated = self.type_()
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
            field, key = self.key()
            _check(key not in self.inputs)
            item = dict(op=op, field=field)
            if self.key_argument is not None:
                # A tuple-variant key over one argument: a keyed family, like an Address key.
                item["address"] = self.key_argument
                self.key_argument = None
        kind = result = None
        if op == "set":
            p.expect(",")
            self.value_reference()
            kind, item["value"] = self.expression()
        p.expect(")")
        if op == "get":
            _check(expected)
            if p.accept("."):
                mode = p.take()
                _check(mode in self.unwraps)
                p.expect("(")
                if mode == "unwrap_or":
                    _, item["default"] = self.expression(expected)
                elif mode in ("unwrap_or_else", "expect"):
                    self.diverges(mode)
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
        expected = self.type_() if p.accept(":") else None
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
            if self.extra():
                continue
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


_GUARDS = {"assert_with_error", "assert", "assert_eq", "assert_ne", "debug_assert"}
_MAP_READS = {"get", "contains_key", "len", "keys", "values", "clone", "is_empty"}
_ENV_PURE = {"events", "ledger", "current_contract_address", "clone"}
# Token clients and methods are accepted only as renamed by Helpers.mark, which
# checks each call site's exact LLBC callee (impl self type included).
_TOKEN_CLIENTS = {"__srbl_token_client"}
_TOKEN_METHOD = re.compile(r"__srbl_token__(\w+?)__(\d+)")


def _fields(tokens):
    """`{ f: e, g: h }` → [(f, e tokens), (g, h tokens)] at top level."""
    _check(tokens[:1] == ["{"] and tokens[-1:] == ["}"])
    out, current, depth = [], [], 0
    for token in tokens[1:-1] + [","]:
        if token == "," and not depth:
            if current:
                _check(len(current) > 2 and current[1] == ":" and re.fullmatch(r"[a-z_]\w*", current[0]))
                out.append((current[0], current[2:]))
            current = []
            continue
        depth += token in ("(", "[", "{")
        depth -= token in (")", "]", "}")
        current.append(token)
    return out, None


def _join(tokens):
    """Source spelling without layout. Adjacent words keep one space."""
    out = ""
    for token in tokens:
        if out and re.match(r"\w", token) and re.search(r"\w$", out):
            out += " "
        out += token
    return out


class _Extended(_Method):
    """Statements beyond the base subset, for helper-expanded storage inventories.

    Every ledger access is still parsed exactly. Guards, events, TTL
    extensions, calls and computed values become opaque effects, emitted only
    after a token check that they write no storage and mutate no tracked local.
    Struct-valued map entries and one-member updates are typed by use.
    """

    unwraps = ("unwrap", "unwrap_or", "unwrap_optimized", "unwrap_or_else", "expect")

    def value_reference(self):
        # An inlined helper may forward a value that is already a reference.
        self.p.accept("&")

    def diverges(self, mode):
        """The argument of an aborting unwrap: `|| panic…!(…)` or a message."""
        p = self.p
        if mode == "unwrap_or_else":
            p.expect("|", "|")
            _check(p.take() in ("panic_with_error", "panic") and p.peek() == "!")
            p.take()
            _check(p.peek() == "(")
            p.i = self._group(p.i) + 1
        else:
            _check(p.take().startswith('"'))

    def __init__(self, p, address_keys, helpers):
        super().__init__(p, address_keys)
        p.limit = 16384
        self.helpers = helpers
        self.keys = {}
        self.members = {}
        self.clients = {}
        self.typed_sites = set()

    def type_(self):
        return _value_type(self.p)

    def input_type(self):
        # A contracttype argument (struct or enum key) by name; `&T` is not an ABI type.
        return _value_type(self.p)

    def env_type(self):
        # `e: &Env` borrows the same environment; storage calls read the same.
        self.p.accept("&")
        super().env_type()

    def output_type(self):
        p = self.p
        if p.peek() != "Result":
            return _value_type(p)
        # Result<T, E>: helper expansion keeps only the Ok path (an Err return rolls the call back),
        # so the extracted output is T (None for `()`) and E is checked against the ABI.
        p.take()
        p.expect("<")
        if p.accept("("):
            p.expect(")")
            ok = None
        else:
            ok = _value_type(p)
        p.expect(",")
        if p.accept("soroban_sdk"):
            p.expect("::")
        error = p.take()
        _check(re.fullmatch(r"[A-Z]\w*", error) and error not in _SCALARS)
        p.expect(">")
        self.error_type = error
        return ok

    def key(self):
        p = self.p
        if p.tokens[p.i:p.i + 1] == ["&"] and p.tokens[p.i + 1:p.i + 2] and p.tokens[p.i + 1] in self.keys:
            p.take()
            field, key, argument = self.keys[p.take()]
            self.key_argument = argument
            return field, key
        if p.tokens[p.i:p.i + 1] == ["&"]:
            start = p.i
            p.take()
            keyed = self.tuple_key()
            if keyed is not None:
                field, key, self.key_argument = keyed
                return field, key
            p.i = start
        return _key(p)

    def tuple_key(self):
        """`Enum::Variant(k)` over one argument or local, or a member path of one
        (`entry.action.k`), optionally cloned: (field, key, argument), or None
        with the cursor unmoved."""
        p = self.p
        tokens = p.tokens[p.i:p.i + 5]
        if not (len(tokens) == 5 and tokens[1] == "::" and tokens[3] == "("
                and re.fullmatch(r"[A-Z]\w*", tokens[0]) and re.fullmatch(r"[A-Z]\w*", tokens[2])
                and (tokens[4] in self.inputs or tokens[4] in self.types)):
            return None
        start = p.i
        first, _, variant = p.take(), p.take(), p.take()
        p.expect("(")
        path = [p.take()]
        while p.peek() == "." and p.tokens[p.i + 1] != "clone":
            p.take()
            path.append(p.name())
        if p.accept("."):
            p.expect("clone", "(", ")")
        if not p.accept(")"):
            p.i = start
            return None
        return variant[0].lower() + variant[1:], f"{first}::{variant}(_)", ".".join(path)

    def key_type(self):
        p = self.p
        if not p.accept("_"):
            _check(re.fullmatch(r"[A-Z]\w*", p.name()))

    def ttl(self, storage):
        p = self.p
        p.expect("extend_ttl", "(")
        start = p.i - 2
        p.i = self._group(p.i - 1) + 1
        self.opaque(p.tokens[start + 2:p.i], "ttl")
        self.effects.append(dict(op="opaque", kind="ttl", text=storage + "." + _join(p.tokens[start:p.i])))
        return True

    def _group(self, open_index):
        """Index of the bracket that closes the one at open_index."""
        tokens, depth = self.p.tokens, 0
        for i in range(open_index, len(tokens)):
            if tokens[i] in ("(", "[", "{"):
                depth += 1
            elif tokens[i] in (")", "]", "}"):
                depth -= 1
                if not depth:
                    return i
        raise _Unsupported

    def _end(self):
        """Index of the top-level `;` ending this statement, or of the method's `}`."""
        tokens, depth = self.p.tokens, 0
        for i in range(self.p.i, len(tokens)):
            if tokens[i] in ("(", "[", "{"):
                depth += 1
            elif tokens[i] in (")", "]", "}"):
                if not depth:
                    return i
                depth -= 1
            elif tokens[i] == ";" and not depth:
                return i
        raise _Unsupported

    # Types by use. "?" is an opaque local whose integer type is not yet fixed.
    def _is_struct(self, ty):
        # `Self` types a struct literal built inside an inlined impl.
        return isinstance(ty, str) and (_struct(ty) or ty == "Self")

    def _unify(self, kind, expected, setter):
        if kind == "?" and expected not in (None, "?"):
            _check(expected in _INTS)
            setter(expected)
            return expected
        _check(expected in (None, "?") or kind == "?" or kind == expected)
        return kind

    def atom(self, expected):
        p = self.p
        word = p.peek()
        ty = self.types.get(word)
        if self._is_struct(ty) and p.tokens[p.i + 1:p.i + 2] == ["."] and p.tokens[p.i + 2:p.i + 3] != ["clone"]:
            p.take()
            p.expect(".")
            member = p.name()
            _check(p.peek() != "(")
            slot = (ty, member)
            return self._unify(self.members.get(slot, "?"), expected,
                               lambda k: self.members.__setitem__(slot, k))
        if ty == "?":
            p.take()
            if p.tokens[p.i:p.i + 2] == [".", "clone"]:
                p.expect(".", "clone", "(", ")")
            return self._unify("?", expected, lambda k: self.types.__setitem__(word, k))
        return super().atom(None if expected == "?" else expected)

    def expression(self, expected=None):
        p = self.p
        start = p.i
        parens = p.accept("(")
        first = p.i
        kind = self.atom(expected)
        if p.accept("."):
            _check(p.take() in ("checked_add", "checked_sub"))
            p.expect("(")
            other = p.i
            kind = self._pair(first, kind, other)
            p.expect(")", ".")
            _check(p.take() in ("unwrap", "unwrap_optimized"))
            p.expect("(", ")")
        elif p.peek() in ("+", "-"):
            p.take()
            kind = self._pair(first, kind, p.i)
        if parens:
            p.expect(")")
        _check(kind in _INTS or kind == "?" or expected is None or kind == expected)
        return kind, "".join(p.tokens[start:p.i])

    def _pair(self, first, kind, other_index):
        """Parse the right operand and type both sides alike, refining any opaque side."""
        p = self.p
        other = self.atom(kind if kind in _INTS else None)
        if kind == "?" and other in _INTS:
            end = p.i
            p.i = first
            self.atom(other)
            p.i = end
            kind = other
        _check(kind in _INTS or kind == "?")
        _check(other in (kind, "?"))
        return kind

    def map_access(self, reading):
        p = self.p
        if not reading:
            return super().map_access(False)
        var = p.name()
        _check(self.types.get(var, "").startswith("Map<"))
        key, value = self.types[var][4:-1].split(",")
        p.expect(".", "get", "(")
        self.expression(key)
        p.expect(")", ".")
        mode = p.take()
        p.expect("(")
        if mode == "unwrap_or":
            self.expression(value)
            p.expect(")")
        elif mode in ("unwrap", "unwrap_optimized"):
            p.expect(")")
        else:
            # Absence aborts the call: a diverging closure or message.
            _check(mode in ("unwrap_or_else", "expect"))
            if mode == "unwrap_or_else":
                p.expect("|", "|")
                _check(p.take() in ("panic_with_error", "panic") and p.peek() == "!")
                p.take()
                _check(p.peek() == "(")
                p.i = self._group(p.i) + 1
            else:
                _check(p.take().startswith('"'))
            p.expect(")")
        return value

    def _operand(self, tokens):
        """An Address or amount operand: a name, or @pool for the current contract address."""
        if tokens[:1] == ["&"]:
            tokens = tokens[1:]
        if tokens == [self.env, ".", "current_contract_address", "(", ")"]:
            return effect_records.POOL
        if tokens[1:] in ([], [".", "clone", "(", ")"]) and tokens[:1] and (
                tokens[0] in self.inputs or tokens[0] in self.types) and tokens[0] not in self.clients:
            return tokens[0]
        return None

    def _split(self, tokens, open_index):
        """Top-level argument token lists of the group opening at open_index, and its close."""
        args, current, depth = [], [], 0
        for i in range(open_index + 1, len(tokens)):
            token = tokens[i]
            if not depth and token in (",", ")"):
                if current:
                    args.append(current)
                if token == ")":
                    return args, i
                current = []
                continue
            depth += token in ("(", "[", "{")
            depth -= token in (")", "]", "}")
            current.append(token)
        raise _Unsupported

    def token_call(self, tokens):
        """(token, method, operands) of a resolved token-client call spanning tokens, else None."""
        i = 0
        while tokens[i + 1:i + 2] == ["::"] and tokens[i + 2:i + 3] != ["new"]:
            i += 2
        if tokens[i:i + 1] and tokens[i] in _TOKEN_CLIENTS and tokens[i + 1:i + 4] == ["::", "new", "("]:
            args, close = self._split(tokens, i + 3)
            if len(args) != 2 or args[0] not in ([self.env], ["&", self.env]):
                return None
            token = self._operand(args[1])
            rest = close + 1
        elif tokens[:1] and tokens[0] in self.clients:
            token, rest = self.clients[tokens[0]], 1
        else:
            return None
        if token in (None, effect_records.POOL) or tokens[rest:rest + 1] != ["."]:
            return None
        marked = _TOKEN_METHOD.fullmatch(tokens[rest + 1]) if tokens[rest + 1:rest + 2] else None
        if not marked or tokens[rest + 2:rest + 3] != ["("]:
            return None
        method = marked[1]
        args, close = self._split(tokens, rest + 2)
        if close != len(tokens) - 1 or effect_records.TOKEN_METHODS.get(method) != len(args):
            return None
        operands = [self._operand(a) for a in args]
        if None in operands:
            return None
        self.typed_sites.add(int(marked[2]))
        return token, method, operands

    def _client(self, tokens):
        """The token of `Client::new(&e, &t)` spanning tokens, else None."""
        i = 0
        while tokens[i + 1:i + 2] == ["::"] and tokens[i + 2:i + 3] != ["new"]:
            i += 2
        if not (tokens[i:i + 1] and tokens[i] in _TOKEN_CLIENTS and tokens[i + 1:i + 4] == ["::", "new", "("]):
            return None
        args, close = self._split(tokens, i + 3)
        if close != len(tokens) - 1 or len(args) != 2 or args[0] not in ([self.env], ["&", self.env]):
            return None
        token = self._operand(args[1])
        return None if token == effect_records.POOL else token

    def binding(self):
        p = self.p
        start = p.i
        end = self._end()
        _check(p.tokens[end] == ";")
        tokens = p.tokens[start:end]
        mutable = tokens[:1] == ["mut"]
        _check(len(tokens) > 2 and "=" in tokens)
        name = tokens[1] if mutable else tokens[0]
        _check(re.fullmatch(r"[a-zA-Z_]\w*", name) and name != self.env and name not in self.types
               and name not in self.stores and name not in self.keys)
        rest = tokens[2 if mutable else 1:]
        if rest[:1] == ["="]:
            client = self._client(rest[1:])
            call = None if client else self.token_call(rest[1:])
            if client:
                self.clients[name] = client
                self.types[name] = "opaque"
                p.i = end
                return
            if call and call[1] == "balance":
                self.types[name] = "i128"
                self.effects.append(dict(op="token_call", token=call[0], method="balance",
                                         args=",".join(call[2]), bind=name))
                p.i = end
                return
        if not mutable and rest[:1] == ["="] and (len(rest) == 2 and re.fullmatch(r"[A-Z][A-Z_0-9]*", rest[1])
                                                  or len(rest) == 4 and rest[2] == "::"):
            # A storage key alias, e.g. `let key = DataKey::Pool;`.
            p.i = start + 2
            self.keys[name] = _key_name(p) + (None,)
            _check(p.i == end)
            return
        if not mutable and rest[:1] == ["="]:
            # A keyed alias, e.g. `let key = DataKey::Referral(id);`: the same family as the inline key.
            p.i = start + 2
            keyed = self.tuple_key()
            if keyed is not None and p.i == end:
                self.keys[name] = keyed
                return
            p.i = start
        snapshot = (dict(self.types), dict(self.members), dict(self.fields), len(self.effects), dict(self.stores))
        try:
            super().binding()
            _check(p.i == end)
            return
        except _Unsupported:
            self.types, self.members, self.fields, size, self.stores = snapshot
            del self.effects[size:]
        eq = tokens.index("=")
        annotation = tokens[(2 if mutable else 1):eq]
        _check(not annotation or annotation[0] == ":")
        expected = None
        if len(annotation) == 2 and annotation[1] in _INTS:
            expected = annotation[1]
        elif annotation:
            # An opaque value of a type the model never reads, e.g. an event.
            expected = "opaque"
        body = tokens[eq + 1:]
        literal = (len(body) >= 3 and re.fullmatch(r"[A-Z]\w*", body[0]) and body[1] == "{"
                   and self._group(start + (len(tokens) - len(body)) + 1) == end - 1)
        kind, helpers = self.opaque(body, "value")
        p.i = end
        self.types[name] = body[0] if literal else expected or "?"
        self.effects.append(dict(op="opaque", kind=kind, text=_join(body), bind=name,
                                 **({"helpers": helpers} if helpers else {})))
        if literal:
            self.literal_members(name, body)

    def literal_members(self, name, body):
        """`S { f: e, … }`: one field_set per member, precise where the expression parses."""
        p = self.p
        saved_i, saved_tokens = p.i, p.tokens
        fields, _ = _fields(body[1:])
        for member, value in fields:
            p.tokens, p.i = value + ["}"], 0
            try:
                kind, text = self.expression(None)
                _check(p.i == len(value))
                if kind in _INTS:
                    self.members.setdefault((self.types[name], member), kind)
            except _Unsupported:
                text = _join(value)
            self.effects.append(dict(op="field_set", variable=name, member=member, value=text))
        p.tokens, p.i = saved_tokens, saved_i

    def result_expression(self, ty, index):
        """A precise result, else one checked opaque value (a single output only)."""
        p = self.p
        start = p.i
        snapshot = (dict(self.types), dict(self.members), len(self.effects))
        try:
            return super().result_expression(ty, index)
        except _Unsupported:
            self.types, self.members, size = snapshot
            del self.effects[size:]
            p.i = start
        _check(index == 0 and result_types(self.output) == [ty])
        end = self._end()
        _check(p.tokens[end] in ("}", ";"))
        tokens = p.tokens[start:end]
        _check(tokens)
        kind, helpers = self.opaque(tokens, "value")
        p.i = end
        name = f"__srbl_result_{index}"
        while name in p.tokens or name in self.types:
            name += "_"
        self.types[name] = ty
        self.effects.append(dict(op="opaque", kind=kind, text=_join(tokens), bind=name,
                                 **({"helpers": helpers} if helpers else {})))
        return name

    def parse(self):
        self.error_type = None
        start = self.p.i
        row = super().parse()
        if self.error_type:
            # Only the success path from helper expansion is a valid body; Ok/Err left over means it was not.
            if any(t in ("Ok", "Err") for t in self.p.tokens[start:self.p.i]):
                raise _Unsupported("Result<T, E> bodies are extracted on the Ok path after helper expansion")
            row["error_type"] = self.error_type
        sites = self.helpers.client_sites
        if sites:
            typed = {self.helpers.marked[i] for i in self.typed_sites}
            # Client calls left untyped (other clients, other methods, opaque helpers) block custody.
            row["untyped_client_calls"] = len(sites - typed)
        if self.members:
            row["record_members"] = {f"{s}.{m}": t for (s, m), t in sorted(self.members.items())}
        return row

    def frame_branch(self, tokens):
        """Check `if C { A } [else …]` whose arms write no storage and mutate no tracked local."""
        paths = []

        def arm(body):
            depth, statement = 0, []
            for token in body + [";"]:
                if token == ";" and not depth:
                    if statement:
                        if statement[:3] == ["let", "_", "="]:
                            statement = statement[3:]
                        if statement[:1] == ["if"]:
                            walk(statement)
                        else:
                            _, helper_paths = self.opaque(statement, "call")
                            paths.extend(p_ for p_ in helper_paths.split() if p_)
                            for k, t in enumerate(statement):
                                if k and statement[k - 1] == "." and statement[k + 1:k + 2] == ["("]:
                                    for candidate in self.helpers.by_name.get(t, []):
                                        # A method in an arm may not mutate a struct or write storage.
                                        if self.helpers.receiver(candidate["path"]) == "&mut self":
                                            raise _Unsupported(f"branch arm may mutate via `{t}`")
                                        self.helpers.tag(candidate["path"])
                    statement = []
                    continue
                depth += token in ("(", "[", "{")
                depth -= token in (")", "]", "}")
                statement.append(token)

        def walk(tokens_):
            _check(tokens_[:1] == ["if"] and "{" in tokens_)
            depth, open_ = 0, None
            for k, t in enumerate(tokens_):
                if t == "{" and not depth:
                    open_ = k
                    break
                depth += t in ("(", "[")
                depth -= t in (")", "]")
            _check(open_ is not None)
            self.opaque(tokens_[1:open_], "guard")
            close = self._group_in(tokens_, open_)
            arm(tokens_[open_ + 1:close])
            rest = tokens_[close + 1:]
            if rest[:2] == ["else", "if"]:
                walk(rest[1:])
            elif rest[:1] == ["else"]:
                _check(rest[1:2] == ["{"] and self._group_in(rest, 1) == len(rest) - 1)
                arm(rest[2:-1])
            else:
                _check(not rest)

        walk(tokens)
        return " ".join(dict.fromkeys(paths))

    def _group_in(self, tokens, open_index):
        depth = 0
        for i in range(open_index, len(tokens)):
            depth += tokens[i] in ("(", "[", "{")
            depth -= tokens[i] in (")", "]", "}")
            if not depth:
                return i
        raise _Unsupported

    def opaque(self, tokens, kind):
        """Check an uninterpreted statement: no storage, assignment or mutation of tracked locals."""
        paths = []
        tags = set()
        text = _join(tokens)

        def reject(reason):
            raise _Unsupported(f"opaque {kind} `{text[:80]}`: {reason}")

        for i, token in enumerate(tokens):
            nxt = tokens[i + 1:i + 2]
            if token in ("mut", "=", "storage", "return", "unsafe", "?", "if", "else", "match", "for", "while",
                         "loop", "break", "continue"):
                reject(f"`{token}` may change state or control flow outside the model")
            ty = self.types.get(token)
            if token in self.clients:
                tags.add("external")
            after = tokens[i + 2:i + 3] or [""]
            before = tokens[max(i - 2, 0):i] if i >= 2 else [""] + tokens[:i]
            if token in self.types and tokens[i - 1:i] not in (["."], ["::"]) and nxt == ["."]:
                method = after[0]
                calls = tokens[i + 3:i + 4] == ["("]
                if ty.startswith("Map<") and calls and method not in _MAP_READS:
                    reject(f"`{token}.{method}` may mutate a tracked map")
                if self._is_struct(ty) and calls and method != "clone":
                    # Resolve by the receiver's struct type: names collide across impls and free fns.
                    helper = self.helpers.resolve(method, ty) or self.helpers.lookup(method)
                    if helper is None or not self.helpers.reads_self(helper["path"]):
                        reject(f"`{token}.{method}` may mutate a tracked entry")
                    tags |= self.helpers.tag(helper["path"])
                    paths.append(helper["path"])
            if token == self.env and nxt == ["."] and tokens[i - 1:i] not in (["."], ["::"]):
                if after[0] not in _ENV_PURE:
                    reject(f"environment call `{after[0]}`")
            if nxt == ["("] and re.fullmatch(r"[a-z_]\w*", token) and tokens[i - 1:i] != ["."]:
                qualified = tokens[i - 1:i] == ["::"]
                helper = self.helpers.resolve(token, before[0] if qualified else None)
                if helper is not None:
                    tags |= self.helpers.tag(helper["path"])
                    paths.append(helper["path"])
                elif qualified and re.fullmatch(r"[A-Z]\w*", before[0]):
                    if token == "new" and (before[0].endswith("Client") or before[0] in _TOKEN_CLIENTS):
                        tags.add("external")
                elif not self.helpers.external_function(token):
                    reject(f"`{token}` is neither a unique closure helper, a Charon-resolved library function "
                           "nor an associated function")
        if kind in ("value", "call") and "external" in tags:
            kind = "external_call"
        return kind, " ".join(dict.fromkeys(paths))

    def extra(self):
        p = self.p
        start = p.i
        word = p.peek()
        end = self._end()
        tokens = p.tokens[start:end]
        if p.tokens[end] != ";" or word in ("let", "return"):
            return False
        ty = self.types.get(word)
        if self._is_struct(ty) and tokens[1:2] == ["."] and tokens[3:4] == ["="]:
            p.take()
            p.expect(".")
            member = p.name()
            p.expect("=")
            slot = (ty, member)
            value_start = p.i
            try:
                kind, text = self.expression(self.members.get(slot))
                _check(p.i == end)
                if kind in _INTS:
                    self.members.setdefault(slot, kind)
            except _Unsupported:
                p.i = value_start
                self.opaque(p.tokens[value_start:end], "value")
                text = _join(p.tokens[value_start:end])
            self.effects.append(dict(op="field_set", variable=word, member=member, value=text))
            p.i = end + 1
            return True
        call = self.token_call(tokens)
        if call:
            p.i = end + 1
            self.effects.append(dict(op="token_call", token=call[0], method=call[1], args=",".join(call[2])))
            return True
        if word == "__srbl_frame_branch" and tokens[1:3] == ["!", "("]:
            text_tokens = tokens[3:-1]
            helpers = self.frame_branch(text_tokens)
            p.i = end + 1
            self.effects.append(dict(op="opaque", kind="branch", text=_join(text_tokens),
                                     **({"helpers": helpers} if helpers else {})))
            return True
        if word == "__srbl_mutating_call" and tokens[1:3] == ["!", "("]:
            # A non-inlined call that mutates caller structs; the member writes follow it.
            kind, helpers = self.opaque(tokens[3:-1], "call")
            tokens = tokens[3:-1]
        elif tokens[1:2] == ["!"]:
            _check(word in _GUARDS and tokens[2:3] == ["("] and self._group(start + 2) == end - 1)
            kind, helpers = self.opaque(tokens, "guard")
        elif word == self.env and tokens[1:5] == [".", "events", "(", ")"]:
            kind, helpers = self.opaque(tokens, "event")
        elif (word == self.env and tokens[1:3] == [".", "storage"]) or word in self.stores or (
                self.types.get(word, "").startswith("Map<") and tokens[1:3] == [".", "set"]) or (
                self.address_keys and tokens[1:3] == [".", "require_auth"]):
            return False
        else:
            _check(tokens[-1:] == [")"])
            kind, helpers = self.opaque(tokens, "call")
        p.i = end + 1
        self.effects.append(dict(op="opaque", kind=kind, text=_join(tokens),
                                 **({"helpers": helpers} if helpers else {})))
        return True


def _merge(fields, name, entry):
    old = fields.get(name)
    if old:
        if (old["key"] != entry["key"] or old["storage"] != entry["storage"] or
                old["type"] and entry["type"] and old["type"] != entry["type"]):
            raise ValueError(f"conflicting key, durability or type for {name}")
        entry = dict(entry, type=old["type"] or entry["type"])
    fields[name] = entry


def extract(source: str, endpoints=None, *, address_keys=False, helpers=None) -> dict:
    """Inventory all supplied ABI names, defaulting to visible public functions.

    helpers (a storage_helpers.Helpers) selects the extended statement set for
    a helper-expanded source. Without it the base subset is unchanged.
    """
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
        cursor = None
        try:
            cursor = method_parser(source, name)
            parser = _Method(cursor, address_keys) if helpers is None else _Extended(cursor, address_keys, helpers)
            method = parser.parse()
            merged = fields.copy()
            for field, info in parser.fields.items():
                _merge(merged, field, info)
            fields = merged
            methods[name] = method
        except (_Unsupported, ValueError) as error:
            reason = str(error) or "unsupported storage method"
            if not str(error) and helpers is not None and cursor is not None:
                # Name where the extended parser stopped, so the reason is actionable.
                at = cursor.i
                before = _join(cursor.tokens[max(0, at - 8):at])
                after = _join(cursor.tokens[at:at + 8])
                reason = f"unsupported statement at `{before} ⟨here⟩ {after}`"
            errors.append(f"{name}: {reason}")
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
