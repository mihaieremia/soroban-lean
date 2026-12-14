"""Typed records for the ordered effects that storage_effects.extract() emits.

The JSON artifact stays a list of plain dicts: a key is present only when the
producer set it. Consumers must not index those dicts. They call of(row) and
dispatch on the record class, where every optional key is an explicit None:

- get / has carry bind=None for a read returned as the tail expression.
- get carries default only for unwrap_or, result_index only for tuple results.
- address is set only for Address-keyed fields.
- let, map_set, field_set, require_auth and opaque have no field.
- field_set assigns one member of a local struct value, e.g. a map entry.
- token_call is a call on a token client resolved by type path (SAC or
  OpenZeppelin fungible). args are its operands, comma-separated: names, or
  @pool for e.current_contract_address(). balance carries bind.
- opaque is a statement the model does not interpret: a guard, an event, a
  TTL extension, a cross-contract call or a computed value. kind says which.
  It carries bind for a computed value and helpers for the cited local
  callees. Extraction emits it only after checking it writes no storage.

parse() is the validation boundary. A dict of the wrong shape raises
CheckError there instead of a KeyError deep inside a consumer.
"""
from dataclasses import dataclass, fields as _fields
from typing import Optional, Union

from .execution import CheckError


@dataclass(frozen=True)
class Get:
    field: str
    address: Optional[str] = None
    bind: Optional[str] = None
    default: Optional[str] = None
    result_index: Optional[int] = None
    op = "get"


@dataclass(frozen=True)
class Has:
    field: str
    address: Optional[str] = None
    bind: Optional[str] = None
    op = "has"


@dataclass(frozen=True)
class Set:
    field: str
    value: str
    address: Optional[str] = None
    op = "set"


@dataclass(frozen=True)
class Remove:
    field: str
    address: Optional[str] = None
    op = "remove"


@dataclass(frozen=True)
class Let:
    bind: str
    value: str
    op = "let"


@dataclass(frozen=True)
class MapSet:
    variable: str
    index: str
    value: str
    op = "map_set"


@dataclass(frozen=True)
class FieldSet:
    variable: str
    member: str
    value: str
    op = "field_set"


@dataclass(frozen=True)
class Opaque:
    kind: str
    text: str
    bind: Optional[str] = None
    helpers: Optional[str] = None
    op = "opaque"


OPAQUE_KINDS = ("guard", "event", "ttl", "external_call", "call", "value", "branch")


@dataclass(frozen=True)
class TokenCall:
    token: str
    method: str
    args: str
    bind: Optional[str] = None
    op = "token_call"

    def operands(self):
        return self.args.split(",") if self.args else []


TOKEN_METHODS = {"transfer": 3, "transfer_from": 4, "balance": 1, "approve": 4}
POOL = "@pool"


@dataclass(frozen=True)
class RequireAuth:
    address: str
    op = "require_auth"


Effect = Union[Get, Has, Set, Remove, Let, MapSet, FieldSet, Opaque, TokenCall, RequireAuth]
Storage = (Get, Has, Set, Remove)
Write = (Set, Remove)
KINDS = {cls.op: cls for cls in (Get, Has, Set, Remove, Let, MapSet, FieldSet, Opaque, TokenCall, RequireAuth)}


def parse(raw) -> Effect:
    """One producer dict to its record. Wrong shapes raise CheckError."""
    if isinstance(raw, tuple(KINDS.values())):
        return raw
    if not isinstance(raw, dict):
        raise CheckError(f"storage effect must be an object: {raw!r}")
    cls = KINDS.get(raw.get("op"))
    if cls is None:
        raise CheckError(f"unknown storage effect op: {raw.get('op')!r}")
    spec = {f.name: f for f in _fields(cls)}
    extra = set(raw) - set(spec) - {"op"}
    if extra:
        raise CheckError(f"{cls.op} effect has unexpected keys {sorted(extra)}")
    for name, f in spec.items():
        value = raw.get(name)
        optional = f.default is None
        if value is None and not optional:
            raise CheckError(f"{cls.op} effect is missing required key {name!r}")
        expected = int if name == "result_index" else str
        if value is not None and (not isinstance(value, expected) or isinstance(value, bool)):
            raise CheckError(f"{cls.op} effect key {name!r} must be {expected.__name__}")
    record = cls(**{k: v for k, v in raw.items() if k != "op"})
    if isinstance(record, Get) and record.result_index is not None and record.bind is None:
        raise CheckError("get effect with result_index must bind the result")
    if isinstance(record, Opaque) and record.kind not in OPAQUE_KINDS:
        raise CheckError(f"unknown opaque effect kind {record.kind!r}")
    if isinstance(record, TokenCall) and len(record.operands()) != TOKEN_METHODS.get(record.method, -1):
        raise CheckError(f"token call {record.method!r} has the wrong arity")
    return record


def to_dict(record: Effect) -> dict:
    """The producer's JSON shape: op first, unset optional keys omitted."""
    out = {"op": record.op}
    out.update((f.name, getattr(record, f.name)) for f in _fields(record)
               if getattr(record, f.name) is not None)
    return out


def of(row) -> list:
    """Typed effects of one storage_effects endpoint row."""
    return [parse(raw) for raw in row["effects"]]


def validate(effects):
    """Producer self-check: each effect parses and round-trips unchanged."""
    for raw in effects:
        if to_dict(parse(raw)) != raw:
            raise CheckError(f"storage effect does not round-trip: {raw!r}")


def field_of(record: Effect) -> Optional[str]:
    """The ledger field of a storage access, None for every local or opaque effect."""
    return record.field if isinstance(record, Storage) else None


def bind_of(record: Effect) -> Optional[str]:
    """The local a read, let or opaque value introduces, None for an unbound tail read."""
    return record.bind if isinstance(record, (Get, Has, Let, Opaque, TokenCall)) else None


def value_of(record: Effect) -> Optional[str]:
    """The source expression a set, let, map_set or field_set stores, else None."""
    return record.value if isinstance(record, (Set, Let, MapSet, FieldSet)) else None
