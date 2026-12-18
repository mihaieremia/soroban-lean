"""Prove or refute inferred per-key drafts for one committed Address-keyed map.

The extracted straight-line effects become one small program over a map
`Int → Option Int`. Address arguments are integers under an injective
encoding, so equal arguments may alias one key. A concrete search over every
aliasing pattern looks for a violated draft first. Lean then checks either the
draft or its negation at that witness. Both verdicts concern the extracted
effect model, not compiled execution, and stay conditional on extraction.
"""
from itertools import count
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from . import effect_records, state_candidates, storage_effects
from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .lean import signature_hashes, statement_hashes, theorem_commands

_INTEGER = r"[iu](?:32|64|128)"
_MAP_TYPE = re.compile(r"Map<Address,(" + _INTEGER + r")>")
_MAP_READ = re.compile(r"(\w+)\.get\((\w+)(?:\.clone\(\))?\)\.unwrap_or\(([0-9][0-9_]*)(?:" + _INTEGER + r")?\)")
_TOKEN = re.compile(r"\s*(?:(\d[\d_]*)(?:" + _INTEGER + r")?|(\w+(?:\.(?!checked_|unwrap|clone)\w+)?)|"
                    r"(\.checked_(?:add|sub)\(|\.unwrap(?:_optimized)?\(\)|\.clone\(\)|[-+()]))")
ASSUMPTIONS = [
    "The draft concerns the extracted straight-line effects of one successful call, not compiled execution.",
    "Address arguments have an injective integer encoding, so equal arguments denote one map key.",
    "Successful integer arithmetic agrees with unbounded integers because overflow aborts the call.",
]


POOL = effect_records.POOL
CUSTODY_OLEAN = ".lake/build/lib/lean/SorobanLeanAeneas/Custody.olean"
CUSTODY_ASSUMPTIONS = [
    "The custody claim instantiates Custody.custodyDelta; tracksCustody_iff_of_trace lifts it to TracksCustody "
    "for any successful trace whose token calls are bound to the cited SAC or OpenZeppelin operations.",
]


GUARDS_ENCODED = ("Encoded guards (integer and Address comparisons over arguments, computed locals and literals) "
                  "are hypotheses of a checked claim and facts of a refutation's witness: every successful call "
                  "passes them, and the witness provably does.")


class Unsupported(Exception):
    """The effects leave this exact map-program subset."""


def _expr(text, scope, records=(), member=None):
    """Parse sums, differences, literals, names, `entry.member` and checked add/sub with unwrap."""
    tokens, pos = [], 0
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m or m.end() == pos:
            raise Unsupported(f"expression {text!r}")
        tokens.append(m.group(1) and ("lit", int(m.group(1).replace("_", ""))) or
                      m.group(2) and ("name", m.group(2)) or ("op", m.group(3)))
        pos = m.end()
    tokens.append(("end", None))
    i = 0

    def atom():
        nonlocal i
        kind, value = tokens[i]
        i += 1
        if kind == "lit":
            node = ("lit", value)
        elif kind == "name" and "." in value:
            var, field = value.split(".")
            if var not in records or field != member:
                raise Unsupported(f"unknown member {value}")
            node = ("member", var)
        elif kind == "name":
            if value not in scope:
                raise Unsupported(f"unknown name {value}")
            node = ("var", value)
        elif (kind, value) == ("op", "("):
            node = binary()
            if tokens[i] != ("op", ")"):
                raise Unsupported("unbalanced parenthesis")
            i += 1
        else:
            raise Unsupported(f"unexpected token {value!r}")
        while tokens[i][0] == "op" and tokens[i][1] in (".clone()", ".checked_add(", ".checked_sub("):
            op = tokens[i][1]
            i += 1
            if op == ".clone()":
                continue
            other = binary()
            if tokens[i] != ("op", ")") or tokens[i + 1] not in (("op", ".unwrap()"), ("op", ".unwrap_optimized()")):
                raise Unsupported("checked arithmetic must unwrap")
            i += 2
            node = ("add" if op == ".checked_add(" else "sub", node, other)
        return node

    def binary():
        nonlocal i
        node = atom()
        while tokens[i] in (("op", "+"), ("op", "-")):
            op = "add" if tokens[i][1] == "+" else "sub"
            i += 1
            node = (op, node, atom())
        return node

    node = binary()
    if tokens[i][0] != "end":
        raise Unsupported(f"trailing input in {text!r}")
    return node


def program(row, fields, field, member=None):
    """Translate effects into reads, lets and map updates of one committed map, or raise Unsupported.

    An integer map reads with a default. A struct map, e.g. Map<Address, Record>,
    reads entries that abort when absent and tracks one integer member; every
    other member is an opaque value that only moves with its entry. Computed
    locals become free parameters. Guards, events, TTL extensions and
    cross-contract calls are skipped and named in prog["skipped"].
    """
    info = fields.get(field) or {}
    ty = info.get("type") or ""
    struct = re.fullmatch(r"Map<Address,([A-Z]\w*)>", ty)
    if not _MAP_TYPE.fullmatch(ty) and not struct:
        raise Unsupported("not an Address-keyed integer or struct map")
    if struct:
        if member is None:
            raise Unsupported("struct map draft names no tracked member")
        if not re.fullmatch(_INTEGER, row.get("record_members", {}).get(f"{struct[1]}.{member}", "")):
            raise Unsupported(f"member {member} has no integer type")
    inputs = row["inputs"]
    keys = [k for k, t in inputs.items() if t == "Address"]
    ints = [k for k, t in inputs.items() if re.fullmatch(_INTEGER, t)]
    if len(keys) + len(ints) != len(inputs):
        raise Unsupported("unsupported argument type")
    local_types = row.get("local_types", {})
    scope, opaque, records = set(ints), [], {}
    maps, version, steps, committed, skipped, skipped_effects = {}, count(1), [], None, [], []
    moves, external = [], False

    def free(bind):
        """An uninterpreted integer local: a parameter of the model."""
        if re.fullmatch(_INTEGER, local_types.get(bind, "")):
            opaque.append(bind)
            scope.add(bind)

    for at, effect in enumerate(effect_records.of(row)):
        if isinstance(effect, effect_records.RequireAuth):
            continue
        if isinstance(effect, effect_records.Opaque):
            skipped.append(effect.kind)
            skipped_effects.append(dict(kind=effect.kind, text=effect.text, at=at,
                                        **({"name": effect.bind} if effect.bind is not None else {}),
                                        **({"helpers": effect.helpers} if effect.helpers is not None else {})))
            external |= effect.kind == "external_call"
            if effect.bind is not None:
                free(effect.bind)
            continue
        if isinstance(effect, effect_records.TokenCall):
            # A frame for the map. Transfers become custody moves, in order.
            skipped.append("token_call")
            # A token call can fail (balance, allowance, authorization): reachability treats it as external.
            skipped_effects.append(dict(kind="external_call", text=f"{effect.token}.{effect.method}({effect.args})",
                                        **({"name": effect.bind} if effect.bind is not None else {})))
            if effect.bind is not None:
                free(effect.bind)
            if effect.method in ("transfer", "transfer_from"):
                src, dst, amount = effect.operands()[-3:]
                moves.append(dict(token=effect.token, src=src, dst=dst, amount=amount))
            continue
        if (isinstance(effect, (effect_records.Get, effect_records.Has)) and effect.field != field
                and effect.address is None):
            # Another ledger entry is only a value here.
            if effect.bind is not None and isinstance(effect, effect_records.Get):
                free(effect.bind)
            continue
        if isinstance(effect, effect_records.FieldSet) and effect.variable not in records and effect.variable not in maps:
            # A member of a local struct the map never receives (e.g. an event literal): no map effect.
            # A map write needs a tracked entry, so such a value cannot reach the map.
            continue
        if committed is not None:
            raise Unsupported(f"{effect.op} effect after the map commit")
        if (isinstance(effect, effect_records.Get) and effect.field == field and effect.bind is not None
                and effect.default is None and effect.address is None):
            if maps and not struct:
                raise Unsupported("second map read")
            # Before the single commit, every read of the field sees the entry state.
            maps[effect.bind] = "m0"
        elif isinstance(effect, effect_records.Let):
            read = _MAP_READ.fullmatch(effect.value)
            entry = state_candidates.RECORD_READ.fullmatch(effect.value) if struct else None
            if read and read[1] in maps and not struct:
                if read[2] not in keys:
                    raise Unsupported("map key is not an Address argument")
                steps.append(("read", effect.bind, maps[read[1]], read[2], int(read[3].replace("_", ""))))
            elif entry and entry[1] in maps:
                if entry[2] not in keys:
                    raise Unsupported("map key is not an Address argument")
                steps.append(("get", effect.bind, maps[entry[1]], entry[2]))
                records[effect.bind] = True
                continue
            elif struct and _MAP_READ.fullmatch(effect.value):
                raise Unsupported("struct entry read with a default")
            else:
                steps.append(("let", effect.bind, _expr(effect.value, scope, records, member)))
            scope.add(effect.bind)
        elif isinstance(effect, effect_records.FieldSet):
            if effect.variable not in records:
                raise Unsupported(f"member update of untracked local {effect.variable}")
            if effect.member != member:
                raise Unsupported(f"update of untracked member {effect.member}")
            steps.append(("field", effect.variable, _expr(effect.value, scope, records, member)))
        elif isinstance(effect, effect_records.MapSet) and effect.variable in maps:
            key = effect.index.removesuffix(".clone()")
            if key not in keys:
                raise Unsupported("map key is not an Address argument")
            new = f"m{next(version)}"
            if struct:
                if effect.value not in records:
                    raise Unsupported("map entry value is not a read entry")
                steps.append(("set", new, maps[effect.variable], key, ("entry", effect.value)))
            else:
                steps.append(("set", new, maps[effect.variable], key, _expr(effect.value, scope)))
            maps[effect.variable] = new
        elif (isinstance(effect, effect_records.Set) and effect.field == field and effect.address is None
              and effect.value in maps):
            committed = maps[effect.value]
        else:
            raise Unsupported(f"unsupported effect {effect.op}")
    if committed is None:
        raise Unsupported("map is not committed")
    used = {name for step in steps for name in _names(step)} | {m["amount"] for m in moves}
    opaque = [name for name in dict.fromkeys(opaque) if name in used]
    types = {n: t for n, t in inputs.items() if re.fullmatch(_INTEGER, t)}
    types.update({n: local_types[n] for n in opaque if re.fullmatch(_INTEGER, local_types.get(n, ""))})
    return encode_guards(dict(keys=keys, ints=ints, inputs=list(inputs), steps=steps, result=committed,
                              record=bool(struct), opaque=opaque, skipped=sorted(set(skipped)),
                              skipped_effects=skipped_effects, moves=moves, types=types,
                              bindings=_bindings(row),
                              external=external or bool(row.get("untyped_client_calls", 0))))


def _bindings(row):
    """Effect index of every binding of each name, to check guard operands are not rebound."""
    out = {}
    for i, effect in enumerate(effect_records.of(row)):
        name = effect_records.bind_of(effect)
        if name is not None:
            out.setdefault(name, []).append(i)
    return out


def _names(node):
    if isinstance(node, tuple):
        if node[:1] in (("var",), ("member",)):
            return {node[1]}
        return set().union(*(_names(n) for n in node[1:]))
    return set()


def _value(node, env):
    kind = node[0]
    if kind == "lit":
        return node[1]
    if kind == "var":
        return env[node[1]]
    if kind == "member":
        return env[node[1]][0]
    if kind == "entry":
        return env[node[1]]
    a, b = _value(node[1], env), _value(node[2], env)
    return a + b if kind == "add" else a - b


def run_program(prog, pre, args):
    """The committed map, or None when a struct entry read aborts the call."""
    maps, env = {"m0": dict(pre)}, dict(args)
    for step in prog["steps"]:
        if step[0] == "read":
            _, bind, m, key, default = step
            env[bind] = maps[m].get(args[key], default)
        elif step[0] == "get":
            _, bind, m, key = step
            if args[key] not in maps[m]:
                return None
            env[bind] = maps[m][args[key]]
        elif step[0] == "let":
            env[step[1]] = _value(step[2], env)
        elif step[0] == "field":
            env[step[1]] = (_value(step[2], env), env[step[1]][1])
        else:
            _, new, old, key, node = step
            maps[new] = {**maps[old], args[key]: _value(node, env)}
    return maps[prog["result"]]


def _partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in _partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


def _tracked(entry, record):
    if entry is None:
        return 0
    return entry[0] if record else entry


def holds(predicate, pre, args, post, k, record=False):
    relation = predicate["relation"]
    if predicate["operation"] == "storage_frame":
        if any(args[key] == k for key in relation["excluding"]):
            return True
        return post.get(k) == pre.get(k)
    delta = sum(site["sign"] * args[site["amount"]] for site in predicate["observations"]
                if args[site["key"]] == k)
    return _tracked(post.get(k), record) == _tracked(pre.get(k), record) + delta


def custody_delta(moves, args, t, holder):
    """Custody.custodyDelta: signed amounts of the moves of token t, zero for a self-move."""
    total = 0
    for m in moves:
        if args[m["token"]] == t:
            amount = args[m["amount"]]
            total += (amount if args[m["dst"]] == holder else 0) - (amount if args[m["src"]] == holder else 0)
    return total


def _gap(prog, predicate, pre, args, k):
    """post − (pre + expected change) of the tracked value at k, or None if the call aborts."""
    post = run_program(prog, pre, args)
    if post is None:
        return None
    record = prog["record"]
    if predicate["operation"] == "record_tracks_custody":
        delta = custody_delta(prog["moves"], args, k, args[POOL])
    else:
        delta = sum(site["sign"] * args[site["amount"]] for site in predicate["observations"]
                    if args[site["key"]] == k)
    return _tracked(post.get(k), record) - _tracked(pre.get(k), record) - delta


def _drafted_witness(row, prog, witness, closure, setup):
    """Substitute a drafted setup's target values; return (witness, None) or (witness, rejection reason).

    Encoded guards whose operands are all concrete arguments are checked here,
    before any native run: drafted values that fail one are rejected, never used.
    """
    target_values = (setup or {}).get("target") or {}
    if not target_values:
        return witness, None
    values = {n: int(v) for n, v in (target_values.get("arguments") or {}).items()}
    tracked = target_values.get("tracked")
    substituted = reconcrete(prog, row["predicate"], witness, values, None if tracked is None else int(tracked))
    if substituted is None:
        return witness, "drafted target values give no model counterexample"
    if substituted.get("unless") and not _conditional_reachable(prog, substituted, closure)[0]:
        return witness, "drafted target values meet the excluded equation"
    concrete = {k: v for k, v in substituted["arguments"].items() if type(v) is int}
    for atom in prog.get("guards", []):
        if _atom_names(atom) <= set(concrete) and not guards_hold([atom], concrete):
            return witness, "drafted target values fail the encoded guard " + _lean_atom(atom)
    row["witness_substitution"] = dict(source="replay_setup", arguments=sorted(values), tracked=tracked is not None)
    return substituted, None


def _refined(evidence, first, failure, revised):
    """Name the refinement round: first setup, the failure it met, the revised setup."""
    if first is None:
        return evidence
    return dict(evidence, refined=True, refinement=dict(
        first_response_sha256=first.get("response_sha256"), failure=failure,
        revised_response_sha256=(revised or {}).get("response_sha256"),
        revised_status=(revised or {}).get("status")))


def _replay_with_refinement(row, prog, witness, closure, scan, package, abi, method, fields, field, sources,
                            out, router):
    """Draft a setup, replay, and on failure refine the draft once with the failure and the guard labels.

    Every provider exchange goes through the router, so an offline journal
    replay reproduces both rounds exactly.
    """
    from . import witness_replay
    original, drafted, failure, first = witness, None, None, None
    guards = [e["text"] for e in prog.get("skipped_effects", []) if e["kind"] == "guard"][:16]
    for attempt in (0, 1):
        if router is not None:
            refine = None if attempt == 0 else dict(previous=drafted[0], failure=failure, guards=guards)
            if attempt:
                first = drafted[1]
            drafted = witness_replay.draft_setup(router, scan, package, abi, method, field, fields, sources,
                                                 original, refine=refine)
            row.pop("witness_substitution", None)
            witness, rejected = _drafted_witness(row, prog, original, closure, drafted[0])
            if rejected:
                failure = rejected
                evidence = dict(status="not_reached", reason=rejected, setup=drafted[1])
                if attempt == 0 and drafted[0] is not None:
                    continue
                return witness, _refined(evidence, first, failure if attempt else None, drafted[1])
        evidence = witness_replay.replay(scan, package, abi, method, fields, field, witness, closure,
                                         out / "witness-replay", router=router, sources=sources, drafted=drafted)
        if attempt:
            evidence = _refined(evidence, first, failure, drafted[1])
        if (evidence.get("status") != "not_reached" or router is None or drafted is None
                or drafted[0] is None or attempt):
            return witness, evidence
        failure = evidence.get("reason") or "not reached"
    return witness, evidence


def reconcrete(prog, predicate, witness, values, tracked=None):
    """The witness with drafted integer arguments and tracked pre value, if still a violation.

    Keys and aliasing are kept. The gap is recomputed exactly as the search does,
    so the returned witness is a model counterexample in its own right and the
    Lean refutation is checked on these values.
    """
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    require(set(values) <= set(prog["ints"]) and all(type(v) is int for v in values.values()),
            "drafted values must be integer endpoint arguments")
    args = dict(witness["arguments"], **values)
    key = witness["key"]
    pre = {int(k): v for k, v in witness["pre"].items()}
    if tracked is not None:
        require(type(tracked) is int and key in pre, "drafted tracked value needs the witness entry")
        pre[key] = (tracked, pre[key][1]) if prog["record"] else tracked
    generic = _opaque_choice(prog, args, dict(witness.get("opaque_values") or
                                              {n: primes[len(prog["ints"]) + i] for i, n in enumerate(prog["opaque"])}))
    if generic is None:
        return None  # No computed values pass the encoded guards with these arguments.
    zero = {n: 0 for n in prog["opaque"]}
    if not (_gap(prog, predicate, pre, dict(args, **generic), key) or 0):
        return None
    d0 = _gap(prog, predicate, pre, dict(args, **zero), key)
    unless = {n: _gap(prog, predicate, pre, {**args, **zero, n: 1}, key) - d0 for n in prog["opaque"]}
    unless = {n: a for n, a in unless.items() if a}
    if unless and sum(a * generic[n] for n, a in unless.items()) == -d0:
        return None  # The chosen computed values lie on the excluded plane.
    post = run_program(prog, pre, dict(args, **generic))
    out = dict(witness, arguments=args, pre=pre, post=post.get(key))
    out.pop("unless", None)
    out.pop("opaque_values", None)
    if unless:
        out["unless"] = dict(coefficients=unless, equals=-d0)
    if any(_atom_names(a) & set(prog["opaque"]) for a in prog.get("guards", [])):
        # The Lean premises evaluate the guards at these values: they must hold for the new arguments.
        out["opaque_values"] = generic
    return out


def _opaque_choice(prog, args, previous):
    """Computed values passing every encoded guard with these arguments, or None.

    Candidates are the previous values and every bound a guard puts on a computed
    local (the other operand's value, and one past it), tried in a fixed order.
    """
    names = list(prog["opaque"])
    inner = [a for a in prog.get("guards", []) if _atom_names(a) & set(names)]
    if not inner:
        return dict(previous)
    candidates = {n: [previous.get(n, 1)] for n in names}
    for left, op, right in inner + [(a[2], _FLIP[a[1]], a[0]) for a in inner]:
        if left[0] == "var" and left[1] in candidates and right[1] not in candidates:
            bound = _operand_value(right, args) if right[0] != "addr" else None
            if type(bound) is int:
                candidates[left[1]] += [bound, bound + 1, bound - 1, bound * 2]
    from itertools import product
    for values in product(*(list(dict.fromkeys(candidates[n]))[:8] for n in names)):
        choice = dict(zip(names, values))
        if guards_hold(inner, dict(args, **choice)):
            return choice
    return None


def counterexample(prog, predicate):
    """Search every aliasing pattern with generic values; return the first violation.

    The model is affine in its computed locals, so a reconciliation gap is
    d0 + Σ a·o. A violation with every a = 0 holds for all computed values;
    otherwise it holds exactly off the hyperplane Σ a·o = −d0, which the
    witness names in `unless`. Frames must fail for generic and zero values.
    """
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    free = prog["ints"] + prog["opaque"]
    require(len(free) <= len(primes) // 2 and len(prog["keys"]) <= 6, "too many arguments to search")
    record = prog["record"]
    custody = predicate["operation"] == "record_tracks_custody"
    reconcile = custody or predicate["operation"] == "storage_reconciliation"
    # Only keys the program indexes, move operands and the contract can alias
    # meaningfully; the rest stay apart.
    indexed = [k for k in prog["keys"] if any(step[0] in ("read", "get", "set") and k in step for step in prog["steps"])
               or custody and any(k in (m["token"], m["src"], m["dst"]) for m in prog["moves"])]
    if custody:
        indexed.append(POOL)
    others = [k for k in prog["keys"] if k not in indexed]
    distinct = set(predicate.get("distinct_from_pool", []))
    guards = prog.get("guards", [])
    opaque_names = set(prog["opaque"])
    outer = [a for a in guards if not _atom_names(a) & opaque_names]
    inner = [a for a in guards if _atom_names(a) & opaque_names]
    # Generic integer values, moved past literal lower bounds the guards state.
    shift = {}
    for (kind, name), op, (other, bound) in [(a[0], a[1], a[2]) for a in guards] + [
            (a[2], _FLIP[a[1]], a[0]) for a in guards]:
        if kind == "var" and other == "lit" and op in (">", ">="):
            shift[name] = max(shift.get(name, 0), bound + 1)
    found = None
    prog["satisfiable"] = not guards
    for part in _partitions(indexed):
        if any(POOL in cls and distinct & set(cls) for cls in part):
            continue
        # A token contract never holds a balance of itself: no move's token may
        # share an address with that move's source or destination.
        if custody and any(m["token"] in cls and (m["src"] in cls or m["dst"] in cls)
                           for cls in part for m in prog["moves"]):
            continue
        classes = {}
        for cls, members in enumerate(part + [[k] for k in others], start=1):
            for name in members:
                classes[name] = cls
        # Generic values: arguments and computed locals at a few relative scales, so relational
        # guards (`computed <= argument`) can hold; the first assignment passing every guard wins.
        choice = None
        for arg_scale, opaque_scale, order in ((1, 1, 1), (1, 1, -1), (100, 1, 1), (100, 1, -1), (1, 100, 1),
                                               (1, 100, -1), (10000, 1, 1), (1, 10000, 1)):
            ranked = primes[:len(prog["ints"])][::order]
            base = {name: ranked[i] * arg_scale + shift.get(name, 0) for i, name in enumerate(prog["ints"])}
            base.update(classes)
            generic = {n: primes[len(prog["ints"]) + i] * opaque_scale + shift.get(n, 0)
                       for i, n in enumerate(prog["opaque"])}
            if guards_hold(outer, base) and guards_hold(inner, dict(base, **generic)):
                choice = base, generic
                break
        if choice is None:
            continue
        base, generic = choice
        if not prog["satisfiable"]:
            prog["satisfiable"] = True
            prog["guard_witness"] = dict(arguments={n: base[n] for n in prog["ints"]}, computed=dict(generic))
        universe = range(1, len(part) + len(others) + 2)
        # Keys range over the classes; tokens never named by an argument stay absent.
        full = {k: (100 * k + 1, 1000 * k + 7) if record else 100 * k + 1 for k in universe}
        zero = {n: 0 for n in prog["opaque"]}
        for pre in ([full] if record else [{}, full]):
            for k in universe:
                if reconcile:
                    gap = _gap(prog, predicate, pre, dict(base, **generic), k)
                    if not gap:
                        continue
                    d0 = _gap(prog, predicate, pre, dict(base, **zero), k)
                    slopes = {n: _gap(prog, predicate, pre, {**base, **zero, n: 1}, k) - d0
                              for n in prog["opaque"]}
                    unless = {n: a for n, a in slopes.items() if a}
                else:
                    runs = [dict(base, **values) for values in (generic, zero)]
                    posts = [run_program(prog, pre, args) for args in runs]
                    if any(post is None or holds(predicate, pre, args, post, k, record)
                           for post, args in zip(posts, runs)):
                        continue
                    unless, d0 = {}, 0
                post = run_program(prog, pre, dict(base, **generic))
                witness = dict(arguments={n: base[n] for n in prog["inputs"] + ([POOL] if custody else [])},
                               pre=pre, key=k,
                               post=post.get(k), aliases=[sorted(p) for p in part if len(p) > 1],
                               opaque=sorted(prog["opaque"]))
                if inner:
                    # Computed values that pass the guards off the excluded plane: the refutation is not vacuous.
                    witness["opaque_values"] = generic
                if unless:
                    witness["unless"] = dict(coefficients=unless, equals=-d0)
                elif found is None or "unless" in found:
                    return witness
                if found is None:
                    found = witness
    return found


def _lean_expr(node):
    if node[0] == "lit":
        return f"({node[1]} : Int)"
    if node[0] == "var":
        return f"v_{node[1]}"
    if node[0] == "member":
        return f"v_{node[1]}.1"
    if node[0] == "entry":
        return f"v_{node[1]}"
    sym = "+" if node[0] == "add" else "-"
    return f"({_lean_expr(node[1])} {sym} {_lean_expr(node[2])})"


def _entry(prog):
    return "(Int × Int)" if prog["record"] else "Int"


def _params(prog):
    return prog["inputs"] + prog["opaque"]


def lean_program(name, prog):
    params = " ".join(f"(v_{n} : Int)" for n in _params(prog))
    entry = _entry(prog)
    result = f"Option (Int → Option {entry})" if prog["record"] else f"Int → Option {entry}"
    lines = [f"def {name} (m0 : Int → Option {entry}) {params} : {result} :="]
    for step in prog["steps"]:
        if step[0] == "read":
            _, bind, m, key, default = step
            lines.append(f"  let v_{bind} := ({m} v_{key}).getD ({default} : Int)")
        elif step[0] == "get":
            _, bind, m, key = step
            lines += [f"  match {m} v_{key} with", "  | none => none", f"  | some v_{bind} =>"]
        elif step[0] == "let":
            lines.append(f"  let v_{step[1]} := {_lean_expr(step[2])}")
        elif step[0] == "field":
            lines.append(f"  let v_{step[1]} := ({_lean_expr(step[2])}, v_{step[1]}.2)")
        else:
            _, new, old, key, node = step
            lines.append(f"  let {new} := upd {old} v_{key} {_lean_expr(node)}")
    lines.append(f"  {'some ' if prog['record'] else ''}{prog['result']}")
    return "\n".join(lines)


def _body(prog, predicate, post):
    relation = predicate["relation"]
    if predicate["operation"] == "storage_frame":
        guards = "".join(f"k ≠ v_{key} → " for key in relation["excluding"])
        return f"{guards}{post} k = pre k"
    terms = [f"(if k = v_{s['key']} then {'-' if s['sign'] == -1 else ''}v_{s['amount']} else 0)"
             for s in predicate["observations"]]
    if prog["record"]:
        return (f"(({post} k).map Prod.fst).getD 0 = ((pre k).map Prod.fst).getD 0 + "
                f"({' + '.join(terms)})")
    return f"({post} k).getD 0 = (pre k).getD 0 + ({' + '.join(terms)})"


def _lean_var(name):
    return "cpool" if name == POOL else f"v_{name}"


def _moves(prog):
    items = [f"⟨{_lean_var(m['token'])}, {_lean_var(m['src'])}, {_lean_var(m['dst'])}, {_lean_var(m['amount'])}⟩"
             for m in prog["moves"]]
    return f"([{', '.join(items)}] : List (Move Int Int))"


def _custody_body(prog, post):
    if prog["record"]:
        record = f"(({post} t).map Prod.fst).getD 0 - ((pre t).map Prod.fst).getD 0"
    else:
        record = f"({post} t).getD 0 - (pre t).getD 0"
    return f"{record} = custodyDelta {_moves(prog)} t cpool"


def _distinct(predicate):
    return [f"cpool ≠ v_{n}" for n in predicate.get("distinct_from_pool", [])]


def custody_claim(fn, prog, predicate):
    entry = _entry(prog)
    binders = " ".join(f"(v_{n} : Int)" for n in _params(prog))
    call = f"({fn} pre {' '.join('v_' + n for n in _params(prog))})"
    guards = "".join(f"{d} → " for d in _distinct(predicate)) + _premises(prog)
    if prog["record"]:
        return (f"∀ (pre : Int → Option {entry}) {binders} (cpool : Int) (post : Int → Option {entry}) (t : Int), "
                f"{guards}{call} = some post → {_custody_body(prog, 'post')}")
    return f"∀ (pre : Int → Option {entry}) {binders} (cpool : Int) (t : Int), {guards}{_custody_body(prog, call)}"


def _premises(prog):
    """Encodable guards as hypotheses: every successful call passes them."""
    return "".join(f"{_lean_atom(a)} → " for a in prog.get("guards", []))


def claim(fn, prog, predicate):
    if predicate["operation"] == "record_tracks_custody":
        return custody_claim(fn, prog, predicate)
    entry = _entry(prog)
    binders = " ".join(f"(v_{n} : Int)" for n in _params(prog))
    call = f"({fn} pre {' '.join('v_' + n for n in _params(prog))})"
    if prog["record"]:
        return (f"∀ (pre : Int → Option {entry}) {binders} (post : Int → Option {entry}) (k : Int), "
                f"{_premises(prog)}{call} = some post → {_body(prog, predicate, 'post')}")
    return f"∀ (pre : Int → Option {entry}) {binders} (k : Int), {_premises(prog)}{_body(prog, predicate, call)}"


def refutation(fn, prog, predicate, witness=None):
    """A witness that fails the draft for every value of the computed locals off its `unless` hyperplane."""
    entry = _entry(prog)
    custody = predicate["operation"] == "record_tracks_custody"
    if not prog["opaque"] and not prog["record"] and not custody:
        return f"¬ ({claim(fn, prog, predicate)})"
    outer = " ".join(f"(v_{n} : Int)" for n in prog["inputs"])
    inner = " ".join(f"(v_{n} : Int)" for n in prog["opaque"])
    call = f"({fn} pre {' '.join('v_' + n for n in _params(prog))})"
    forall = f"∀ {inner}, " if inner else ""
    names = set(prog["opaque"])
    outer_facts = [_lean_atom(a) for a in prog.get("guards", []) if not _atom_names(a) & names]
    inner_atoms = [_lean_atom(a) for a in prog.get("guards", []) if _atom_names(a) & names]
    off = None
    if witness and witness.get("unless"):
        terms = " + ".join(f"({a} : Int) * v_{n}" for n, a in sorted(witness["unless"]["coefficients"].items()))
        off = f"{terms} ≠ ({witness['unless']['equals']} : Int)"
    forall += "".join(f"{a} → " for a in inner_atoms)
    if off:
        forall += f"{off} → "
    if inner_atoms:
        # Not vacuous: some computed values pass the guards off the excluded plane.
        outer_facts.append(f"(∃ {inner}, {' ∧ '.join(inner_atoms + ([off] if off else []))})")
    facts = f"({' ∧ '.join(outer_facts)}) ∧ " if outer_facts else ""
    if custody:
        facts = " ∧ ".join(_distinct(predicate) + outer_facts)
        facts = f"({facts}) ∧ " if facts else ""
        body = (f"∃ post, {call} = some post ∧ ¬ ({_custody_body(prog, 'post')})" if prog["record"]
                else f"¬ ({_custody_body(prog, call)})")
        return f"∃ (pre : Int → Option {entry}) {outer} (cpool : Int) (t : Int), {facts}{forall}{body}"
    return (f"∃ (pre : Int → Option {entry}) {outer} (k : Int), {facts}{forall}∃ post, {call} = some post ∧ "
            f"¬ ({_body(prog, predicate, 'post')})")


def _witness_fn(pre):
    expr = "none"
    for k, v in sorted(pre.items(), reverse=True):
        value = f"(({v[0]} : Int), ({v[1]} : Int))" if isinstance(v, tuple) else f"({v} : Int)"
        expr = f"if x = {k} then some {value} else {expr}"
    return f"(fun x : Int => {expr})"


_CUSTODY_SIMP = "custodyDelta, Move.delta, List.map, List.sum_cons, List.sum_nil"


def _guard_hyps(prog):
    return " ".join(f"hg{i}" for i, _ in enumerate(prog.get("guards", [])))


def _facts_term(prog, witness, predicate=None):
    """`, proof` of the refutation's fact conjunction over the witness, or "" if there are no facts."""
    names = set(prog["opaque"])
    decidable = len(_distinct(predicate) if predicate else []) + sum(
        1 for a in prog.get("guards", []) if not _atom_names(a) & names)
    inner = [a for a in prog.get("guards", []) if _atom_names(a) & names]
    parts = ["by decide"] * decidable
    if inner:
        values = witness.get("opaque_values", {})
        parts.append(f"⟨{', '.join(str(values[n]) for n in prog['opaque'])}, by decide⟩")
    if not parts:
        return ""
    return ", " + (parts[0] if len(parts) == 1 else "⟨" + ", ".join(parts) + "⟩")


def _intro_tail(prog, witness):
    names = set(prog["opaque"])
    inner = [i for i, a in enumerate(prog.get("guards", [])) if _atom_names(a) & names]
    words = ["v_" + n for n in prog["opaque"]] + [f"hi{i}" for i in inner] + (["off"] if witness.get("unless") else [])
    return f"\n  intro {' '.join(words)}" if words else ""


def custody_proof(fn, prog, witness, predicate):
    names = " ".join("v_" + n for n in _params(prog))
    hyps = " ".join([f"hd{i}" for i, _ in enumerate(_distinct(predicate))] + [_guard_hyps(prog)]).strip()
    if witness is None and prog["record"]:
        # simp_all can loop on duplicate entry reads, so equalities are
        # substituted and conditionals split in bounded passes instead.
        return f"""  intro pre {names} cpool post t {hyps} h
  simp only [{_CUSTODY_SIMP}]
  simp only [{fn}] at h
  repeat' split at h
  all_goals (first | contradiction | (injection h with h; subst h; (try simp only [upd] at *); repeat' split))
  all_goals (try subst_vars)
  all_goals (try (simp only [ite_true, ite_false, ne_eq, Option.some.injEq] at *))
  all_goals (try subst_vars)
  all_goals (try (simp [*] at *))
  all_goals (try subst_vars)
  all_goals (try (simp [*] at *))
  all_goals (try (split_ifs at * <;> (try simp only [Option.some.injEq] at *) <;> (try subst_vars) <;> (try simp at *) <;> omega))
  all_goals (try (simp only [Prod.ext_iff] at *; omega))
  all_goals (try (split_ifs at * <;> (try contradiction) <;> simp_all <;> omega))
  all_goals (try omega)"""
    if witness is None:
        return f"""  intro pre {names} cpool t {hyps}
  simp only [{fn}, upd, {_CUSTODY_SIMP}]
  repeat' split
  all_goals (try simp_all) <;> (try omega)"""
    args = ", ".join(str(witness["arguments"][n]) for n in prog["inputs"])
    facts = _facts_term(prog, witness, predicate)
    intro = _intro_tail(prog, witness)
    # simp may close the goal outright; omega handles what remains.
    finish = ("  refine ⟨_, rfl, ?_⟩\n  simp [upd, custodyDelta, Move.delta]\n  all_goals omega" if prog["record"]
              else f"  simp [{fn}, upd, custodyDelta, Move.delta]\n  all_goals omega")
    return (f"  refine ⟨{_witness_fn(witness['pre'])}, {args}, {witness['arguments'][POOL]}, {witness['key']}"
            f"{facts}, ?_⟩{intro}\n{finish}")


def proof(fn, prog, witness, predicate=None):
    if predicate is not None and predicate["operation"] == "record_tracks_custody":
        return custody_proof(fn, prog, witness, predicate)
    args = " ".join(f"({witness['arguments'][n]} : Int)" for n in prog["inputs"]) if witness else ""
    if witness is None and not prog["record"]:
        return f"""  intros
  simp only [{fn}, upd]
  repeat' split
  all_goals (try simp_all) <;> (try omega)"""
    if witness is None:
        return f"""  intros pre {' '.join('v_' + n for n in _params(prog))} post k {_guard_hyps(prog)} h
  simp only [{fn}] at h
  repeat' split at h
  all_goals (first | contradiction | (injection h with h; subst h; intros; simp only [upd] at *; repeat' split))
  all_goals (try simp_all)
  all_goals (try (simp only [Prod.ext_iff] at *; omega))
  all_goals (try (simp_all; omega))
  all_goals (try omega)"""
    if not prog["opaque"] and not prog["record"]:
        premises = " (by decide)" * len(prog.get("guards", []))
        return f"""  intro h
  have w := h {_witness_fn(witness['pre'])} {args} ({witness['key']} : Int){premises}
  simp [{fn}, upd] at w"""
    intro = _intro_tail(prog, witness)
    return f"""  refine ⟨{_witness_fn(witness['pre'])}, {', '.join(str(witness['arguments'][n]) for n in prog['inputs'])}, {witness['key']}{_facts_term(prog, witness)}, ?_⟩{intro}
  refine ⟨_, rfl, ?_⟩
  simp [upd]
  omega"""


_LITERAL = re.compile(r"(-?\d[\d_]*)(?:[iu](?:32|64|128))?")


def _literal(text):
    match = _LITERAL.fullmatch(text.strip())
    return int(match[1].replace("_", "")) if match else None


def _helper_literals(closure):
    """Literal results of content-pinned, single-expression local helpers."""
    values = {}
    for helper in closure.get("helpers", []):
        source = helper.get("source")
        pin = helper.get("sha256")
        path = helper.get("path")
        if not (isinstance(source, str) and isinstance(pin, str) and isinstance(path, str)
                and sha256(source.encode()).hexdigest() == pin and "{" in source):
            continue
        body = source.split("{", 1)[1].rsplit("}", 1)[0].strip()
        if body.startswith("return "):
            body = body[len("return "):].strip()
        body = body.removesuffix(";").strip()
        value = _literal(body)
        if value is not None:
            values[path] = value
    return values


def _opaque_literals(prog, closure):
    helpers = _helper_literals(closure)
    values = {}
    for effect in prog["skipped_effects"]:
        name = effect.get("name")
        if effect["kind"] != "value" or name is None:
            continue
        value = _literal(effect["text"])
        paths = (effect.get("helpers") or "").split()
        if value is None and len(paths) == 1:
            value = helpers.get(paths[0])
        if value is not None:
            values[name] = value
    return values


_ATOM = re.compile(r"(\w+?|-?\d[\d_]*(?:[iu](?:32|64|128))?)(==|!=|<=|>=|<|>)(\w+?|-?\d[\d_]*(?:[iu](?:32|64|128))?)")
_FLIP = {"==": "==", "!=": "!=", "<": ">", ">": "<", "<=": ">=", ">=": "<="}


def _top_split(text, sep):
    """Split at top-level occurrences of sep (outside parentheses)."""
    parts, depth, current, i = [], 0, "", 0
    while i < len(text):
        if text[i] in "([{":
            depth += 1
        elif text[i] in ")]}":
            depth -= 1
        if not depth and text.startswith(sep, i):
            parts.append(current)
            current, i = "", i + len(sep)
            continue
        current += text[i]
        i += 1
    return parts + [current]


def guard_atoms(text, prog):
    """A guard's successful-path condition as atoms `(x, op, y)`, or None if it is not encodable.

    Operands are integer arguments, Address arguments (== and != only), the
    program's computed locals, or integer literals. Anything else (calls,
    member paths, `||`, other negations, arithmetic) leaves the guard a label.
    """
    match = re.fullmatch(r"(assert_with_error|assert|debug_assert|assert_eq|assert_ne|debug_assert_eq|"
                         r"debug_assert_ne)!\((.*)\)", text)
    if not match:
        return None
    args = _top_split(match[2], ",")
    if match[1] == "assert_with_error":
        if len(args) != 3:
            return None
        conditions = _top_split(args[1], "&&")
    elif match[1].endswith(("assert_eq", "assert_ne")):
        if len(args) < 2:
            return None
        conditions = [args[0] + ("==" if match[1].endswith("eq") else "!=") + args[1]]
    else:
        conditions = _top_split(args[0], "&&")
    keys, ints, opaque = set(prog["keys"]), set(prog["ints"]), set(prog["opaque"])
    atoms = []
    for condition in conditions:
        condition = condition.strip()
        while condition.startswith("(") and condition.endswith(")") and _top_split(condition[1:-1], "&&") == [condition[1:-1]]:
            condition = condition[1:-1]
        atom = _ATOM.fullmatch(condition)
        if not atom:
            return None
        sides = []
        for operand in (atom[1], atom[3]):
            literal = _literal(operand)
            if literal is not None:
                sides.append(("lit", literal))
            elif operand in keys:
                sides.append(("addr", operand))
            elif operand in ints or operand in opaque:
                sides.append(("var", operand))
            else:
                return None
        if any(k == "addr" for k, _ in sides) and (atom[2] not in ("==", "!=") or
                                                   any(k != "addr" for k, _ in sides)):
            return None
        atoms.append((sides[0], atom[2], sides[1]))
    return atoms


def _range(ty):
    bits = int(ty[1:])
    return (0, 2 ** bits - 1) if ty[0] == "u" else (-(2 ** (bits - 1)), 2 ** (bits - 1) - 1)


def _stable(name, prog, at):
    """The operand denotes one value from the guard on: never rebound, shadowed or mutated."""
    bound = prog.get("bindings", {}).get(name, [])
    if name in prog["inputs"]:
        return not bound
    # A computed local: bound exactly once, before the guard (unique names after unshadowing).
    return len(bound) == 1 and bound[0] < at


def encode_guards(prog):
    """Attach encodable guard atoms to prog; guards that are not encodable stay labels.

    Only top-level straight-line `guard` effects qualify: each runs on every
    successful path (a guard in a branch arm is part of a `branch` effect, one
    in a closure or loop is never a guard effect). Every operand must keep one
    value from the guard on. Each integer operand adds its Rust type's range.
    """
    atoms, indexes, labels, records = [], set(), [], []
    for i, effect in enumerate(prog.get("skipped_effects", [])):
        if effect["kind"] != "guard":
            continue
        found = guard_atoms(effect["text"], prog)
        reason = None
        if found is None:
            reason = "outside the encodable subset"
        elif not all(_stable(n, prog, effect.get("at", -1)) for a in found for n in _atom_names(a)):
            reason = "an operand is rebound or mutated"
            found = None
        if found is None:
            labels.append(effect["text"])
            records.append(dict(text=effect["text"], encoded=False, reason=reason))
            continue
        atoms += found
        indexes.add(i)
        records.append(dict(text=effect["text"], encoded=True, index=i))
    # Typed ranges of every integer operand the encoded guards mention (upper bounds included).
    for name in sorted({n for a in atoms for k, n in (a[0], a[2]) if k == "var"}):
        ty = prog.get("types", {}).get(name)
        if ty is None:
            continue
        low, high = _range(ty)
        atoms += [(("var", name), ">=", ("lit", low)), (("var", name), "<=", ("lit", high))]
    prog["guards"], prog["guard_indexes"], prog["guard_labels"] = atoms, indexes, labels
    prog["guard_records"] = records
    return prog


def _operand_value(side, args):
    kind, value = side
    return value if kind == "lit" else args[value]


def guards_hold(atoms, args):
    ops = {"==": lambda a, b: a == b, "!=": lambda a, b: a != b, "<": lambda a, b: a < b,
           ">": lambda a, b: a > b, "<=": lambda a, b: a <= b, ">=": lambda a, b: a >= b}
    return all(ops[op](_operand_value(a, args), _operand_value(b, args)) for a, op, b in atoms)


def _atom_names(atom):
    return {v for k, v in (atom[0], atom[2]) if k != "lit"}


def _lean_atom(atom):
    def side(s):
        return f"({s[1]} : Int)" if s[0] == "lit" else f"v_{s[1]}"
    return f"{side(atom[0])} {'=' if atom[1] == '==' else '≠' if atom[1] == '!=' else atom[1]} {side(atom[2])}"


def _guard_condition(text):
    """A simple successful-path integer condition, or None."""
    match = re.fullmatch(r"(?:assert_ne|debug_assert_ne)!\((\w+),(-?\d[\d_]*(?:[iu](?:32|64|128))?)\)", text)
    if match:
        return match[1], "!=", _literal(match[2])
    match = re.fullmatch(r"(?:assert|debug_assert)!\((.+)\)", text)
    condition = match[1] if match else None
    if condition is None:
        match = re.fullmatch(r"assert_with_error!\([^,]+,([^,]+),.+\)", text)
        condition = match[1] if match else None
    if condition is None:
        return None
    condition = condition.strip().removeprefix("(").removesuffix(")")
    match = re.fullmatch(r"(\w+)(!=|>=|<=|>|<)(-?\d[\d_]*(?:[iu](?:32|64|128))?)", condition)
    if match:
        return match[1], match[2], _literal(match[3])
    match = re.fullmatch(r"(-?\d[\d_]*(?:[iu](?:32|64|128))?)(!=|>=|<=|>|<)(\w+)", condition)
    if not match:
        return None
    reverse = {"!=": "!=", ">=": "<=", "<=": ">=", ">": "<", "<": ">"}
    return match[3], reverse[match[2]], _literal(match[1])


def _excludes(condition, name, target):
    if condition is None or condition[0] != name:
        return False
    _, op, bound = condition
    return (op == "!=" and target == bound) or (op == ">" and target <= bound) or (
        op == ">=" and target < bound) or (op == "<" and target >= bound) or (
        op == "<=" and target > bound)


def _conditional_reachable(prog, witness, closure):
    """Whether source facts place a successful call outside an `unless` plane.

    Return (supported, guard indexes, reason). Literal helper bodies are used
    only when their entire content-pinned body is that literal. A recognized
    assertion is a successful-path constraint; every other guard stays opaque.
    """
    condition = witness["unless"]
    coefficients = condition["coefficients"]
    expected = condition["equals"]
    literals = _opaque_literals(prog, closure)
    fixed = sum(coefficient * literals[name] for name, coefficient in coefficients.items()
                if name in literals)
    unknown = [(name, coefficient) for name, coefficient in coefficients.items() if name not in literals]
    if not unknown:
        if fixed != expected:
            return True, set(), "literal producer is outside the excluded equation"
        return False, set(), "literal producer forces the excluded equation"
    if len(unknown) != 1:
        return False, set(), "no source constraint establishes a value outside the excluded equation"
    name, coefficient = unknown[0]
    remainder = expected - fixed
    if remainder % coefficient:
        return True, set(), "the excluded equation has no integer solution"
    target = remainder // coefficient
    for i, effect in enumerate(prog["skipped_effects"]):
        if effect["kind"] == "guard" and _excludes(_guard_condition(effect["text"]), name, target):
            return True, {i}, f"guard excludes {name} = {target}"
    return False, set(), f"no source constraint establishes {name} != {target}"


def _unchecked_reachability(prog, ignored, closure):
    """Skipped effects that can prevent the concrete witness from reaching the commit."""
    literal_names = set(_opaque_literals(prog, closure))
    unsafe = []
    for i, effect in enumerate(prog["skipped_effects"]):
        if i in ignored:
            continue
        kind = effect["kind"]
        call_value = kind == "value" and effect.get("helpers") and effect.get("name") not in literal_names
        if kind not in ("guard", "call", "external_call", "branch") and not call_value:
            continue
        if kind in ("guard", "branch"):
            label = f"{kind} `{effect['text']}`"
        elif effect.get("helpers"):
            label = "call " + effect["helpers"]
        else:
            label = f"call `{effect['text']}`"
        unsafe.append(label)
    return list(dict.fromkeys(unsafe))


def _open(row, diagnostic, field, witness):
    row["diagnostics"] = list(dict.fromkeys(row.get("diagnostics", []) + ["map draft: " + diagnostic]))
    row[field] = witness
    row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})


def _custody_ready(prog, predicate):
    """The draft's moves are the program's, every operand is a model parameter, and no call is unknown."""
    if prog["external"]:
        raise Unsupported("an unrecognized cross-contract call may move custody")
    if prog["moves"] != predicate["moves"]:
        raise Unsupported("custody moves differ from the extracted token calls")
    for move in prog["moves"]:
        if move["token"] not in prog["keys"]:
            raise Unsupported(f"move token {move['token']} is not an Address argument")
        for holder in (move["src"], move["dst"]):
            if holder != POOL and holder not in prog["keys"]:
                raise Unsupported(f"move holder {holder} is not an Address argument or the contract")
        if move["amount"] not in prog["ints"] + prog["opaque"]:
            raise Unsupported(f"move amount {move['amount']} is neither an argument nor a computed local")


def _source(site):
    method = site["method"]
    return "pub " + method if site.get("trait_impl") and re.match(r"fn\b", method) else method


def drafts_for(rows, resolutions, closures=None, scan=None):
    """Pair each open map draft with the exact effects it was inferred from."""
    llbc_ir = None
    for row in rows:
        predicate = row.get("predicate") or {}
        if (row.get("status") != "open" or row.get("kind") != "accounting" or len(row["entrypoints"]) != 1
                or predicate.get("operation") not in ("storage_frame", "storage_reconciliation",
                                                      "record_tracks_custody")
                or predicate["collection"]["kind"] != "map" or row["dependencies"].get("helper_calls")):
            continue
        if row["dependencies"].get("source") != "llbc" or scan is None:
            continue
        from . import llbc_effects
        if llbc_ir is None:
            llbc_ir = llbc_effects.extract(scan)
        ctx = llbc_effects.draft_context(llbc_ir, scan, row)
        if ctx is not None:
            yield row, *ctx


def _check(directory, library, name, body, signature):
    directory.mkdir(parents=True)
    sig = directory / "Signatures.lean"
    sig.write_text(signature)
    expected = signature_hashes(sig, [name], library, directory)
    source = body + "\n" + theorem_commands([name], True) + "\n#assert_module_standard_axioms\n"
    for label in ("Proof", "Replay"):
        path = directory / (label + ".lean")
        log = directory / (label + ".log")
        path.write_text(source)
        run(["lake", "env", "lean", "--root", directory, path], library, log, timeout=120)
        require(statement_hashes(log, [name]) == expected and path.read_text() == source
                and sig.read_text() == signature, "map draft changed")
    return expected[name], digest(directory / "Proof.lean")


def discharge(rows, resolutions, out, library, closures=None, scan=None, router=None):
    """Settle each supported map draft as checked or refuted under the model."""
    for i, (row, method, fields, field) in enumerate(drafts_for(rows, resolutions, closures, scan=scan)):
        replay_evidence = None
        try:
            prog = program(method, fields, field, row["predicate"]["collection"].get("member"))
            for site in row["predicate"].get("observations", []):
                if site.get("key") not in prog["keys"]:
                    raise Unsupported("draft key is not an Address argument")
                if "amount" in site and site["amount"] not in prog["ints"] + prog["opaque"]:
                    raise Unsupported("draft delta is neither an argument nor a computed local")
            custody = row["predicate"]["operation"] == "record_tracks_custody"
            if custody:
                _custody_ready(prog, row["predicate"])
            witness = counterexample(prog, row["predicate"])
            ignored = set()
            target, = row["entrypoints"]
            closure = (closures or {}).get(target, {})
            if witness is not None and witness.get("unless"):
                reachable, ignored, reason = _conditional_reachable(prog, witness, closure)
                if not reachable:
                    _open(row, "conditional counterexample only: " + reason,
                          "conditional_counterexample", witness)
                    continue
            if prog["guards"] and not prog["satisfiable"]:
                # No assignment passes the encoded guards: a claim under them could hold vacuously.
                row["guards"] = [dict(r, ignored=False) for r in prog["guard_records"]]
                row["guard_status"] = "vacuous_guards"
                row["diagnostics"] = list(dict.fromkeys(row.get("diagnostics", []) + [
                    "map draft: vacuous_guards: no assignment of the arguments and computed locals passes the "
                    "encoded guards with their typed ranges; the draft is neither checked nor refuted under them"]))
                row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
                continue
            # The witness passes every encoded guard (the search requires it), so those cannot block it.
            ignored = set(ignored) | (prog["guard_indexes"] if witness is not None else set())
            if prog["guard_records"]:
                row["guards"] = [dict(r, ignored=r.get("index") in ignored) for r in prog["guard_records"]]
            unchecked = _unchecked_reachability(prog, ignored, closure) if witness is not None else []
            if witness is not None and not unchecked and prog["guard_indexes"]:
                row["reachability"] = "guards_encoded"
            if witness is not None and (unchecked or scan is not None):
                if scan is None:
                    _open(row, "counterexample reachability unchecked: skipped guard/call " + "; ".join(unchecked),
                          "unchecked_counterexample", witness)
                    continue
                from . import witness_replay
                package, name = target.split("::", 1)
                endpoints = [ep["abi"] for ep in scan.get("packages", {}).get(package, {}).get("endpoints", [])
                             if ep.get("name") == name]
                if len(endpoints) != 1:
                    _open(row, "counterexample reachability unconfirmed: witness replay requires endpoint ABI",
                          "unchecked_counterexample", witness)
                    continue
                sources = {}
                for label, ep in (("target", name), *(("initializer", n) for n in
                                                      ("init", "initialize", "__constructor"))):
                    site = resolutions.get(f"{package}::{ep}") or {}
                    if site.get("status") == "resolved" and isinstance(site.get("source"), str):
                        sources[label] = site["source"]
                        # Guards and initializer checks usually live in helpers.
                        for helper in ((closures or {}).get(f"{package}::{ep}") or {}).get("helpers", [])[:8]:
                            if isinstance(helper.get("path"), str) and isinstance(helper.get("source"), str):
                                sources[f"{label}:{helper['path']}"] = helper["source"]
                original = witness
                try:
                    witness, replay_evidence = _replay_with_refinement(
                        row, prog, original, closure, scan, package, endpoints[0], method, fields, field, sources,
                        out, router)
                except (Unsupported, CheckError, OSError, subprocess.TimeoutExpired, ValueError) as error:
                    _open(row, f"counterexample native replay unavailable: {error}", "unchecked_counterexample", original)
                    continue
                row["witness_replay"] = replay_evidence
                if replay_evidence.get("status") != "confirmed":
                    reason = replay_evidence.get("reason") or "native replay produced no reason"
                    label = ("counterexample not reached by native replay: " if
                             replay_evidence.get("status") == "not_reached" else
                             "counterexample native replay unavailable: ")
                    _open(row, label + reason, "unchecked_counterexample", witness)
                    continue
                # Preserve the fail-closed witness if the subsequent Lean
                # refutation check itself cannot be completed.
                row["unchecked_counterexample"] = witness
            elif witness is not None:
                _open(row, "counterexample reachability unconfirmed without native witness replay",
                      "unchecked_counterexample", witness)
                continue
            statement = claim("step", prog, row["predicate"])
            if witness is not None:
                statement = refutation("step", prog, row["predicate"], witness)
            theorem = f"Draft{i}.claim"
            entry = _entry(prog)
            imports = ("import SorobanLean.ProofAudit\nimport SorobanLeanAeneas.Custody\n\n"
                       "open SorobanLeanAeneas.Custody\n" if custody else "import SorobanLean.ProofAudit\n")
            header = (imports + "\nnamespace Draft" + str(i) + "\n\n"
                      f"def upd (m : Int → Option {entry}) (k : Int) (v : {entry}) : Int → Option {entry} :=\n"
                      "  fun x => if x = k then some v else m x\n\n"
                      + lean_program("step", prog) + "\n\n")
            signature = header + f"def claim : Prop := {statement}\n\nend Draft{i}\n"
            body = (header + f"theorem claim : {statement} := by\n"
                    + proof("step", prog, witness, row["predicate"]) + f"\n\nend Draft{i}\n")
            directory = out / "map-drafts" / f"draft-{i}"
            # Custody claims use the bridge library, which requires soroban_lean.
            lean_root = library / "aeneas-bridge" if custody else library
            # `lake env` in an unbuilt bridge would fetch and build Aeneas; decline instead.
            if custody and not (lean_root / CUSTODY_OLEAN).is_file():
                raise CheckError("the custody library is not built: run `lake build` in aeneas-bridge")
            statement_sha256, proof_sha256 = _check(directory, lean_root, theorem, body, signature)
        except (Unsupported, CheckError, OSError, subprocess.TimeoutExpired) as error:
            row["diagnostics"] = list(dict.fromkeys(row.get("diagnostics", []) + [f"map draft: {error}"]))
            row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
            continue
        proposal = row["sha256"]
        if replay_evidence is not None:
            from . import witness_replay
        extra = list(ASSUMPTIONS)
        if prog["record"]:
            extra.append("Struct entries are (tracked member, rest) pairs. The rest is never computed, only "
                         "moved with its entry. Reading an absent entry aborts the call.")
        if prog["opaque"]:
            extra.append("Computed locals " + ", ".join(prog["opaque"]) + " are free integers. A refutation "
                         "holds for every value they take, except where its stated `unless` equation holds.")
        if prog["skipped"]:
            extra.append("Skipped effects (" + ", ".join(prog["skipped"]) + ") write no modeled storage.")
        if custody:
            extra += CUSTODY_ASSUMPTIONS
        if witness and "guard" in prog["skipped"]:
            extra.append("Guards are not modeled: the counterexample assumes a successful call can reach "
                         "these arguments and values.")
        if replay_evidence is not None:
            extra.append(witness_replay.ASSUMPTION)
            if (replay_evidence.get("setup") or {}).get("status") == "drafted":
                extra.append(witness_replay.SETUP_ASSUMPTION)
        if prog["guard_indexes"]:
            extra.append(GUARDS_ENCODED)
        if prog["guard_labels"]:
            extra.append("Guards outside the encodable subset stay labels: " + "; ".join(prog["guard_labels"]) + ".")
        if witness is None:
            extra.append(
                "checked_under_model covers the extracted IR effect model (correspondence = open, "
                "not Funs.lean compiled execution; draft_bridge.discharge handles Funs.lean bridging where applicable)."
            )
        row["assumptions"] = list(dict.fromkeys(row["assumptions"] + extra))
        report = dict(format="srbl-map-draft-v1", draft=row["id"], predicate_sha256=fingerprint(row["predicate"]),
                      verdict="refuted" if witness else "checked", counterexample=witness,
                      theorem=theorem, statement_sha256=statement_sha256, proof_sha256=proof_sha256,
                      assumptions=row["assumptions"])
        if replay_evidence is not None:
            report.update(reachability="replayed", witness_replay=replay_evidence)
        elif row.get("reachability") == "guards_encoded":
            report.update(reachability="guards_encoded")
        report["sha256"] = fingerprint(report)
        write_json(directory / "report.json", report)
        if witness is not None and replay_evidence is not None and replay_evidence.get("status") == "confirmed":
            status = "refuted_under_model"
            row.update(status=status, proof=status, replay="passed", proposal_sha256=proposal,
                       model_report=str((directory / "report.json").relative_to(out)), receipt=report["sha256"],
                       theorem_types={theorem: statement_sha256}, counterexample=witness)
        elif witness is not None:
            _open(row, "counterexample reachability unconfirmed without native witness replay",
                  "unchecked_counterexample", witness)
        else:
            status = "checked_under_model"
            row.update(status=status, proof=status, replay="passed", proposal_sha256=proposal,
                       model_report=str((directory / "report.json").relative_to(out)), receipt=report["sha256"],
                       theorem_types={theorem: statement_sha256})
            row["diagnostics"] = list(dict.fromkeys(row.get("diagnostics", []) + [
                "map draft: checked_under_model covers the extracted IR effect model "
                "(correspondence = open, not Funs.lean compiled execution; "
                "draft_bridge.discharge handles Funs.lean bridging where applicable)"]))
        if replay_evidence is not None:
            row.pop("unchecked_counterexample", None)
            row["reachability"] = "replayed"
        row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
