"""Prove or refute inferred per-key drafts for one committed Address-keyed map.

The extracted straight-line effects become one small program over a map
`Int → Option Int`. Address arguments are integers under an injective
encoding, so equal arguments may alias one key. A concrete search over every
aliasing pattern looks for a violated draft first. Lean then checks either the
draft or its negation at that witness. Both verdicts concern the extracted
effect model, not compiled execution, and stay conditional on extraction.
"""
from itertools import count
import re
import subprocess

from . import effect_records, state_candidates, storage_effects
from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .lean import signature_hashes, statement_hashes, theorem_commands

_INTEGER = r"[iu](?:32|64|128)"
_MAP_TYPE = re.compile(r"Map<Address,(" + _INTEGER + r")>")
_MAP_READ = re.compile(r"(\w+)\.get\((\w+)(?:\.clone\(\))?\)\.unwrap_or\(([0-9][0-9_]*)(?:" + _INTEGER + r")?\)")
_TOKEN = re.compile(r"\s*(?:(\d[\d_]*)(?:" + _INTEGER + r")?|(\w+)|(\.checked_(?:add|sub)\(|\.unwrap\(\)|\.clone\(\)|[-+()]))")
ASSUMPTIONS = [
    "The draft concerns the extracted straight-line effects of one successful call, not compiled execution.",
    "Address arguments have an injective integer encoding, so equal arguments denote one map key.",
    "Successful integer arithmetic agrees with unbounded integers because overflow aborts the call.",
]


class Unsupported(Exception):
    """The effects leave this exact map-program subset."""


def _expr(text, scope):
    """Parse sums, differences, literals, names and checked add/sub with unwrap."""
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
            if tokens[i:i + 2] != [("op", ")"), ("op", ".unwrap()")]:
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


def program(row, fields, field):
    """Translate effects into reads, lets and map updates of one committed map, or raise Unsupported."""
    info = fields.get(field) or {}
    if not _MAP_TYPE.fullmatch(info.get("type") or ""):
        raise Unsupported("not an Address-keyed integer map")
    inputs = row["inputs"]
    keys = [k for k, ty in inputs.items() if ty == "Address"]
    ints = [k for k, ty in inputs.items() if re.fullmatch(_INTEGER, ty)]
    if len(keys) + len(ints) != len(inputs):
        raise Unsupported("unsupported argument type")
    scope = set(ints)
    maps, version, steps, committed = {}, count(1), [], None
    for effect in effect_records.of(row):
        if committed is not None:
            raise Unsupported("effect after commit")
        if isinstance(effect, effect_records.RequireAuth):
            continue
        if (isinstance(effect, effect_records.Get) and effect.field == field and effect.bind is not None
                and effect.default is None and effect.address is None):
            if maps:
                raise Unsupported("second map read")
            maps[effect.bind] = "m0"
        elif isinstance(effect, effect_records.Let):
            read = _MAP_READ.fullmatch(effect.value)
            if read and read[1] in maps:
                if read[2] not in keys:
                    raise Unsupported("map key is not an Address argument")
                steps.append(("read", effect.bind, maps[read[1]], read[2], int(read[3].replace("_", ""))))
            else:
                steps.append(("let", effect.bind, _expr(effect.value, scope)))
            scope.add(effect.bind)
        elif isinstance(effect, effect_records.MapSet) and effect.variable in maps:
            key = effect.index.removesuffix(".clone()")
            if key not in keys:
                raise Unsupported("map key is not an Address argument")
            new = f"m{next(version)}"
            steps.append(("set", new, maps[effect.variable], key, _expr(effect.value, scope)))
            maps[effect.variable] = new
        elif (isinstance(effect, effect_records.Set) and effect.field == field and effect.address is None
              and effect.value in maps):
            committed = maps[effect.value]
        else:
            raise Unsupported(f"unsupported effect {effect.op}")
    if committed is None:
        raise Unsupported("map is not committed")
    return dict(keys=keys, ints=ints, inputs=list(inputs), steps=steps, result=committed)


def _value(node, env):
    kind = node[0]
    if kind == "lit":
        return node[1]
    if kind == "var":
        return env[node[1]]
    a, b = _value(node[1], env), _value(node[2], env)
    return a + b if kind == "add" else a - b


def run_program(prog, pre, args):
    maps, env = {"m0": dict(pre)}, dict(args)
    for step in prog["steps"]:
        if step[0] == "read":
            _, bind, m, key, default = step
            env[bind] = maps[m].get(args[key], default)
        elif step[0] == "let":
            env[step[1]] = _value(step[2], env)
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


def holds(predicate, pre, args, post, k):
    relation = predicate["relation"]
    if predicate["operation"] == "storage_frame":
        if any(args[key] == k for key in relation["excluding"]):
            return True
        return post.get(k) == pre.get(k)
    delta = sum(site["sign"] * args[site["amount"]] for site in predicate["observations"]
                if args[site["key"]] == k)
    return post.get(k, 0) == pre.get(k, 0) + delta


def counterexample(prog, predicate):
    """Search every aliasing pattern with generic values; return the first violation."""
    primes = [3, 5, 7, 11, 13, 17, 19, 23]
    require(len(prog["ints"]) <= len(primes) and len(prog["keys"]) <= 6, "too many arguments to search")
    for part in _partitions(prog["keys"]):
        args = {name: primes[i] for i, name in enumerate(prog["ints"])}
        for cls, members in enumerate(part, start=1):
            for name in members:
                args[name] = cls
        universe = range(1, len(part) + 2)
        for pre in ({}, {k: 100 * k + 1 for k in universe}):
            post = run_program(prog, pre, args)
            for k in universe:
                if not holds(predicate, pre, args, post, k):
                    return dict(arguments={n: args[n] for n in prog["inputs"]}, pre=pre, key=k,
                                post=post.get(k), aliases=[sorted(p) for p in part if len(p) > 1])
    return None


def _lean_expr(node):
    if node[0] == "lit":
        return f"({node[1]} : Int)"
    if node[0] == "var":
        return f"v_{node[1]}"
    sym = "+" if node[0] == "add" else "-"
    return f"({_lean_expr(node[1])} {sym} {_lean_expr(node[2])})"


def lean_program(name, prog):
    params = " ".join(f"(v_{n} : Int)" for n in prog["inputs"])
    lines = [f"def {name} (m0 : Int → Option Int) {params} : Int → Option Int :="]
    for step in prog["steps"]:
        if step[0] == "read":
            _, bind, m, key, default = step
            lines.append(f"  let v_{bind} := ({m} v_{key}).getD ({default} : Int)")
        elif step[0] == "let":
            lines.append(f"  let v_{step[1]} := {_lean_expr(step[2])}")
        else:
            _, new, old, key, node = step
            lines.append(f"  let {new} := upd {old} v_{key} {_lean_expr(node)}")
    lines.append(f"  {prog['result']}")
    return "\n".join(lines)


def claim(fn, prog, predicate):
    binders = " ".join(f"(v_{n} : Int)" for n in prog["inputs"])
    call = f"({fn} pre {' '.join('v_' + n for n in prog['inputs'])})"
    relation = predicate["relation"]
    if predicate["operation"] == "storage_frame":
        guards = "".join(f"k ≠ v_{key} → " for key in relation["excluding"])
        body = f"{guards}{call} k = pre k"
    else:
        terms = [f"(if k = v_{s['key']} then {'-' if s['sign'] == -1 else ''}v_{s['amount']} else 0)"
                 for s in predicate["observations"]]
        body = f"({call} k).getD 0 = (pre k).getD 0 + ({' + '.join(terms)})"
    return f"∀ (pre : Int → Option Int) {binders} (k : Int), {body}"


def _witness_fn(pre):
    expr = "none"
    for k, v in sorted(pre.items(), reverse=True):
        expr = f"if x = {k} then some ({v} : Int) else {expr}"
    return f"(fun x : Int => {expr})"


def proof(fn, prog, witness):
    if witness is None:
        return f"""  intros
  simp only [{fn}, upd]
  repeat' split
  all_goals (try simp_all) <;> (try omega)"""
    args = " ".join(f"({witness['arguments'][n]} : Int)" for n in prog["inputs"])
    return f"""  intro h
  have w := h {_witness_fn(witness['pre'])} {args} ({witness['key']} : Int)
  simp [{fn}, upd] at w"""


def _source(site):
    method = site["method"]
    return "pub " + method if site.get("trait_impl") and re.match(r"fn\b", method) else method


def drafts_for(rows, resolutions):
    """Pair each open map draft with the exact effects it was inferred from."""
    for row in rows:
        predicate = row.get("predicate") or {}
        if (row.get("status") != "open" or row.get("kind") != "accounting" or len(row["entrypoints"]) != 1
                or predicate.get("operation") not in ("storage_frame", "storage_reconciliation")
                or predicate["collection"]["kind"] != "map" or row["dependencies"].get("helper_calls")):
            continue
        target, = row["entrypoints"]
        name = target.split("::")[-1]
        site = resolutions[target]
        analysis = storage_effects.extract(_source(site), [name], address_keys=True)
        if fingerprint(analysis) != row["dependencies"]["effects_sha256"]:
            continue
        method = analysis["endpoints"][name]
        bare = {k: v for k, v in predicate.items() if k != "result"}
        if not any(p == bare for p, _ in state_candidates._goals(method, analysis["fields"])):
            continue
        field = next((f for f, v in analysis["fields"].items()
                      if v["key"] == predicate["collection"]["field"]
                      and v["storage"] == predicate["collection"]["storage"]), None)
        yield row, method, analysis["fields"], field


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


def discharge(rows, resolutions, out, library):
    """Settle each supported map draft as checked or refuted under the extracted model."""
    for i, (row, method, fields, field) in enumerate(drafts_for(rows, resolutions)):
        try:
            prog = program(method, fields, field)
            witness = counterexample(prog, row["predicate"])
            for site in row["predicate"].get("observations", []):
                if site.get("amount") not in prog["ints"] or site.get("key") not in prog["keys"]:
                    raise Unsupported("draft delta is not an argument")
            statement = claim("step", prog, row["predicate"])
            if witness is not None:
                statement = f"¬ ({statement})"
            theorem = f"Draft{i}.claim"
            header = ("import SorobanLean.ProofAudit\n\nnamespace Draft" + str(i) + "\n\n"
                      "def upd (m : Int → Option Int) (k v : Int) : Int → Option Int :=\n"
                      "  fun x => if x = k then some v else m x\n\n"
                      + lean_program("step", prog) + "\n\n")
            signature = header + f"def claim : Prop := {statement}\n\nend Draft{i}\n"
            body = (header + f"theorem claim : {statement} := by\n"
                    + proof("step", prog, witness) + f"\n\nend Draft{i}\n")
            directory = out / "map-drafts" / f"draft-{i}"
            statement_sha256, proof_sha256 = _check(directory, library, theorem, body, signature)
        except (Unsupported, CheckError, OSError, subprocess.TimeoutExpired) as error:
            row["diagnostics"] = list(dict.fromkeys(row.get("diagnostics", []) + [f"map draft: {error}"]))
            row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
            continue
        report = dict(format="srbl-map-draft-v1", draft=row["id"], predicate_sha256=fingerprint(row["predicate"]),
                      verdict="refuted" if witness else "checked", counterexample=witness,
                      theorem=theorem, statement_sha256=statement_sha256, proof_sha256=proof_sha256)
        report["sha256"] = fingerprint(report)
        write_json(directory / "report.json", report)
        status = "refuted_under_model" if witness else "checked_under_model"
        row.update(status=status, proof=status, replay="passed", proposal_sha256=row["sha256"],
                   model_report=str((directory / "report.json").relative_to(out)), receipt=report["sha256"],
                   theorem_types={theorem: statement_sha256})
        if witness:
            row["counterexample"] = witness
        row["assumptions"] = list(dict.fromkeys(row["assumptions"] + ASSUMPTIONS))
        row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
