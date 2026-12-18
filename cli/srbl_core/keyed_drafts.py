"""Member reconciliation drafts for keyed struct slots, e.g. `State(k) -> {cash, …}`.

A method that reads one entry of a keyed family, updates members of a local
copy and writes it back under the same key is evaluated symbolically, member
by member. A member gets a draft only if its written value is the entry's own
prior member plus or minus arguments and computed locals:

    post[k].m = pre[k].m + Σ ± delta

Anything else (an opaque conversion on the path, a havocked member, a
different key, several writes) yields no draft and a named reason. This is an
extraction-level proposal, settled separately; it is not a proof.
"""
import re

from . import effect_records, storage_effects

_INTEGER = r"[iu](?:32|64|128)"
_PATH = re.compile(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*")
_LITERAL = re.compile(r"(-?[0-9][0-9_]*)(?:" + _INTEGER + r")?")
_UNWRAP = r"\.(?:unwrap|unwrap_optimized)\(\)|\.unwrap_or_else\(\|\|panic(?:_with_error)?!\(.*\)\)"
_OPERAND = r"[A-Za-z_][\w.]*|-?[0-9][0-9_]*(?:" + _INTEGER + r")?"
_CHECKED = re.compile(r"(.+?)\.checked_(add|sub)\((" + _OPERAND + r")\)(?:" + _UNWRAP + r")")
_BINARY = re.compile(r"(" + _OPERAND + r")([+-])(" + _OPERAND + r")")


class _Unknown(Exception):
    pass


def _linear(base=None, terms=(), flow=()):
    """`base + Σ c·term`, with the ordered flow of copies and updates that produced it."""
    return dict(base=base, terms=list(terms), flow=list(flow))


def _copy(value, label):
    if value.get("opaque"):
        return value
    return dict(value, flow=value.get("flow", []) + [("copy", label)])


def _key(text):
    """A key expression as a member path, without `.clone()` or borrows."""
    text = text.removeprefix("&").replace(".clone()", "")
    return text if _PATH.fullmatch(text) else None


class _Evaluator:
    def __init__(self, row):
        self.inputs = row["inputs"]
        self.types = row.get("local_types", {})
        self.values = {}      # local -> linear value, for scalars
        self.structs = {}     # local -> {member: linear value}, read entries and copies
        self.origin = {}      # struct local -> (field, key) of the entry it was read from
        self.keys = {}        # struct local -> {member: key path} for key-valued members

    def path(self, text):
        """Value of a member path such as `cache.cash` or `entry.action.amount`, or an integer literal."""
        literal = _LITERAL.fullmatch(text)
        if literal:
            return _linear(terms=[(int(literal[1].replace("_", "")), 1)])
        text = text.replace(".clone()", "")
        parts = text.split(".")
        if parts[0] in self.values and len(parts) == 1:
            return self.values[parts[0]]
        if parts[0] in self.structs and len(parts) == 2:
            value = self.structs[parts[0]].get(parts[1])
            if value is None:
                raise _Unknown(f"{text} is not tracked")
            return value
        if parts[0] in self.values and len(parts) == 1:
            return self.values[parts[0]]
        if parts[0] in self.inputs or parts[0] in self.types:
            # An argument (or a member path of one), or a computed local: a symbolic delta.
            if len(parts) > 1 and parts[0] not in self.inputs:
                raise _Unknown(f"{text} is not tracked")
            return _linear(terms=[(1, text)])
        raise _Unknown(f"{text} is unknown")

    def expression(self, text):
        if _PATH.fullmatch(text.replace(".clone()", "")) or _LITERAL.fullmatch(text):
            return self.path(text)
        match = _CHECKED.fullmatch(text)
        if match:
            return self.combine(self.expression(match[1]), match[2], self.path(match[3]))
        match = _BINARY.fullmatch(text)
        if match:
            return self.combine(self.path(match[1]), "add" if match[2] == "+" else "sub", self.path(match[3]))
        raise _Unknown(f"expression `{text[:60]}` is outside the member subset")

    @staticmethod
    def combine(left, op, right):
        for side in (left, right):
            if side.get("opaque"):
                return dict(side)
        if right["base"] is not None:
            raise _Unknown("a delta depends on stored members")
        sign = 1 if op == "add" else -1
        added = [(sign * c, n) for c, n in right["terms"]]
        flow = [("add" if s > 0 else "sub", n) if n != 1 else ("const", s) for s, n in added]
        return _linear(left["base"], left["terms"] + added, left.get("flow", []) + flow)

    def run(self, effects):
        writes = []
        for e in effects:
            if isinstance(e, effect_records.Get) and e.bind is not None and e.address is not None:
                self.structs[e.bind] = _Members(e.field)
                self.origin[e.bind] = (e.field, _key(e.address))
            elif isinstance(e, effect_records.Opaque) and e.bind is not None:
                self.structs.pop(e.bind, None)
                if e.text.startswith(("Self{", "Self {")) or re.match(r"[A-Z]\w*\{", e.text):
                    self.structs[e.bind] = {}
                    self.keys[e.bind] = {}
                else:
                    # An opaque producer cuts member provenance when used as a struct. As a scalar
                    # it is an uninterpreted computed local: a symbolic delta, as in map drafts.
                    self.structs[e.bind] = _Cut(f"`{e.bind}` comes from opaque `{e.text[:60]}`")
                    try:
                        # A copy or checked ± of tracked scalars keeps its linear form.
                        value = self.expression(e.text)
                        self.values[e.bind] = value if not value.get("opaque") else _linear(terms=[(1, e.bind)])
                    except _Unknown:
                        self.values[e.bind] = _linear(terms=[(1, e.bind)])
            elif isinstance(e, effect_records.Let):
                source_ = e.value.replace(".clone()", "")
                if (_PATH.fullmatch(source_) and "." not in source_ and source_ in self.structs
                        and not isinstance(self.structs[source_], _Cut)):
                    source = e.value.replace(".clone()", "")
                    self.structs[e.bind] = dict(self.structs[source])
                    self.origin.pop(e.bind, None)
                    if source in self.origin:
                        self.origin[e.bind] = self.origin[source]
                    self.keys[e.bind] = dict(self.keys.get(source, {}))
                else:
                    try:
                        self.values[e.bind] = self.expression(e.value)
                    except _Unknown as error:
                        self.values[e.bind] = _Opaque(e.bind, str(error))
            elif isinstance(e, effect_records.FieldSet) and e.variable in self.structs:
                members = self.structs[e.variable]
                if e.value == "__srbl_havoc":
                    members[e.member] = _Opaque(e.member, "havocked by a mutating call")
                    continue
                key = _key(e.value)
                if key is not None and key.split(".")[0] in self.inputs:
                    self.keys.setdefault(e.variable, {})[e.member] = key
                try:
                    members[e.member] = _copy(self.expression(e.value), f"{e.variable}.{e.member}")
                except _Unknown as error:
                    members[e.member] = _Opaque(e.member, str(error))
            elif isinstance(e, effect_records.Set) and e.address is not None:
                writes.append(e)
        return writes

    def resolve_key(self, text):
        """A write key such as `cache.hub_asset`, traced back to an argument member path."""
        key = _key(text)
        parts = (key or "").split(".")
        if len(parts) == 2 and parts[0] in self.keys and parts[1] in self.keys[parts[0]]:
            return self.keys[parts[0]][parts[1]]
        return key


class _Members(dict):
    """Members of an entry read from storage: each defaults to its own prior value."""

    def __init__(self, field):
        super().__init__()
        self.field = field

    def get(self, member, default=None):
        return super().get(member, _linear(("pre", member), flow=[("read", f"{self.field}.{member}")]))


class _Cut(dict):
    """Members of an opaque value: every member carries the cut's reason."""

    def __init__(self, reason):
        super().__init__()
        self.reason = reason

    def get(self, member, default=None):
        return _Opaque(member, self.reason)


def _Opaque(name, reason):
    return dict(base=None, terms=[], opaque=reason)


def goals(row, fields):
    """(predicate, description) per reconciled member, and the reasons for members without one."""
    reasons = []
    evaluator = _Evaluator(row)
    writes = evaluator.run(effect_records.of(row))
    by_field = {}
    for write in writes:
        by_field.setdefault(write.field, []).append(write)
    for field, sites in by_field.items():
        info = fields.get(field, {})
        if not storage_effects._struct(info.get("type") or ""):
            # Scalar keyed slots are drafted by state_candidates; only struct entries are ours.
            continue
        if len(sites) != 1:
            reasons.append(f"{field}: {len(sites)} writes in one call")
            continue
        write, = sites
        value = write.value
        if value not in evaluator.structs:
            reasons.append(f"{field}: written value `{value}` is not a tracked struct")
            continue
        key = evaluator.resolve_key(write.address)
        reads = [(v, origin) for v, origin in evaluator.origin.items() if origin[0] == field]
        if not reads or any(origin[1] != key for _, origin in reads):
            reasons.append(f"{field}: written key `{key}` is not the key it was read at")
            continue
        for member, linear in sorted(evaluator.structs[value].items()):
            if linear.get("opaque"):
                reasons.append(f"{field}.{member}: {linear['opaque']}")
                continue
            if linear["base"] != ("pre", member):
                reasons.append(f"{field}.{member}: not derived from its prior value")
                continue
            if not linear["terms"]:
                continue
            terms = [dict(sign=c, amount=n) if n != 1 else dict(constant=c) for c, n in linear["terms"]]
            scope = dict(kind="keyed_member", storage=info.get("storage"), field=info.get("key"),
                         entry_type=info.get("type"), member=member, key=key)
            relation = dict(forall="call", arithmetic="Int",
                            eq=[{"member": "post"}, {"add": [{"member": "pre"}, {"sum": terms}]}])
            changes = " ".join(f"{'+' if t['sign'] > 0 else '−'} {t['amount']}" if "amount" in t else
                               f"{'+' if t['constant'] > 0 else '−'} {abs(t['constant'])}" for t in terms)
            flow = [dict(op=op, label=label) for op, label in linear["flow"]]
            predicate = dict(operation="keyed_member_reconciliation", domain="success", collection=scope,
                             observations=dict(read=key, write=key, flow=flow), relation=relation)
            yield predicate, (f"Reconcile {info.get('key')}[{key}].{member}: its stored value changes by "
                              f"{changes} in one successful call.")
    goals.reasons = reasons


ASSUMPTIONS = [
    "The member flow is the extracted straight-line effects of one successful call: copies, struct "
    "literals and checked additions or subtractions; overflow aborts the call.",
    "Computed scalars are free integers; the claim holds for every value they take.",
    "Members a non-inlined call may assign are havocked and get no draft; the reconciled member is not "
    "among them.",
]


def lean(predicate):
    """A Lean program replaying the member flow, and its claim post = pre + Σ ± delta."""
    terms = predicate["relation"]["eq"][1]["add"][1]["sum"]
    names = list(dict.fromkeys(t["amount"] for t in terms if "amount" in t))
    ident = {n: "v_" + re.sub(r"\W", "_", n) for n in names}
    lines, current, k = [], "pre", 0
    for step in predicate["observations"]["flow"]:
        k += 1
        if step["op"] in ("read", "copy"):
            lines.append(f"  let c{k} := {current}  -- {step['op']} {step['label']}")
        elif step["op"] == "const":
            lines.append(f"  let c{k} := {current} + ({step['label']} : Int)")
        else:
            sym = "+" if step["op"] == "add" else "-"
            lines.append(f"  let c{k} := {current} {sym} {ident[step['label']]}")
        current = f"c{k}"
    params = " ".join(f"({ident[n]} : Int)" for n in names)
    program = f"def step (pre : Int) {params} : Int :=\n" + "\n".join(lines) + f"\n  {current}"
    total = " + ".join(f"({'-' if t['sign'] < 0 else ''}{ident[t['amount']]})" if "amount" in t else
                       f"({t['constant']} : Int)" for t in terms) or "0"
    args = " ".join(ident[n] for n in names)
    claim = f"∀ (pre : Int) {params}, step pre {args} = pre + ({total})"
    return program, claim


def discharge(rows, out, library):
    """Settle each keyed-member draft by a Lean check of its extracted member flow."""
    from .evidence import fingerprint
    from .execution import CheckError, write_json
    from .map_drafts import _check
    import subprocess
    drafts = [r for r in rows if r.get("status") == "open"
              and (r.get("predicate") or {}).get("operation") == "keyed_member_reconciliation"]
    for i, row in enumerate(drafts):
        try:
            program, statement = lean(row["predicate"])
            header = f"import SorobanLean.ProofAudit\n\nnamespace Keyed{i}\n\n{program}\n\n"
            signature = header + f"def claim : Prop := {statement}\n\nend Keyed{i}\n"
            body = header + f"theorem claim : {statement} := by\n  intros\n  simp only [step]\n  all_goals omega\n\nend Keyed{i}\n"
            directory = out / "keyed-drafts" / f"draft-{i}"
            theorem = f"Keyed{i}.claim"
            statement_sha256, proof_sha256 = _check(directory, library, theorem, body, signature)
        except (CheckError, OSError, subprocess.TimeoutExpired) as error:
            row["diagnostics"] = list(dict.fromkeys(row.get("diagnostics", []) + [f"keyed draft: {error}"]))
            row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
            continue
        proposal = row["sha256"]
        row["assumptions"] = list(dict.fromkeys(row["assumptions"] + ASSUMPTIONS))
        report = dict(format="srbl-keyed-draft-v1", draft=row["id"], predicate_sha256=fingerprint(row["predicate"]),
                      verdict="checked", theorem=theorem, statement_sha256=statement_sha256,
                      proof_sha256=proof_sha256, assumptions=row["assumptions"])
        report["sha256"] = fingerprint(report)
        write_json(directory / "report.json", report)
        row.update(status="ungrounded_shadow_blocked", proof="ungrounded_shadow_blocked", replay="shadow_only",
                   proposal_sha256=proposal, model_report=str((directory / "report.json").relative_to(out)),
                   receipt=report["sha256"], theorem_types={theorem: statement_sha256})
        row["diagnostics"] = list(dict.fromkeys(row.get("diagnostics", []) + [
            "keyed draft: standalone Int -> Int shadow model checked without Funs.lean binding "
            "(awaiting draft_bridge over Funs.lean)"]))
        row["sha256"] = fingerprint({k: v for k, v in row.items() if k != "sha256"})
