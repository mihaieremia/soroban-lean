"""Contract-wide invariant DSL. A projection is a required observation, never a storage binding."""
from pathlib import Path
import re

from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .lean import statement_hashes, theorem_commands
from .manifest import shape, string_list


def _identifier(name):
    require(isinstance(name, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]{0,127}", name),
            "expected a simple field, binder or invariant name")
    return name


_COMPARISONS = {"eq": "=", "ne": "≠", "le": "≤", "lt": "<", "gt": ">", "ge": "≥"}
_ARITH = {"add": "+", "sub": "-", "mul": "*"}
_LOGIC = {"and": "∧", "or": "∨", "implies": "→"}


class _Projection:
    def __init__(self):
        self.groups = {k: {} for k in ("records", "maps", "vectors")}
        self.names = {k: set() for k in ("scalars", "external", "arguments", "authorization")}
        self.kinds = {}
        self.context = set()
        self.state_only = True
        self.nodes = 0

    def _slot(self, name, kind):
        name = _identifier(name)
        require(self.kinds.setdefault(name, kind) == kind, f"incompatible projections of storage {name}")
        if kind == "scalars":
            self.names[kind].add(name)
        else:
            self.groups[kind].setdefault(name, set())
        return name

    def _field(self, kind, slot, name):
        name = _identifier(name)
        self.groups[kind][slot].add(name)
        return "f_" + name

    def projections(self):
        return {**{k: sorted(v) for k, v in self.names.items()},
                **{k: {n: sorted(fs) for n, fs in sorted(v.items())} for k, v in self.groups.items()},
                "context": sorted(self.context)}

    def expr(self, node, expected="prop", *, state="t", scope=None, depth=0, success=False):
        self.nodes += 1
        require(depth <= 64 and self.nodes <= 1024, "invariant expression exceeds compiler limits")
        scope = scope or {}

        def child(value, kind="int", **options):
            return self.expr(value, kind, state=options.get("state", state), scope=options.get("scope", scope),
                             depth=depth + 1, success=options.get("success", success))

        def typed(term, kind="int"):
            require(kind == expected, f"expected {expected}, got {kind} in invariant expression")
            return term

        if type(node) is int:
            return typed(f"({node} : Int)")
        if type(node) is bool:
            return typed("True" if node else "False", "prop")
        require(isinstance(node, dict) and len(node) == 1, "expected one invariant operator")
        op, v = next(iter(node.items()))
        if op in _COMPARISONS or op in _ARITH or op in _LOGIC:
            require(isinstance(v, list) and (len(v) >= 2 if op in ("and", "or") else len(v) == 2),
                    f"invalid operands for {op}")
            sym = (_COMPARISONS | _ARITH | _LOGIC)[op]
            parts = [child(item, "prop" if op in _LOGIC else "int",
                           success=success or (i == 1 and op == "implies" and v[0] == {"outcome": "success"}))
                     for i, item in enumerate(v)]
            return typed("(" + f" {sym} ".join(parts) + ")", "int" if op in _ARITH else "prop")
        if op == "not":
            return typed(f"(¬ {child(v, 'prop')})", "prop")
        if op in ("old", "new"):
            self.state_only = False
            require(isinstance(v, (str, dict)), f"expected storage projection for {op}")
            return child({"storage": v} if isinstance(v, str) else v, expected,
                         state="s" if op == "old" else "t")
        if op == "storage":
            return typed(f"{state}.slot_{self._slot(v, 'scalars')}")
        if op == "field":
            shape(v, ("storage", "field"), "stored field")
            name = self._slot(v["storage"], "records")
            return typed(f"{state}.slot_{name}.{self._field('records', name, v['field'])}")
        if op == "external":
            self.names["external"].add(_identifier(v))
            return typed(f"{state}.external_{v}")
        if op in ("arg", "result", "authorized", "ledger_time", "outcome"):
            self.state_only = False
            self.context.add(op)
            if op in ("arg", "authorized"):
                self.names["arguments" if op == "arg" else "authorization"].add(_identifier(v))
                if op == "authorized":
                    return typed(f"(ctx.auth_{v} = true)", "prop")
                return typed(f"ctx.arg_{v}")
            if op == "outcome":
                require(v in ("success", "failure"), "invalid transaction outcome")
                return typed(f"(ctx.success = {'true' if v == 'success' else 'false'})", "prop")
            require(v is True, f"expected true for {op}")
            if op == "result":
                require(success, "result requires an implication guarded by successful outcome")
            return typed("ctx.result" if op == "result" else "(ctx.ledgerTime : Int)")
        if op in ("row", "key"):
            if op == "row":
                shape(v, ("var", "field"), "row")
            var = _identifier(v["var"] if op == "row" else v)
            require(var in scope, f"unbound variable {var}")
            kind, slot, bound = scope[var]
            if op == "key":
                require(kind == "maps", "only maps have keys")
                return typed(f"{bound}.1")
            suffix = ".2" if kind == "maps" else ""
            return typed(f"{bound}{suffix}.{self._field(kind, slot, v['field'])}")
        if op in ("sum", "count", "lookup", "at", "contains", "forall", "exists"):
            require(isinstance(v, dict) and v.get("kind", "map") in ("map", "vector"),
                    f"expected a map or vector for {op}")
            fields = {"sum": ["field"], "count": [], "lookup": ["key", "field", "default"],
                      "at": ["index", "field", "default"], "contains": ["key"],
                      "forall": ["as", "where"], "exists": ["as", "where"]}[op]
            shape(v, ["collection", *fields, *(["kind"] if "kind" in v else [])], op)
            kind = "vectors" if v.get("kind", "vector" if op == "at" else "map") == "vector" else "maps"
            slot = self._slot(v["collection"], kind)
            seq = f"{state}.slot_{slot}"
            if op == "count":
                return typed(f"({seq}.length : Int)")
            if op in ("forall", "exists"):
                var = _identifier(v["as"])
                require(var not in scope, "quantifier shadows an existing binder")
                arg = f"row{len(scope)}"
                pred = child(v["where"], "prop", scope={**scope, var: (kind, slot, arg)})
                q = "∀" if op == "forall" else "∃"
                return typed(f"({q} {arg} ∈ {seq}, {pred})", "prop")
            if op == "contains":
                require(kind == "maps", "contains requires a map")
                return typed(f"({child(v['key'])} ∈ {seq}.map Prod.fst)", "prop")
            field = self._field(kind, slot, v["field"])
            if op == "sum":
                suffix = ".2" if kind == "maps" else ""
                return typed(f"({seq}.map (fun r => r{suffix}.{field})).sum")
            default = child(v["default"])
            if op == "lookup":
                require(kind == "maps", "lookup requires a map")
                key = child(v["key"])
                return typed(f"(({seq}.find? (fun p => p.1 == {key})).map (fun p => p.2.{field}) |>.getD {default})")
            require(kind == "vectors", "at requires a vector")
            index = child(v["index"])
            return typed(f"(if {index} < 0 then {default} else "
                         f"({seq}[{index}.toNat]?.map (fun p => p.{field})).getD {default})")
        require(False, f"unsupported invariant operator {op}")

    def prelude(self, term, accounting):
        lines = ["import SorobanLean.ProofAudit"]
        if accounting:
            lines.append("import SorobanLean.SDK.MapOperations")
        lines.extend(["", "namespace SrblInvariant", ""])
        fields = []
        for kind, slots in self.groups.items():
            for slot, members in sorted(slots.items()):
                lines.append(f"structure Entry_{slot} where")
                lines.extend(f"  f_{member} : Int" for member in sorted(members))
                lines.append("")
                ty = {"records": f"Entry_{slot}", "maps": f"List (Int × Entry_{slot})",
                      "vectors": f"List Entry_{slot}"}[kind]
                fields.append(f"  slot_{slot} : {ty}")
        lines.extend(["structure State where", *fields])
        lines.extend(f"  slot_{n} : Int" for n in sorted(self.names["scalars"]))
        lines.extend(f"  external_{n} : Int" for n in sorted(self.names["external"]))
        lines.extend(["", "structure Context where", "  success : Bool"])
        if "result" in self.context:
            lines.append("  result : Int")
        if "ledger_time" in self.context:
            lines.append("  ledgerTime : Nat")
        lines.extend(f"  arg_{n} : Int" for n in sorted(self.names["arguments"]))
        lines.extend(f"  auth_{n} : Bool" for n in sorted(self.names["authorization"]))
        valid = " ∧ ".join(f"(s.slot_{slot}.map Prod.fst).Nodup" for slot in sorted(self.groups["maps"]))
        lines.extend(["", f"def validProjection (s : State) : Prop := {valid or 'True'}", ""])
        header = "invariant (t : State)" if self.state_only else "relation (s t : State) (ctx : Context)"
        lines.extend([f"def {header} : Prop :=", "  " + term, ""])
        return "\n".join(lines)


def _accounting(expr):
    """Specialize the supplied conservation equation to total replacement over a finite map."""
    if "eq" not in expr:
        return "", []
    total, rows = expr["eq"]
    if not (isinstance(total, dict) and "storage" in total and isinstance(rows, dict)
            and "sum" in rows and rows["sum"].get("kind", "map") == "map"):
        return "", []
    table, field = rows["sum"]["collection"], rows["sum"]["field"]
    supply = total["storage"]
    return f"""
abbrev Book := List (Int × Entry_{table})

def mass (book : Book) : Int := (book.map (fun p => p.2.f_{field})).sum

section SDK
open SorobanLean.Host SorobanLean.SDK.StorageCodecs

variable {{κ α : Type}} (key : ValCodec κ) (value : ValCodec α)
  (address : κ → Int) (record : α → Entry_{table})

def projectRows (xs : List (κ × α)) : Book :=
  xs.map (fun p => (address p.1, record p.2))

def addRow (acc : Int) (p : κ × α) : Int := acc + (record p.2).f_{field}

theorem projected_fold (xs : List (κ × α)) (start : Int) :
    xs.foldl (addRow record) start = start + mass (projectRows address record xs) := by
  induction xs generalizing start with
  | nil => simp [projectRows, mass]
  | cons p tail ih =>
    rw [List.foldl_cons, ih]
    simp [projectRows, mass, addRow, Int.add_assoc]

theorem sdk_conservation_iff (s : State) (raw : CollectionAbi.Entries)
    (xs : OrderedMap key α)
    (decoded : (ValCodec.sdkMap key value).decode (.map raw) = .ok xs)
    (rows : s.slot_{table} = projectRows address record xs.val) :
    invariant s ↔ SorobanLean.SDK.Map.foldEntries key value (addRow record) raw 0 =
      .ok s.slot_{supply} := by
  rw [SorobanLean.SDK.Map.foldEntries_decoded key value _ _ decoded,
    projected_fold address record, Int.zero_add, ← rows]
  change s.slot_{supply} = mass s.slot_{table} ↔ _
  simp [eq_comm]

open SorobanLean.SDK

def projectedAmount (raw : RuntimeVal) : Int :=
  match value.decode raw with
  | .ok row => (record row).f_{field}
  | .error _ => 0

def representsBook (s : State) (raw : CollectionAbi.Entries) : Prop :=
  ∃ xs : OrderedMap key α, (ValCodec.sdkMap key value).decode (.map raw) = .ok xs ∧
    s.slot_{table} = projectRows address record xs.val

theorem sdk_sum_iff {{s : State}} {{raw : CollectionAbi.Entries}}
    (rep : representsBook key value address record s raw) :
    invariant s ↔ s.slot_{supply} = Map.sumBy (projectedAmount value record) raw := by
  obtain ⟨xs, decoded, rows⟩ := rep
  rw [← RuntimeVal.map.inj (OrderedMap.canonical key value decoded)]
  simp [invariant, rows, Map.sumBy, projectedAmount, projectRows, OrderedMap.entries,
    List.map_map, Function.comp_def, value.roundtrip]

variable {{s t : State}} {{before after : CollectionAbi.Entries}} {{k : RuntimeVal}}

theorem sdk_set_conservation (row : α)
    (pre : representsBook key value address record s before)
    (post : representsBook key value address record t after)
    (written : Map.set (CollectionAbi.cmp (ε := Empty)) before k (value.encode row) = .ok after)
    (h : invariant s) :
    ∃ old, Map.get (CollectionAbi.cmp (ε := Empty)) (Except.ok (ε := Unit)) before k = .ok old ∧
      (invariant t ↔ t.slot_{supply} - s.slot_{supply} =
        (record row).f_{field} - (old.map (projectedAmount value record)).getD 0) := by
  obtain ⟨old, read, delta⟩ := Map.sumBy_set (projectedAmount value record) written
  refine ⟨old, read, ?_⟩
  rw [sdk_sum_iff key value address record post, delta, ← (sdk_sum_iff key value address record pre).mp h,
    show projectedAmount value record (value.encode row) = (record row).f_{field}
      by simp [projectedAmount, value.roundtrip]]
  omega

theorem sdk_remove_conservation {{flag : Option Unit}}
    (pre : representsBook key value address record s before)
    (post : representsBook key value address record t after)
    (removed : Map.remove (CollectionAbi.cmp (ε := Empty)) before k = .ok (flag, after))
    (h : invariant s) :
    ∃ old, Map.get (CollectionAbi.cmp (ε := Empty)) (Except.ok (ε := Unit)) before k = .ok old ∧
      flag.isSome = old.isSome ∧ (invariant t ↔ s.slot_{supply} - t.slot_{supply} =
        (old.map (projectedAmount value record)).getD 0) := by
  obtain ⟨old, read, flagOk, delta⟩ := Map.sumBy_remove (projectedAmount value record) removed
  refine ⟨old, read, flagOk, ?_⟩
  rw [sdk_sum_iff key value address record post, delta, ← (sdk_sum_iff key value address record pre).mp h]
  omega

end SDK

def previous (book : Book) (k : Int) : Int := mass (book.filter fun p => p.1 == k)

def otherRows (book : Book) (k : Int) : Book := book.filter fun p => p.1 != k

theorem partition_mass (book : Book) (k : Int) :
    previous book k + mass (otherRows book k) = mass book := by
  induction book with
  | nil => rfl
  | cons p tail ih =>
    unfold previous otherRows mass at *
    by_cases h : p.1 = k <;> simp [h] <;> omega

def replaceRow (s : State) (k : Int) (row : Entry_{table}) (delta : Int) : State :=
  {{ slot_{table} := (k, row) :: otherRows s.slot_{table} k,
    slot_{supply} := s.slot_{supply} + delta }}

theorem conservation_iff (s : State) (k : Int) (row : Entry_{table}) (delta : Int)
    (h : invariant s) :
    invariant (replaceRow s k row delta) ↔ delta = row.f_{field} - previous s.slot_{table} k := by
  have split := partition_mass s.slot_{table} k
  change s.slot_{supply} = mass s.slot_{table} at h
  change s.slot_{supply} + delta = mass ((k, row) :: otherRows s.slot_{table} k) ↔ _
  rw [show mass ((k, row) :: otherRows s.slot_{table} k) =
        row.f_{field} + mass (otherRows s.slot_{table} k) by simp [mass]]
  omega

def emptyBook : State := {{ slot_{table} := [], slot_{supply} := 0 }}

theorem empty_conserves : invariant emptyBook ∧ validProjection emptyBook := by
  simp [invariant, emptyBook, validProjection]

theorem replace_valid (s : State) (k : Int) (row : Entry_{table}) (delta : Int)
    (h : validProjection s) : validProjection (replaceRow s k row delta) := by
  unfold validProjection at *
  simp only [replaceRow, otherRows, List.map_cons, List.nodup_cons]
  constructor
  · intro mem
    obtain ⟨p, inRows, eq⟩ := List.mem_map.mp mem
    have ne : p.1 ≠ k := by simpa using (List.mem_filter.mp inRows).2
    exact ne eq
  · exact h.sublist (List.filter_sublist.map _)

def applyEdit (s : State) (edit : Option (Int × Entry_{table})) : State :=
  match edit with
  | none => s
  | some (k, row) => replaceRow s k row (row.f_{field} - previous s.slot_{table} k)

theorem conservation_history (edits : List (Option (Int × Entry_{table}))) (s : State)
    (h : invariant s ∧ validProjection s) :
    invariant (edits.foldl applyEdit s) ∧ validProjection (edits.foldl applyEdit s) := by
  induction edits generalizing s with
  | nil => exact h
  | cons edit tail ih =>
    apply ih
    cases edit with
    | none => exact h
    | some e => exact ⟨(conservation_iff s e.1 e.2 _ h.1).mpr rfl, replace_valid s e.1 e.2 _ h.2⟩
""", ["SrblInvariant." + name for name in
      ("projected_fold", "sdk_conservation_iff", "sdk_sum_iff", "sdk_set_conservation",
       "sdk_remove_conservation", "partition_mass", "conservation_iff",
       "empty_conserves", "replace_valid", "conservation_history")]


def _obligations(inventory, state_only, bindings):
    from .invariant_induction import endpoint_id
    rows = [dict(kind=kind, status="open") for kind in
            ("inhabited", "representation", "initialization", "storage_validity", "history")]
    for endpoint in inventory:
        binding = bindings.get("endpoints", {}).get(endpoint, {}) if bindings else {}
        for kind in ("simulation", "success", "failure", "rollback", "frame", "reachability"):
            row = dict(endpoint=endpoint, kind=kind, status="open")
            if kind in ("success", "failure", "frame"):
                row["conditional_theorem"] = "SrblInvariant." + kind + "_" + endpoint_id(endpoint)
            if kind == "reachability":
                row["conditional_theorem"] = "SrblInvariant.coverage"
            if kind == "simulation":
                row.update(storage_binding=binding.get("status", "open"), operations=binding.get("operations", []),
                           assumptions=binding.get("assumptions", []),
                           diagnostics=binding.get("diagnostics", []),
                           storage_subject=binding.get("subject"), operation_binding=binding.get("binding"),
                           dependency_graph_sha256=fingerprint(binding["dependency_graph"])
                           if "dependency_graph" in binding else None)
            if kind == "failure":
                row["requires_relation_on_failure"] = not state_only
            rows.append(row)
    return rows


def compile_contract(spec: dict, endpoints: list[str], *, bindings=None, scan=None) -> dict:
    """Compile against the complete independent ABI inventory. No endpoint can be excluded."""
    from .invariant_induction import induction
    from .theorem_registry import dependency_commands
    shape(spec, ("name", "kind", "scope", "expression", "preserve"), "contract invariant")
    name = _identifier(spec["name"])
    require(spec["kind"] == "invariant" and spec["scope"] == "contract", "expected a contract invariant")
    require(string_list(endpoints) and endpoints and len(set(endpoints)) == len(endpoints),
            "expected unique nonempty endpoint inventory")
    inventory = sorted(endpoints)
    preserve = spec["preserve"]
    shape(preserve, ("endpoints", "on_success", "on_failure"), "invariant coverage")
    selected = preserve["endpoints"]
    require(selected == "*" or (string_list(selected) and sorted(selected) == inventory),
            "contract invariant must cover every endpoint exactly once")
    require(preserve["on_success"] is True and preserve["on_failure"] is True,
            "contract invariant must cover both success and failure")
    compiler = _Projection()
    expr = spec["expression"]
    require(isinstance(expr, dict), "expected a predicate expression")
    term = compiler.expr(expr)
    require(compiler.kinds or compiler.names["external"] or compiler.context, "invariant references no observations")
    proof, names = induction(inventory, state_only=compiler.state_only)
    extra, concrete = _accounting(expr)
    names = concrete + names
    base = compiler.prelude(term, bool(extra)) + extra + proof + "\nend SrblInvariant\n"
    composition = dict(status="open", correspondence="open", theorems=[], assumptions=[])
    if concrete and scan is not None:
        from .supply_binding import compose
        try:
            prefix, bridge, composition = compose(spec, scan, bindings, inventory)
        except (CheckError, KeyError, ValueError, TypeError, OSError, IndexError) as err:
            composition["diagnostics"] = [str(err)]
        else:
            imports, decls = base.split("namespace SrblInvariant\n", 1)
            base = imports + prefix + "\nnamespace SrblInvariant\n" + decls + bridge
            names = names + composition["theorems"]
    paths = None
    if scan is not None:
        from .invariant_paths import compile_paths
        paths = compile_paths(inventory, state_only=compiler.state_only, bindings=bindings, scan=scan)
        base += paths["lean"]
        names += paths["theorems"]
    source = (base + theorem_commands(names, True) + dependency_commands(names) + "\n#assert_module_standard_axioms\n")
    assumptions = [
        "Initial raw states exist, decode successfully, and establish storage validity and the initial policy.",
        "The raw execution relation includes every real invocation with faithful outcome, inputs and observations.",
        "Integer observations use exact mathematical values. Map keys have an injective integer encoding.",
        "Storage decoding, external observations, and each successful projected update agree with execution.",
        "Each successful update preserves validity and satisfies the compiled predicate.",
        "Failed transactions restore the decoded committed state.",
        "Every invocation respects its raw frame and exact additive CPU and memory charges.",
        "Coverage additionally requires an initialized execution trace containing a call to each endpoint.",
    ]
    if concrete:
        assumptions.extend([
            "SDK map lemmas require successful canonical decoding, faithful row projections and successful operations.",
            "The replacement history uses exact integer deltas and treats rejected edits as a no-op on the book.",
        ])
    assumptions.extend(composition["assumptions"])
    if not compiler.state_only:
        assumptions.append("Every failure satisfies the transition predicate on the restored projection.")
    result = dict(format="srbl-contract-invariant-v1", name=name, status="open", model_status="unchecked",
                  source_correspondence="open", sdk_correspondence="open", host_correspondence="open",
                  inventory=inventory, storage_composition=composition,
                  scope="state" if compiler.state_only else "transition", spec_sha256=fingerprint(spec),
                  projections=compiler.projections(), assumptions=assumptions,
                  obligations=_obligations(inventory, compiler.state_only, bindings),
                  lean=source, theorems=names, model_lemmas=concrete)
    if paths is not None:
        assumptions.extend(paths["assumptions"])
        result["obligations"].extend(paths["obligations"])
        result["path_inventory_sha256"] = fingerprint(paths["obligations"])
    if bindings is not None:
        result["storage_bindings_sha256"] = fingerprint(bindings)
        for endpoint in inventory:
            for premise in bindings.get("endpoints", {}).get(endpoint, {}).get("assumptions", []):
                if premise not in assumptions:
                    assumptions.append(premise)
    return result


def check_contract(spec: dict, endpoints: list[str], out: Path, root: Path, *, bindings=None, scan=None) -> dict:
    """Regenerate and recheck in distinct Lean processes. Keep source obligations open."""
    from .theorem_registry import _audited
    report = compile_contract(spec, endpoints, bindings=bindings, scan=scan)
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=False)
    source, log = out / "Invariant.lean", out / "Invariant.log"
    source.write_text(report.pop("lean"))
    report["proof_sha256"] = digest(source)
    write_json(out / "invariant.json", report)
    modules = [line.split()[1] for line in source.read_text().splitlines() if line.startswith("import ")]
    run(["lake", "build", *modules], root, out / "build.log", timeout=600)
    inputs = ["lean-toolchain", *(m.replace(".", "/") + ".lean" for m in modules)]
    pins = {path: digest(Path(root) / path) for path in inputs}
    run(["lake", "env", "lean", "--root", out, source], root, log, timeout=300)
    require(digest(source) == report["proof_sha256"], "generated invariant changed during checking")
    statements = statement_hashes(log, report["theorems"])
    regenerated = compile_contract(spec, endpoints, bindings=bindings, scan=scan)
    again = out / "replay"
    again.mkdir()
    second, replay_log = again / source.name, again / log.name
    second.write_text(regenerated.pop("lean"))
    require(regenerated == {k: v for k, v in report.items() if k != "proof_sha256"}
            and digest(second) == report["proof_sha256"], "invariant or inventory changed during regeneration")
    run(["lake", "env", "lean", "--root", again, second], root, replay_log, timeout=300)
    _, evidence, graph = _audited(source, second, log, replay_log, statements)
    require(digest(second) == report["proof_sha256"], "invariant changed during replay")
    require(all(digest(Path(root) / p) == pin for p, pin in pins.items()), "invariant library changed during replay")
    report.update(statements=statements, model_status="checked_under_assumptions", direct_imports=pins,
                  model_replay=dict(status="passed", independent_process=True, shared_library_objects=True,
                                    **evidence),
                  dependencies=graph)
    # A theorem that mentions `invariant` by name can retain its elaborated type
    # after a predicate change. Bind the definition bytes as well as that type.
    subject = fingerprint(dict(spec=report["spec_sha256"], inventory=report["inventory"],
                               source=report["proof_sha256"], imports=pins, assumptions=report["assumptions"],
                               bindings=report.get("storage_bindings_sha256")))
    if "path_inventory_sha256" in report:
        subject = fingerprint(dict(model=subject, paths=report["path_inventory_sha256"]))
    report["model_subject_sha256"] = subject
    composition = report["storage_composition"]
    if composition["status"] == "generated":
        composition.update(status="checked_under_model", replay="passed", level="L2")
    report["theorem_assurance"] = {
        name: dict(level="L2", scope="storage_composition" if name in composition["theorems"] else
                   "accounting_model" if name in report["model_lemmas"] else "conditional_induction",
                   replay="passed", source_correspondence="open", sdk_correspondence="open",
                   host_correspondence="open",
                   sha256=fingerprint(dict(subject=subject, name=name, statement=statement, dependencies=graph[name])))
        for name, statement in statements.items()
    }
    write_json(out / "invariant.json", report)
    return report
