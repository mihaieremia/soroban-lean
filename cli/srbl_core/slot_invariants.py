"""Generate inductive proofs of linear relations between typed storage slots."""
from pathlib import Path

from . import slot_model, storage_effects
from .demo import new_run, offline
from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .lean import signature_hashes, statement_hashes, theorem_commands
from .manifest import shape, string, string_list
from .pipeline import read

FORMAT = "srbl-slots-v1"
LOGIC = {"and": "∧", "or": "∨", "implies": "→"}
COMPARISONS = {"le": "≤", "lt": "<", "eq": "=", "ne": "≠", "ge": "≥", "gt": ">"}


def _term(expr, fields, used):
    if type(expr) is int and expr >= 0:
        return str(expr)
    require(isinstance(expr, dict) and len(expr) == 1, "expected storage field or nonnegative integer")
    op, value = next(iter(expr.items()))
    if op == "storage":
        require(string(value) and value in fields, f"unknown field {value}")
        used.add(value)
        return "s.f_" + value
    require(op in ("add", "scale") and isinstance(value, list) and len(value) == 2,
            "expected add or scale of two operands")
    require(op == "add" or (type(value[0]) is int and value[0] > 0), "scale needs a positive constant")
    a, b = [_term(e, fields, used) for e in value]
    return f"({a} {'+' if op == 'add' else '*'} {b})"


def predicate(expr, fields):
    require(isinstance(expr, dict) and len(expr) == 1, "expected one predicate operator")
    op, pair = next(iter(expr.items()))
    require(isinstance(pair, list) and len(pair) == 2, "predicate operator needs two operands")
    if op in LOGIC:
        a, b = [predicate(e, fields) for e in pair]
        return f"({a} {LOGIC[op]} {b})"
    require(op in COMPARISONS, f"unsupported comparison {op}")
    used = set()
    a, b = [_term(e, fields, used) for e in pair]
    require(used and a != b, "need a nonconstant comparison of distinct expressions")
    return f"({a} {COMPARISONS[op]} {b})"


def _result_terms(method, fields, selectors):
    """Check user-selected observations without reading the implementation expressions."""
    types = storage_effects.result_types(method["output"])
    require(types and isinstance(selectors, list) and len(selectors) == len(types),
            "return assertion must match the result arity")
    terms = []
    for ty, selector in zip(types, selectors):
        require(isinstance(selector, dict) and len(selector) == 1, "expected one typed return selector")
        origin, key = next(iter(selector.items()))
        require(string(key), "expected a return selector name")
        if origin == "argument":
            require(method["inputs"].get(key) == ty, "unknown or mistyped return argument")
            terms.append("x_" + key)
        else:
            require(origin in ("pre", "post") and key in fields and fields[key]["type"] == ty,
                    "unknown or mistyped return field")
            terms.append(("s" if origin == "pre" else "t") + ".f_" + key)
    return "(" + ", ".join(terms) + ")"


def check_effects(doc, effects):
    keys = ("format", "id", "state", "predicate", "initializers", "transitions")
    shape(doc, (*keys, "returns") if isinstance(doc, dict) and "returns" in doc else keys, "slot invariant")
    require(doc["format"] == FORMAT and string(doc["id"]), "expected a named slot invariant")
    fields = effects["fields"]
    require(effects["status"] == "supported" and fields and doc["state"] == {
        k: dict(storage=v["storage"], type=v["type"]) for k, v in fields.items()
    }, "slot fields, types or durability differ")
    init, steps = doc["initializers"], doc["transitions"]
    require(string_list(init) and init and string_list(steps) and steps and
            len(set(init + steps)) == len(init + steps) and set(init + steps) == effects["endpoints"].keys(),
            "partition all endpoints into initializers and transitions")
    for name in init:
        method = effects["endpoints"][name]
        require(not method["reads"] and set(method["writes"]) == fields.keys(),
                f"{name}: initializer must establish all fields without reading storage")
    if "returns" in doc:
        assertions = doc["returns"]
        require(isinstance(assertions, dict) and assertions and assertions.keys() <= effects["endpoints"].keys(),
                "expected return assertions for known endpoints")
        for name, selectors in assertions.items():
            _result_terms(effects["endpoints"][name], fields, selectors)
    predicate(doc["predicate"], fields)


def compile_invariant(doc, effects, refute=None):
    check_effects(doc, effects)
    model = slot_model.generate(effects)
    formula = predicate(doc["predicate"], effects["fields"])
    shared = [model, "namespace SlotModel", f"def Policy (s : State) : Prop := {formula}",
              "inductive Reachable : State → Prop where"]
    proofs, signatures, cases, names = [], [], [], []
    requests, dispatch, preservation = [], [], []

    def emit(name, claim, body):
        names.append("SlotModel." + name)
        signatures.append(f"def {name} : Prop := {claim}")
        proofs.append(f"theorem {name} : {claim} := by\n{body}")

    for name in sorted(effects["endpoints"]):
        initial = name in doc["initializers"]
        args = ["x_" + p for p in effects["endpoints"][name]["inputs"]]
        binders = " ".join(["(s : State)", *[f"({a} : {slot_model.domain(effects['fields'])})" for a in args], "(t : State)"])
        params = " ".join(["s", *args, "t"])
        call = " ".join(["step_" + name, "s", *args])
        eq = f"{call} = some t"
        label = ("start_" if initial else "next_") + name
        shared.append(f"  | {label} {binders} : " + ("" if initial else "Reachable s → ") +
                      f"{eq} → Reachable t")
        claim = f"∀ {binders}, " + ("" if initial else "Policy s → ") + f"{eq} → Policy t"
        intro = params + (" h" if initial else " before h")
        emit(label, claim, f"""  intro {intro}
  unfold step_{name} at h
  split at h
  · cases h
    simp only [Policy] at * <;> omega
  · contradiction""")
        # Histories begin after initialization. Failed transitions retain
        # the previous committed state and execution continues.
        if not initial:
            number = slot_model.domain(effects["fields"])
            variant = f"call_{name}"
            requests.append(f"  | {variant}" + "".join(f" ({a} : {number})" for a in args))
            pattern = " ".join([variant, *args])
            dispatch.append(f"  | .{pattern} => ({call}).getD s")
            preservation.append(f"""  | {pattern} =>
    cases h : {call} with
    | none => simpa [attempt, h] using before
    | some t => simpa [attempt, h] using {label} {" ".join(["s", *args])} t before h""")
        if name in doc.get("returns", {}):
            selectors = doc["returns"][name]
            expected = _result_terms(effects["endpoints"][name], effects["fields"], selectors)
            product = " × ".join([slot_model.domain(effects["fields"])] * len(selectors))
            call = " ".join(["invoke_" + name, "s", *args])
            emit("return_" + name,
                 f"∀ {binders} (r : {product}), {call} = some (t, r) → r = {expected}",
                 f"""  intro {params} r h
  unfold invoke_{name} at h
  split at h
  · cases h; first | rfl | simp only [Prod.mk.injEq] <;> omega
  · contradiction""")
        if initial:
            zero = "⟨" + ", ".join(["0"] * len(effects["fields"])) + "⟩"
            witness = " ".join(["step_" + name, zero, *(["0"] * len(args))])
            emit("enabled_" + name, f"({witness}).isSome = true", "  decide")
        cases.append(f"  | {label} {params} " + ("h" if initial else "_ h ih") +
                     f" => exact {label} {params} " + ("h" if initial else "ih h"))
    shared.append("  | rollback (s : State) : Reachable s → Reachable s")
    cases.append("  | rollback _ _ ih => exact ih")
    emit("all_reachable", "∀ s, Reachable s → Policy s", "  intro s h\n  induction h with\n" + "\n".join(cases))
    shared.extend(["", "inductive Request where", *requests, "",
                   "def attempt (s : State) : Request → State", *dispatch, ""])
    emit("attempt_preserves", "∀ s, Policy s → ∀ r, Policy (attempt s r)",
         "  intro s before r\n  cases r with\n" + "\n".join(preservation))
    emit("history_preserves", "∀ s, Policy s → ∀ xs : List Request, Policy (xs.foldl attempt s)",
         """  intro s before xs
  induction xs generalizing s with
  | nil => exact before
  | cons r rs ih => exact ih _ (attempt_preserves s before r)""")
    if refute is not None:
        require(refute in doc["initializers"], "expected an initializer")
        proofs.clear()
        signatures.clear()
        names.clear()
        zero = "⟨" + ", ".join(["0"] * len(effects["fields"])) + "⟩"
        inputs = ["0"] * len(effects["endpoints"][refute]["inputs"])
        args = " ".join([zero, *inputs])
        step = f"(step_{refute} {args})"
        emit("refuted", "¬ (∀ s, Reachable s → Policy s)", f"""  intro h
  have bad : ¬ Policy ({step}.get (by decide)) := by
    unfold Policy
    decide
  exact bad (h _ (Reachable.start_{refute} {args} _ (by rfl)))""")

    def assemble(decls):
        return "\n".join([*shared, *decls, "end SlotModel", ""])
    return assemble(proofs), assemble(signatures), names


def _attempt(spec: Path, out: Path, effects: dict, library: Path, refute=None):
    offline()
    out = new_run(out)
    doc = read(spec)
    source, signatures, names = compile_invariant(doc, effects, refute)
    audit = slot_model.theorems(effects) + names
    sig = out / "Signatures.lean"
    sig.write_text(signatures)
    expected = signature_hashes(sig, names, library, out)
    proof = out / "Slots.lean"
    proof.write_text(source + theorem_commands(audit, True) + "\n#assert_module_standard_axioms\n")
    model_hash = digest(proof)
    log = out / "lean.log"
    run(["lake", "env", "lean", "--root", out, proof], library, log, timeout=120)
    types = statement_hashes(log, audit)
    require({n: types[n] for n in names} == expected and digest(proof) == model_hash and sig.read_text() == signatures,
            "slot proof differs from generated statement or model")
    report = dict(format="srbl-slots-proof-v1", id=doc["id"], status="checked_under_model", exit_code=0,
                  diagnostics=[], correspondence="open", predicate=doc["predicate"], spec_sha256=digest(spec),
                  effects_sha256=fingerprint(effects), model_sha256=model_hash, theorem_types=types,
                  assumptions=["Typed slots are present after initialization and retain their values between calls.",
                               "Arithmetic failure rolls back atomically. No expiration or external mutations.",
                               "Integer addition and subtraction require overflow checks in the deployed build.",
                               "Source extraction and host correspondence remain assumptions."])
    if "returns" in doc:
        report["returns"] = doc["returns"]
    if refute is not None:
        report.update(status="refuted_under_model", exit_code=1, counterexample=dict(
            initializer=refute, inputs={k: 0 for k in effects["endpoints"][refute]["inputs"]},
            theorem="SlotModel.refuted"))
    report["sha256"] = fingerprint(report)
    write_json(out / "report.json", report)
    return report


def verify(spec: Path, out: Path, effects: dict, library: Path):
    try:
        return _attempt(spec, out, effects, library)
    except CheckError:
        # A failed tactic has no evidential value. Only a separate, audited
        # proof of the exact negation may turn an open result into a refutation.
        if not (out / "lean.log").is_file():
            raise
        for name in sorted(read(spec)["initializers"]):
            try:
                return _attempt(spec, out / ("counter-" + name), effects, library, name)
            except CheckError:
                continue
        raise
