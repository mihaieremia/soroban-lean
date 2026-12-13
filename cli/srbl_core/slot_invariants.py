"""Generate inductive proofs of linear relations between typed storage slots."""
from pathlib import Path

from . import slot_history, slot_model, slot_witness, storage_effects
from .demo import new_run, offline
from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .lean import signature_hashes, statement_hashes, theorem_commands
from .manifest import shape, string, string_list
from .pipeline import read

FORMAT = "srbl-slots-v1"
LOGIC = {"and": "∧", "or": "∨", "implies": "→"}
COMPARISONS = {"le": "≤", "lt": "<", "eq": "=", "ne": "≠", "ge": "≥", "gt": ">"}


def _term(expr, fields, used, method):
    if type(expr) is int and expr >= 0:
        return str(expr)
    require(isinstance(expr, dict) and len(expr) == 1, "expected storage field or nonnegative integer")
    op, value = next(iter(expr.items()))
    if method is not None and op in ("pre", "post", "argument", "result"):
        # All values share the slot model's Nat or Int domain. Addition and
        # scaling are mathematical operations, independent of source widths.
        if op == "result":
            types = storage_effects.result_types(method["output"])
            require(types and type(value) is int and 0 <= value < len(types),
                    "expected an in-range zero-based result index")
            term = "r" + ".2" * value + (".1" if value + 1 < len(types) else "")
        elif op == "argument":
            require(string(value) and value in method["inputs"], "unknown argument")
            term = "x_" + value
        else:
            require(string(value) and value in fields, "unknown pre/post field")
            term = ("s" if op == "pre" else "t") + ".f_" + value
        used.add(term)
        return term
    if op == "storage" and method is None:
        require(string(value) and value in fields, f"unknown field {value}")
        used.add(value)
        return "s.f_" + value
    require(op in ("add", "scale") and isinstance(value, list) and len(value) == 2,
            "expected add or scale of two operands")
    require(op == "add" or (type(value[0]) is int and value[0] > 0), "scale needs a positive constant")
    a, b = [_term(e, fields, used, method) for e in value]
    return f"({a} {'+' if op == 'add' else '*'} {b})"


def predicate(expr, fields, method=None):
    require(isinstance(expr, dict) and len(expr) == 1, "expected one predicate operator")
    op, pair = next(iter(expr.items()))
    require(isinstance(pair, list) and len(pair) == 2, "predicate operator needs two operands")
    if op in LOGIC:
        a, b = [predicate(e, fields, method) for e in pair]
        return f"({a} {LOGIC[op]} {b})"
    require(op in COMPARISONS, f"unsupported comparison {op}")
    used = set()
    a, b = [_term(e, fields, used, method) for e in pair]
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
    optional = tuple(k for k in ("returns", "postconditions") if isinstance(doc, dict) and k in doc)
    shape(doc, (*keys, *optional), "slot invariant")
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
    if "postconditions" in doc:
        assertions = doc["postconditions"]
        require(isinstance(assertions, dict) and assertions and assertions.keys() <= effects["endpoints"].keys(),
                "expected postconditions for known endpoints")
        for name, expr in assertions.items():
            predicate(expr, fields, effects["endpoints"][name])
    predicate(doc["predicate"], fields)


def compile_invariant(doc, effects, refute=None, *, witnesses=None):
    check_effects(doc, effects)
    model = slot_model.generate(effects)
    formula = predicate(doc["predicate"], effects["fields"])
    shared = [model, "namespace SlotModel", f"def Policy (s : State) : Prop := {formula}",
              "inductive Reachable : State → Prop where"]
    proofs, signatures, cases, names = [], [], [], []
    requests, dispatch, preservation, histories = [], [], [], []

    def emit(name, claim, body):
        names.append("SlotModel." + name)
        signatures.append(f"def {name} : Prop := {claim}")
        proofs.append(f"theorem {name} : {claim} := by\n{body}")

    for name in sorted(effects["endpoints"]):
        initial = name in doc["initializers"]
        args = ["x_" + p for p in effects["endpoints"][name]["inputs"]]
        number = slot_model.domain(effects["fields"])
        inputs = "(s : State)" + "".join(f" ({a} : {number})" for a in args)
        binders = inputs + " (t : State)"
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
    simp only [Policy, true_and, and_true] at * <;> omega
  · contradiction""")
        # Histories begin after initialization. Failed transitions retain
        # the previous committed state and execution continues.
        if not initial:
            variant = f"call_{name}"
            requests.append(f"  | {variant}" + "".join(f" ({a} : {number})" for a in args))
            pattern = " ".join([variant, *args])
            dispatch.append(f"  | .{pattern} => ({call}).getD s")
            preservation.append(f"""  | {pattern} =>
    cases h : {call} with
    | none => simpa [attempt, h] using before
    | some t => simpa [attempt, h] using {label} {" ".join(["s", *args])} t before h""")
        # A successful invocation exposes state and (when present) the full
        # typed result. Connect both to the same committed step after any
        # prefix of mixed requests, including failed attempts.
        observations, evidence = [], []
        method = effects["endpoints"][name]
        arity = len(storage_effects.result_types(method["output"]))
        product = " × ".join([number] * arity)
        observed, success, intro_obs = binders, eq, params
        step_proof = "exact h"
        if arity:
            invoke = " ".join(["invoke_" + name, "s", *args])
            observed += f" (r : {product})"
            success = f"{invoke} = some (t, r)"
            intro_obs += " r"
            step_proof = f"rw [← invoke_{name}_project, h]; rfl"
        if name in doc.get("postconditions", {}):
            post = predicate(doc["postconditions"][name], effects["fields"], method)
            requirement = "" if initial else "Policy s → "
            introductions = "h" if initial else "before h"
            function = ("invoke_" if arity else "step_") + name
            emit("post_" + name, f"∀ {observed}, {requirement}{success} → {post}",
                 f"""  intro {intro_obs} {introductions}
  unfold {function} at h
  split at h
  · cases h <;> simp only [{"" if initial else "Policy, "}true_and, and_true] at * <;> omega
  · contradiction""")
            observations.append(post)
            evidence.append(f"post_{name} {intro_obs} before h")
        if name in doc.get("returns", {}):
            selectors = doc["returns"][name]
            expected = _result_terms(effects["endpoints"][name], effects["fields"], selectors)
            observations.append(f"r = {expected}")
            evidence.append(f"return_{name} {intro_obs} h")
            emit("return_" + name,
                 f"∀ {observed}, {success} → r = {expected}",
                 f"""  intro {params} r h
  unfold invoke_{name} at h
  split at h
  · cases h; first | rfl | simp only [Prod.mk.injEq] <;> omega
  · contradiction""")
        if observations and not initial:
            failed = invoke if arity else call
            histories.append(("history_rollback_" + name,
                f"∀ (base : State) (xs : List Request) {inputs}, Policy base → "
                f"xs.foldl attempt base = s → {failed} = none → "
                f"attempt s (.{pattern}) = s ∧ Policy (attempt s (.{pattern}))",
                f"""  intro base xs s {' '.join(args)} start prefixEq h
  have before : Policy s := by rw [← prefixEq]; exact history_preserves base start xs
  have rollback : {call} = none := by {step_proof}
  simpa [attempt, rollback] using before"""))
            histories.append(("history_call_" + name,
                f"∀ (base : State) (xs : List Request) {observed}, Policy base → "
                f"xs.foldl attempt base = s → {success} → attempt s (.{pattern}) = t ∧ "
                f"Policy t ∧ {' ∧ '.join(observations)}",
                f"""  intro base xs {intro_obs} start prefixEq h
  have before : Policy s := by rw [← prefixEq]; exact history_preserves base start xs
  have commit : {eq} := by {step_proof}
  exact ⟨by simp [attempt, commit], {label} {params} before commit, {', '.join(evidence)}⟩"""))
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
    for history in histories:
        emit(*history)
    if refute is None:
        slot_history.generate(doc, effects, shared, emit)
    for name, path in (witnesses or {}).items():
        require(path in slot_witness.candidates(doc, effects, name), "unexpected slot witness")
        emit("success_" + name, slot_witness.expression(path, effects), "  decide")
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
    check_effects(doc, effects)
    witnesses = {} if refute else slot_witness.search(doc, effects, library, out)
    source, signatures, names = compile_invariant(doc, effects, refute, witnesses=witnesses)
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
    for key in ("returns", "postconditions"):
        if key in doc:
            report[key] = doc[key]
    if refute is None:
        accounting = slot_history.infer(doc, effects)
        for claim in accounting.values():
            if "theorem" in claim:
                require(claim["theorem"] in types, "missing cumulative accounting theorem")
                claim["status"] = "checked_under_model"
        report["history_accounting"] = accounting
        report["successful_calls"] = {
            name: dict(status="witnessed_under_model", trace=witnesses[name],
                       theorem="SlotModel.success_" + name) if name in witnesses else
            dict(status="open", reason="No success found in the bounded model search.")
            for name in sorted(doc["transitions"])}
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
