"""Reconcile storage over arbitrary request histories against the observable receipts.

Use the pre-state only to infer a formula. A checked change can mention arguments,
returned values and constants, never storage. Failed invocations contribute zero.
"""
from fractions import Fraction

from . import slot_model, slot_relations, storage_effects


def _external(change, results):
    """Eliminate hidden pre-state coordinates using returned affine forms.

    Prefer a returned quantity when it exactly describes a credit or debit.
    Otherwise solve for pre-state dependence by exact row reduction and reject
    nonintegral solutions. This is a conservative search for a witness.
    """
    combine = slot_relations._combine
    if not change:
        return {}
    for i, result in enumerate(results):
        for sign in (1, -1):
            if not combine(change, result, -sign):
                return {("result", i): sign}
    basis = {}
    for i, result in enumerate(results):
        # This row vanishes on success. Its last coordinate represents
        # the value in the receipt, not another storage read.
        row = dict(result)
        row["result", i] = -1
        for key, pivot in sorted(basis.items()):
            if key in row:
                row = combine(row, pivot, -row[key])
        pre = sorted(key for key in row if key[0] == "pre" and row[key])
        if pre:
            key = pre[0]
            basis[key] = {k: Fraction(v, row[key]) for k, v in row.items() if v}
    for key, pivot in sorted(basis.items()):
        if key in change:
            change = combine(change, pivot, -change[key])
    if any(key[0] == "pre" or n.denominator != 1 for key, n in change.items()):
        return None
    return {key: int(n) for key, n in change.items() if n}


def infer(doc, effects):
    """Describe every slot, including those with no supported receipt formula."""
    fields = sorted(effects["fields"])
    changes = {field: {} for field in fields}
    for name in sorted(doc["transitions"]):
        state, results = slot_relations._execute(fields, effects["endpoints"][name])
        for field in fields:
            delta = slot_relations._combine(state[field], {("pre", field): 1}, -1)
            formula = _external(delta, results)
            if formula is not None:
                changes[field][name] = [{"constant": coefficient} if kind == "constant"
                                        else {kind: key, "coefficient": coefficient}
                                        for (kind, key), coefficient in sorted(formula.items())]
    proposals = {}
    for field, formulas in changes.items():
        missing = sorted(set(doc["transitions"]) - formulas.keys())
        if missing:
            proposals[field] = dict(status="open", unsupported_transitions=missing)
        else:
            proposals[field] = dict(theorem="SlotModel.history_net_" + field,
                                    changes=formulas, failed_delta=0)
    return proposals


def _sum(terms, arity):
    parts = []
    for term in terms:
        if "constant" in term:
            parts.append(f"({term['constant']})")
            continue
        if "argument" in term:
            value = "x_" + term["argument"]
        else:
            index = term["result"]
            value = "r" + ".2" * index + (".1" if index + 1 < arity else "")
        parts.append(f"({term['coefficient']}) * ({value} : Int)")
    return " + ".join(parts) or "0"


def generate(doc, effects, shared, emit):
    proposals = infer(doc, effects)
    supported = {k: v["changes"] for k, v in proposals.items() if "changes" in v}
    if not supported:
        return
    number = slot_model.domain(effects["fields"])
    variants, dispatch, cases = [], [], []
    equations = {k: [] for k in supported}
    for name in sorted(doc["transitions"]):
        row = effects["endpoints"][name]
        args = ["x_" + p for p in row["inputs"]]
        arity = len(storage_effects.result_types(row["output"]))
        product = " × ".join([number] * arity)
        params = "".join(f" ({arg} : {number})" for arg in args)
        if arity:
            params += f" (r : {product})"
        variants.append(f"  | ok_{name}{params}")
        pattern = " ".join(["call_" + name, *args])
        paid = " ".join(["ok_" + name, *args] + (["r"] if arity else []))
        function = ("invoke_" if arity else "step_") + name
        call = " ".join([function, "s", *args])
        binding = "(_, r)" if arity else "_"
        dispatch.append(f"""  | .{pattern} =>
    match {call} with
    | none => .rollback
    | some {binding} => .{paid}""")
        for field, formulas in supported.items():
            equations[field].append(f"  | .{paid} => {_sum(formulas[name], arity)}")
        cases.append((pattern, "step_" + name + (", " + function if arity else "")))

    shared.extend(["inductive Receipt where", "  | rollback", *variants,
                   "def receipt (s : State) : Request → Receipt", *dispatch, """
def receipts (s : State) : List Request → List Receipt
  | [] => []
  | q :: qs => receipt s q :: receipts (attempt s q) qs
"""])
    emit("receipts_length", "∀ s xs, (receipts s xs).length = xs.length", """  intro s xs
  induction xs generalizing s with
  | nil => rfl
  | cons q qs ih => simp only [receipts, List.length_cons, ih]""")
    for field, formulas in equations.items():
        delta = "delta_" + field
        shared.extend([f"def {delta} : Receipt → Int", "  | .rollback => 0", *formulas, ""])
        proof = ["  intro s q", "  cases q with"]
        for pattern, defs in cases:
            proof.append(f"""  | {pattern} =>
    simp only [attempt, receipt, {defs}]
    split <;> simp only [Option.getD, {delta}] <;> omega""")
        emit("receipt_net_" + field,
             f"∀ s q, ((attempt s q).f_{field} : Int) = (s.f_{field} : Int) + {delta} (receipt s q)",
             "\n".join(proof))
        emit("history_net_" + field, f"∀ s (xs : List Request), ((xs.foldl attempt s).f_{field} : Int) = "
             f"(s.f_{field} : Int) + ((receipts s xs).map {delta}).sum",
             f"""  intro s xs
  induction xs generalizing s with
  | nil => simp [receipts]
  | cons q qs ih =>
    simp only [List.foldl_cons, receipts, List.map_cons, List.sum_cons]
    rw [ih, receipt_net_{field} s q]
    omega""")
