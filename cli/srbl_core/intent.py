"""Owner-selected drafts. Only validated numeric constants enter Lean source."""
from .drafts import matches, proposal
from .execution import require
from .manifest import shape, string


POLICIES = {
    "storage-persistence": "Identify the persistent key, codec and period without intervening writes or expiry.",
    "authorization-success": "Confirm the author, authorized arguments and remaining success conditions.",
    "scoped-context": "Bind authorization and observations to the active contract and invocation.",
    "financial-conservation": "Confirm common units, total success and the net-then-charge output order.",
    "rounded-fee": "Specify a denominator of at least two and floor or ceiling for the charged amount.",
}


def persistent(row):
    if not matches(row, [("value", "u32")], [], ["env::storage", "storage::persistent", "storage::set"]):
        return None
    return proposal("storage-persistence", {"write": row}, [
        "Bind slot to the cited persistent key and read to the decoded committed value.",
        "Stable means no intervening write, expiry, upgrade or codec change for this slot.",
    ], ["State Key Error : Type", "slot : Key", "read : State → Key → Option UInt32",
        "stable : State → State → Prop", "write : State → UInt32 → State × Except Error Unit"], {
        "success": "∀ s t v, write s v = (t, .ok ()) → read t slot = some v",
        "persistence": "∀ s t later v, write s v = (t, .ok ()) → stable t later → read later slot = some v",
        "preservation": "∀ s t v k, write s v = (t, .ok ()) → k ≠ slot → read t k = read s k",
        "failure": "∀ s t v e, write s v = (t, .error e) → ∀ k, read t k = read s k",
        "witness": "∃ s t, write s 7 = (t, .ok ()) ∧ stable t t ∧ read t slot = some 7",
    })


def authorized(row, template):
    effects = ["address::require_auth"]
    if not any(matches(row, [("author", "address"), ("value", "u32")], [], calls)
               for calls in (effects, effects + ["env::events", "events::publish"])):
        return None
    binders = ["State Contract Address Error : Type", "target : State → Contract",
               "authorized : State → Contract → Address → UInt32 → Prop",
               "invoke : State → Address → UInt32 → State × Except Error Unit"]
    obligations = {
        "success": "∀ s t a v, invoke s a v = (t, .ok ()) → authorized s (target s) a v",
        "preservation": "∀ s t a v, invoke s a v = (t, .ok ()) → target t = target s",
        "failure": "∀ s t a v e, invoke s a v = (t, .error e) → target t = target s",
        "witness": "∃ s t a, authorized s (target s) a 7 ∧ invoke s a 7 = (t, .ok ())",
    }
    assumptions = ["Bind authorization to this invocation, active contract, author and exact ABI arguments.",
                   "A grant is necessary for success. Other host checks can still fail."]
    if template == "scoped-context":
        binders.append("observe : State → Contract → List UInt32")
        assumptions.append("Observe the per-contract history of successful inputs to this endpoint.")
        obligations.update(
            append="∀ s t a v, invoke s a v = (t, .ok ()) → observe t (target s) = observe s (target s) ++ [v]",
            frame="∀ s t a v k, invoke s a v = (t, .ok ()) → k ≠ target s → observe t k = observe s k",
            rollback="∀ s t a v e, invoke s a v = (t, .error e) → ∀ k, observe t k = observe s k")
    return proposal(template, {"invoke": row}, assumptions, binders, obligations)


def financial(row, item):
    rounded = item["template"] == "rounded-fee"
    second = "rate" if rounded else "requested_fee"
    if not matches(row, [("amount", "u32"), (second, "u32")], [{"tuple": {"value_types": ["u32", "u32"]}}], []):
        return None
    assumptions = ["Both outputs have the input's units, in net then charge order. Use unbounded intermediate arithmetic."]
    domain = ""
    if rounded:
        d = item["denominator"]
        domain = f"rate.toNat ≤ {d} → "
        charge = int(item["rounding"] == "ceiling")
        assumptions.append("The domain ranges from zero to one full unit of rate inclusive.")
    args = f"amount {second}"
    inputs = f"({args} : UInt32)"
    obligations = {
        "success": f"∀ {inputs}, {domain}∃ net cost, split {args} = .ok (net, cost)",
        "preservation": f"∀ {inputs} net cost, {domain}split {args} = .ok (net, cost) → "
                        "net.toNat + cost.toNat = amount.toNat",
        "failure": f"∀ {inputs} e, {domain}split {args} ≠ .error e",
        "witness": f"split 1 1 = .ok ({1 - charge}, {charge})" if rounded else
                   "∃ net cost, split 1 0 = .ok (net, cost) ∧ net.toNat + cost.toNat = 1",
    }
    if rounded:
        offset = d - 1 if item["rounding"] == "ceiling" else 0
        obligations["rounding"] = (f"∀ {inputs} net cost, {domain}split {args} = .ok (net, cost) → "
                                   f"cost.toNat = (amount.toNat * rate.toNat + {offset}) / {d}")
    return proposal(item["template"], {"split": row}, assumptions,
                    ["Error : Type", "split : UInt32 → UInt32 → Except Error (UInt32 × UInt32)"], obligations)


def policy_draft(item, row):
    template = item["template"]
    extras = {"storage-persistence": ("key",), "rounded-fee": ("rounding", "denominator")}
    base = ("id", "endpoint", "source", "statement", "theorem", "template")
    shape(item, (*base, *extras.get(template, ())), "policy requirement")
    require(all(string(item[k]) for k in base) and template in POLICIES, "invalid policy requirement")
    if template == "storage-persistence":
        require(string(item["key"]), "name the persistent key")
        draft = persistent(row)
    elif template in ("authorization-success", "scoped-context"):
        draft = authorized(row, template)
    else:
        if template == "rounded-fee":
            require(item["rounding"] in ("floor", "ceiling") and type(item["denominator"]) is int
                    and 2 <= item["denominator"] < 2**32, "specify floor or ceiling and a u32 denominator of at least two")
        draft = financial(row, item)
    if draft:
        draft["requirement"] = item
    return draft
