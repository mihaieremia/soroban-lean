"""Conservative ABI patterns. Only fixed templates contribute text to Lean."""
from .manifest import IDENT, string


def matches(row, inputs, outputs, effects):
    abi = row.get("abi")
    evidence = row.get("evidence")
    if (row.get("status") != "translated" or not isinstance(abi, dict)
            or abi.get("name") != row["name"] or abi.get("outputs") != outputs
            or not isinstance(abi.get("inputs"), list)
            or not all(isinstance(arg, dict) for arg in abi["inputs"])
            or [(arg.get("name"), arg.get("type")) for arg in abi["inputs"]] != inputs
            or not isinstance(evidence, list) or len(evidence) != 1 or not isinstance(evidence[0], dict)):
        return False
    ev = evidence[0]
    lean = ev.get("lean")
    return (ev.get("mode") == "native" and ev.get("origin") == "crate"
            and string(ev.get("file")) and string(ev.get("rust")) and ev.get("line")
            and isinstance(lean, list) and len(lean) == 1 and string(lean[0]) and IDENT.fullmatch(lean[0])
            and ev.get("unresolved_calls") == 0 and ev.get("missing_function_ids") == []
            and ev.get("opaque_callees") == sorted("soroban_sdk::" + name for name in effects)
            and not ev.get("compatibility") and not ev.get("opaque_entrypoints"))


def proposal(template, calls, assumptions, binders, obligations):
    source = {}
    for alias, row in calls.items():
        evidence = row["evidence"][0]
        source[alias] = dict(abi=row["abi"], **{key: evidence[key] for key in
                            ("rust", "file", "line", "lean", "opaque_callees")})
    return dict(template=template, status="review_required", source=source,
                endpoints=[row["name"] for row in calls.values()], assumptions=assumptions,
                binders=binders, obligations=obligations)


def fee(row):
    # A pair of unsigned outputs alone says nothing about conservation or rounding.
    doc = ("Return the net amount and the charged fee. A requested fee above the "
           "available amount is capped, so the two parts always add up to `amount`.")
    if (matches(row, [("amount", "u32"), ("requested_fee", "u32")],
                [{"tuple": {"value_types": ["u32", "u32"]}}], [])
            and " ".join(str(row["abi"].get("doc")).replace("\\n", " ").split()) == doc):
        return proposal("capped-fee", {"split": row},
                        ["Confirm the documented output order, total success and unused environment."],
                        ["Error : Type", "split : UInt32 → UInt32 → Except Error (UInt32 × UInt32)"], {
            "success": "∀ amount requested, ∃ net charged, split amount requested = .ok (net, charged) ∧ "
                       "net.toNat + charged.toNat = amount.toNat ∧ charged.toNat = min amount.toNat requested.toNat",
            "failure": "∀ amount requested err, split amount requested ≠ .error err",
            "witness": "split 10 12 = .ok (0, 10)",
        })


def storage(rows):
    common = ["env::storage", "storage::persistent"]
    readers = [r for r in rows if r["name"].startswith("get_") and
               matches(r, [], [{"option": {"value_type": "u32"}}], common + ["storage::get"])]
    writers = [r for r in rows if r["name"].startswith("set_") and
               matches(r, [("value", "u32")], [], common + ["storage::set"])]
    if len(readers) != 1 or len(writers) != 1:
        return []
    key = readers[0]["name"][4:]
    if not key or writers[0]["name"] != "set_" + key:
        return []
    calls = {"read": readers[0], "write": writers[0]}
    assumptions = ["Confirm both calls use the same persistent key and codec without interference.",
                   "Bind State to committed application state, including rollback on every modeled error.",
                   "Observe outer none for malformed data, some none for absence and some (some value) for a u32."]
    binders = ["State Error : Type", "observe : State → Option (Option UInt32)",
               "read : State → State × Except Error (Option UInt32)",
               "write : State → UInt32 → State × Except Error Unit"]
    back = proposal("read-after-write", calls, assumptions, binders, {
        "success": "∀ before after value, write before value = (after, .ok ()) → "
                   "observe after = some (some value) ∧ (read after).2 = .ok (some value)",
        "failure": "∀ before value err, (write before value).2 = .error err → "
                   "observe (write before value).1 = observe before",
        "witness": "∃ before after, write before 7 = (after, .ok ()) ∧ (read after).2 = .ok (some 7)",
    })
    # A partial transition set cannot support a package-wide invariant.
    args = {"read": "", "write": " value"}
    extra = [row for row in rows if row not in calls.values()]
    if extra:
        if (len(extra) != 1 or extra[0]["name"] != "announce_" + key
                or not matches(extra[0], [("author", "address"), ("value", "u32")], [],
                               ["address::require_auth", "env::events", "events::publish"])):
            return [back]
        calls["announce"] = extra[0]
        args["announce"] = " author value"
        binders = binders + ["Address : Type", "announce : State → Address → UInt32 → State × Except Error Unit"]
    obligations = {"initialization": "observe initial = some none",
                   "witness": "∃ after, write initial 7 = (after, .ok ()) ∧ observe after = some (some 7)"}
    for alias, params in args.items():
        call = f"({alias} before{params})"
        obligations["preserve_" + alias] = (
            f"∀ before{params}, observe before ≠ none → observe {call}.1 ≠ none")
        obligations["failure_" + alias] = (
            f"∀ before{params} err, {call}.2 = .error err → observe {call}.1 = observe before")
    return [back, proposal("typed-slot", calls, assumptions + ["Confirm the slot is absent at deployment."],
                           binders + ["initial : State"], obligations)]


def typed_drafts(package):
    if package["status"] != "discovered":
        return []
    rows = package["endpoints"]
    return [draft for row in rows if (draft := fee(row))] + storage(rows)


def write_drafts(folder, drafts):
    if not drafts:
        return
    lines = ["-- Review required. Bind abstract calls and observations before proving any property."]
    for index, draft in enumerate(drafts, 1):
        lines.append(f"\nstructure Draft{index}")
        lines.extend(f"    ({binder})" for binder in draft["binders"])
        lines.append("    : Prop where")
        lines.extend(f"  {field} : {prop}" for field, prop in draft["obligations"].items())
    (folder / "TypedDrafts.lean.in").write_text("\n".join(lines) + "\n")
