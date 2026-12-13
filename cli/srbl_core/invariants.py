"""Generate induction obligations for explicit, pure scalar state machines.

An initializer returns the first state. A transition takes the previous state
in a named argument and returns its successor. Every other argument ranges
over its full ABI type. Success is required. Hidden storage is outside this
model. The caller must retain every obligation and verify each with Lean.
"""
from .execution import require
from .manifest import string, string_list

_INTS = {f"{sign}{width}": f"Std.{sign.upper()}{width}"
         for sign in "ui" for width in (32, 64, 128)}
_TYPES = {**_INTS, "bool": "Bool"}


def _interval(predicate, kind):
    require(isinstance(predicate, dict) and predicate and predicate.keys() <= {"min", "max"},
            "invariant predicate needs min or max")
    signed = kind.startswith("i")
    end = 1 << (int(kind[1:]) - signed)
    domain = (-end if signed else 0, end - 1)
    lo, hi = predicate.get("min", domain[0]), predicate.get("max", domain[1])
    require(type(lo) is int and type(hi) is int and domain[0] <= lo <= hi <= domain[1],
            f"expected a nonempty interval of representable {kind} integers")
    require((lo, hi) != domain, "invariant includes the entire state domain")
    return lo, hi, domain


def _bounds(name, interval):
    lo, hi, domain = interval
    if lo == hi:
        return [f"{name}.val = {lo}"]
    terms = []
    if lo > domain[0]:
        terms.append(f"{lo} ≤ {name}.val")
    if hi < domain[1]:
        terms.append(f"{name}.val ≤ {hi}")
    return terms


def _claim(abi, state, kind, interval, env):
    names = []
    binders = {}
    if env:
        binders["env"] = "soroban_sdk.env.Env"
    inputs = abi.get("inputs")
    require(isinstance(inputs, list), "expected ABI inputs")
    for idx, arg in enumerate(inputs):
        require(isinstance(arg, dict) and string(arg.get("name")) and arg["name"] not in names,
                "expected unique named ABI inputs")
        typ = arg.get("type")
        require(isinstance(typ, str) and typ in _TYPES, "expected scalar ABI inputs")
        binders[f"arg{idx}"] = _TYPES[typ]
        names.append(arg["name"])
    hypotheses = []
    if state is not None:
        require(state in names and inputs[names.index(state)]["type"] == kind,
                f"expected a {kind} state input named {state}")
        hypotheses = _bounds(f"arg{names.index(state)}", interval)
    typed = " ".join(f"({n} : {t})" for n, t in binders.items())
    prefix = f"∀ {typed}, " if typed else ""
    target = " ".join(["{root}", *binders])
    post = " ∧ ".join(_bounds("r", interval))
    return prefix + " → ".join([*hypotheses, f"{target} ⦃ r => {post} ⦄"])


def compile_invariant(prop: dict, endpoints: dict[str, dict]) -> dict[str, list[dict]]:
    """Compile one package's selected ABI to per-endpoint source obligations."""
    fields = {"id", "kind", "description", "initializers", "transitions", "predicate"}
    require(isinstance(prop, dict) and fields <= prop.keys() <= fields | {"locked", "without_env"}
            and prop["kind"] == "invariant" and string(prop["id"]) and string(prop["description"])
            and isinstance(prop.get("locked", True), bool), "invalid scalar invariant fields")
    initial, steps = prop["initializers"], prop["transitions"]
    require(string_list(initial) and initial and len(set(initial)) == len(initial),
            "expected unique nonempty initializers")
    require(isinstance(steps, dict) and steps and all(string(k) and string(v) for k, v in steps.items()),
            "expected transitions mapping endpoint names to state arguments")
    require(isinstance(endpoints, dict) and not set(initial).intersection(steps)
            and set(initial).union(steps) == endpoints.keys(),
            "partition every selected endpoint into initializers and transitions exactly once")
    without = prop.get("without_env", [])
    require(string_list(without) and len(set(without)) == len(without) and set(without) <= endpoints.keys(),
            "without_env must list unique selected methods")
    outputs = []
    for ep, abi in endpoints.items():
        require(isinstance(abi, dict) and abi.get("name") == ep, "inconsistent endpoint ABI")
        types = abi.get("outputs")
        require(string_list(types) and len(types) == 1 and types[0] in _INTS,
                "invariant methods must return one integer state")
        outputs.append(types[0])
    require(len(set(outputs)) == 1, "inconsistent state types")
    kind = outputs[0]
    interval = _interval(prop["predicate"], kind)
    common = dict(id=prop["id"], state_type=kind, min=interval[0], max=interval[1],
                  initializers=sorted(initial), transitions=sorted(steps))
    rules = {}
    for ep, abi in endpoints.items():
        state = steps.get(ep)
        phase = "preservation" if state is not None else "initialization"
        rules[ep] = [dict(source=f"{prop['id']} ({phase} on {ep}) {prop['description']}",
                          proposition=_claim(abi, state, kind, interval, ep not in without),
                          invariant=dict(common, phase=phase, endpoint=ep, state_input=state))]
    return rules
