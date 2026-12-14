"""Generate typed, open path obligations over a complete contract ABI.

A site relation may overlap other sites. Every failed run must have a witness
and every applicable site must prove rollback, effects and the failure claim.
The catch-all remains mandatory even when no storage binding was recovered.
"""
from .evidence import fingerprint
from .execution import require
from .invariant_induction import endpoint_id
from .manifest import string_list


def _interfaces(scan, endpoints):
    if not scan or not any("endpoints" in p for p in scan.get("packages", {}).values()):
        return {}
    interfaces = {}
    for package, project in scan["packages"].items():
        require("endpoints" in project, "incomplete invariant path ABI inventory")
        for ep in project["endpoints"]:
            name = package + "::" + ep["name"]
            require(name not in interfaces, "duplicate invariant path ABI endpoint")
            interfaces[name] = ep.get("abi", {})
    require(sorted(interfaces) == endpoints, "invariant path inventory differs from scanned ABI")
    return interfaces


def _sites(abi, binding):
    yield "dispatch", {}
    if "inputs" in abi:
        require(isinstance(abi["inputs"], list), "invalid ABI input inventory")
        for i, arg in enumerate(abi["inputs"]):
            yield f"input_{i}", dict(input_index=i, input_sha256=fingerprint(arg))
    else:
        yield "unresolved_inputs", {}
    for site in ("authorization", "contract", "cross_contract"):
        yield site, {}
    operations = binding.get("operations", [])
    require(isinstance(operations, list), "invalid storage operation inventory")
    for i, op in enumerate(operations):
        require(isinstance(op, dict), "invalid storage operation")
        yield f"storage_{i}", dict(operation_index=i, operation_sha256=fingerprint(op),
                                   operation=op.get("op"), durability=op.get("durability"))
    if not operations or binding.get("dependency_graph", {}).get("status") != "resolved":
        yield "unresolved_storage", {}
    for site in ("output", "budget", "trap", "commit", "other"):
        yield site, {}


def _prelude(state_only):
    relation = "" if state_only else """
  relationOnFailure : ∀ a ctx b s, m.run e a ctx b → ctx.success = false → site a ctx b →
    m.decode a = some s → Policy m s → relation s s ctx"""
    on_failure = "" if state_only else """
  onFailure := by
    intro a ctx b s run failed read policy
    obtain ⟨i, hit⟩ := covers a ctx b run failed
    exact (each i).relationOnFailure a ctx b s run failed hit read policy"""
    return f"""
namespace SrblInvariant
variable {{Raw : Type}} {{m : Semantics Raw}} {{e : Endpoint}}

structure SuccessPath (m : Semantics Raw) (e : Endpoint) : Prop where
  simulation : ∀ a ctx b s, m.run e a ctx b → ctx.success = true →
    m.decode a = some s → Policy m s →
    ∃ t, m.decode b = some t ∧ m.update e s ctx t
  preserves : ∀ s ctx t, ctx.success = true → Policy m s →
    m.update e s ctx t → Policy m t ∧ Claim s t ctx
  effects : ∀ a ctx b, m.run e a ctx b → ctx.success = true → Good m a → Frame m e a ctx b

structure FailurePath (m : Semantics Raw) (e : Endpoint)
    (site : Raw → Context → Raw → Prop) : Prop where
  rollback : ∀ a ctx b, m.run e a ctx b → ctx.success = false → site a ctx b →
    m.decode b = m.decode a
  effects : ∀ a ctx b, m.run e a ctx b → ctx.success = false → site a ctx b →
    Good m a → Frame m e a ctx b{relation}

def FailureCover (m : Semantics Raw) (e : Endpoint) {{Site : Type}}
    (sites : Site → Raw → Context → Raw → Prop) : Prop :=
  ∀ a ctx b, m.run e a ctx b → ctx.success = false → ∃ i, sites i a ctx b

theorem endpoint_of_paths {{Site : Type}} {{sites : Site → Raw → Context → Raw → Prop}}
    (success : SuccessPath m e) (covers : FailureCover m e sites)
    (each : ∀ i, FailurePath m e (sites i)) : EndpointLaws m e where
  simulation := success.simulation
  onSuccess := success.preserves
  rollback := by
    intro a ctx b run failed
    obtain ⟨i, hit⟩ := covers a ctx b run failed
    exact (each i).rollback a ctx b run failed hit{on_failure}
  effects := by
    intro a ctx b run good
    cases outcome : ctx.success with
    | true => exact success.effects a ctx b run outcome good
    | false =>
      obtain ⟨i, hit⟩ := covers a ctx b run outcome
      exact (each i).effects a ctx b run outcome hit good
"""


def compile_paths(inventory, *, state_only, bindings=None, scan=None):
    """Append after invariant_induction.induction and before the independent audit."""
    require(string_list(inventory) and inventory and len(set(inventory)) == len(inventory),
            "expected unique nonempty endpoint inventory")
    require(type(state_only) is bool, "expected state or transition mode")
    inventory = sorted(inventory)
    interfaces = _interfaces(scan, inventory)
    bound = (bindings or {}).get("endpoints", {})
    require(isinstance(bound, dict) and set(bound) <= set(inventory), "unknown invariant binding endpoint")
    sections = [_prelude(state_only)]
    obligations, bindings_fields, fields, dispatch = [], [], [], []
    names = ["SrblInvariant.endpoint_of_paths"]
    for endpoint in inventory:
        suffix = endpoint_id(endpoint)
        site_type = "Sites_" + suffix
        laws = "Paths_" + suffix
        call = "call_" + suffix
        theorem = "paths_" + suffix
        ref = "SrblInvariant." + theorem
        names.append(ref)
        abi = interfaces.get(endpoint, {})
        common = dict(endpoint=endpoint, status="open", conditional_theorem=ref, abi_sha256=fingerprint(abi))
        obligations.extend([dict(common, kind="path_success"), dict(common, kind="path_coverage")])
        constructors, cases, branches = [], [], []
        sites = list(_sites(abi, bound.get(endpoint, {})))
        pin = fingerprint(dict(endpoint=endpoint, abi=abi, sites=sites))
        for site, detail in sites:
            obligations.append(dict(common, kind="path_failure", site=site, **detail,
                                    requires_relation_on_failure=not state_only))
            constructors.append(f"  | at_{site}")
            cases.append(f"  at_{site} : FailurePath m .{call} (sites .at_{site})")
            branches.append(f"  | at_{site} => exact h.at_{site}")
        site_fn = site_type + " → Raw → Context → Raw → Prop"
        sections.append(f"""
-- Path inventory SHA256 {pin}
inductive {site_type} where
{chr(10).join(constructors)}

structure {laws} (m : Semantics Raw) (sites : {site_fn}) : Prop where
  success : SuccessPath m .{call}
  covers : FailureCover m .{call} sites
{chr(10).join(cases)}

theorem {theorem} {{sites : {site_fn}}} (h : {laws} m sites) : EndpointLaws m .{call} := by
  apply endpoint_of_paths h.success h.covers
  intro i
  cases i with
{chr(10).join(branches)}
""")
        bindings_fields.append(f"  {call} : {site_fn}")
        fields.append(f"  {call} : {laws} m bindings.{call}")
        dispatch.append(f"  {call} := {theorem} h.{call}")
    sections.append(f"""
structure PathBindings (Raw : Type) where
{chr(10).join(bindings_fields)}

variable {{bindings : PathBindings Raw}}

structure PathObligations (m : Semantics Raw) (bindings : PathBindings Raw) : Prop where
  inhabited : ∃ a, m.initial a
  represented : ∀ a, m.initial a → ∃ s, m.decode a = some s
  established : ∀ a s, m.initial a → m.decode a = some s → Policy m s
{chr(10).join(fields)}

theorem obligations_of_paths (h : PathObligations m bindings) : Obligations m where
  inhabited := h.inhabited
  represented := h.represented
  established := h.established
{chr(10).join(dispatch)}

theorem history_of_paths (h : PathObligations m bindings) {{a b : Raw}} {{rs : List (Event Raw)}}
    (init : m.initial a) (runs : Runs m a rs b) : History m a rs b :=
  reachable (obligations_of_paths h) init runs

end SrblInvariant
""")
    names.extend(["SrblInvariant.obligations_of_paths", "SrblInvariant.history_of_paths"])
    return dict(lean="\n".join(sections), obligations=obligations, theorems=names, assumptions=[
        "Failure sites require faithful implementation bindings and an exhaustive cover of every failed run.",
        "All success, failure and residual paths require their own frame and resource proofs.",
    ])
