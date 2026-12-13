"""Generate conditional induction over committed storage projections.

The compiler supplies State, Context (including success), validProjection, and invariant or
relation. The caller must instantiate the raw execution relation and discharge
the obligations for each constructor before applying these lemmas to a program.
"""

from .execution import require
from .manifest import string_list


def endpoint_id(name: str) -> str:
    """Encode the complete qualified endpoint as a safe, injective Lean suffix."""
    require(isinstance(name, str) and name.strip() and
            name.encode("utf-8", "ignore").decode("utf-8") == name, "invalid endpoint")
    return name.encode("utf-8").hex()


def induction(endpoints: list[str], *, state_only: bool) -> tuple[str, list[str]]:
    """Append inside namespace SrblInvariant. Return names for independent audits."""
    require(string_list(endpoints) and endpoints and len(set(endpoints)) == len(endpoints),
            "expected unique nonempty endpoint inventory")
    require(type(state_only) is bool, "expected state or transition mode")
    ids = [endpoint_id(name) for name in sorted(endpoints)]
    names = []
    constructors = "\n".join(f"  | call_{i}" for i in ids)
    # A missing endpoint cannot be filled with a default success branch.
    fields = "\n".join(f"  call_{i} : EndpointLaws m .call_{i}" for i in ids)
    dispatch = "\n".join(f"  | .call_{i} => h.call_{i}" for i in ids)
    policy = "(m.valid s ∧ validProjection s)" + (" ∧ invariant s" if state_only else "")
    # Failure preserves a state invariant by substitution. For a relational
    # claim, rollback alone proves nothing about the observed return or error.
    property_args = "(_s t : State) (_ctx : Context)" if state_only else "(s t : State) (ctx : Context)"
    property_expr = "invariant t" if state_only else "relation s t ctx"
    failure_field = "" if state_only else """
  onFailure : ∀ a ctx b s, m.run e a ctx b → ctx.success = false →
    m.decode a = some s → Policy m s → relation s s ctx"""
    on_failure = "hs.2" if state_only else "(h.atEndpoint e).onFailure a ctx b s run failed read hs"
    src = [f"""
inductive Endpoint where
{constructors}

structure Semantics (Raw : Type) where
  initial : Raw → Prop
  decode : Raw → Option State
  valid : State → Prop
  run : Endpoint → Raw → Context → Raw → Prop
  update : Endpoint → State → Context → State → Prop
  frame : Endpoint → Raw → Context → Raw → Prop
  cpu : Raw → Nat
  memory : Raw → Nat
  charge : Endpoint → Raw → Context → Raw → Nat × Nat

variable {{Raw : Type}}

def Policy (m : Semantics Raw) (s : State) : Prop := {policy}

def Claim {property_args} : Prop := {property_expr}

def Good (m : Semantics Raw) (a : Raw) : Prop :=
  ∃ s, m.decode a = some s ∧ Policy m s

def Frame (m : Semantics Raw) (e : Endpoint) (a : Raw) (ctx : Context) (b : Raw) : Prop :=
  m.frame e a ctx b ∧
  m.cpu b = m.cpu a + (m.charge e a ctx b).1 ∧
  m.memory b = m.memory a + (m.charge e a ctx b).2

structure EndpointLaws (m : Semantics Raw) (e : Endpoint) : Prop where
  simulation : ∀ a ctx b s, m.run e a ctx b → ctx.success = true →
    m.decode a = some s → Policy m s →
    ∃ t, m.decode b = some t ∧ m.update e s ctx t
  onSuccess : ∀ s ctx t, ctx.success = true → Policy m s →
    m.update e s ctx t → Policy m t ∧ Claim s t ctx
  rollback : ∀ a ctx b, m.run e a ctx b → ctx.success = false →
    m.decode b = m.decode a{failure_field}
  effects : ∀ a ctx b, m.run e a ctx b → Good m a → Frame m e a ctx b

structure Obligations (m : Semantics Raw) : Prop where
  inhabited : ∃ a, m.initial a
  represented : ∀ a, m.initial a → ∃ s, m.decode a = some s
  established : ∀ a s, m.initial a → m.decode a = some s → Policy m s
{fields}

variable {{m : Semantics Raw}}

theorem Obligations.atEndpoint (h : Obligations m) : (e : Endpoint) → EndpointLaws m e
{dispatch}

def Checked (m : Semantics Raw) (e : Endpoint) (a : Raw) (ctx : Context) (b : Raw) : Prop :=
  Frame m e a ctx b ∧
  ∃ s t, m.decode a = some s ∧ Policy m s ∧ m.decode b = some t ∧ Policy m t ∧
    Claim s t ctx ∧ (ctx.success = false → t = s)
"""]

    def emit(name, body):
        names.append("SrblInvariant." + name)
        src.append(f"theorem {name} {body}\n")

    names.append("SrblInvariant.Obligations.atEndpoint")
    emit("initialization", """(h : Obligations m) {a : Raw} (init : m.initial a) : Good m a := by
  obtain ⟨s, read⟩ := h.represented a init
  exact ⟨s, read, h.established a s init read⟩""")
    emit("representation", """(h : Obligations m) : ∃ a s, m.initial a ∧ m.decode a = some s ∧ Policy m s := by
  obtain ⟨a, init⟩ := h.inhabited
  obtain ⟨s, read, hs⟩ := initialization h init
  exact ⟨a, s, init, read, hs⟩""")
    emit("storage_validity", """{a : Raw} {s : State} (good : Good m a) (read : m.decode a = some s) :
    m.valid s ∧ validProjection s := by
  obtain ⟨t, ht, ok⟩ := good
  have eq := Option.some.inj (read.symm.trans ht)
  subst t
  exact """ + ("ok.1" if state_only else "ok"))
    emit("step", f"""(h : Obligations m) {{e : Endpoint}} {{a b : Raw}} {{ctx : Context}}
    (run : m.run e a ctx b) (good : Good m a) : Checked m e a ctx b := by
  refine ⟨(h.atEndpoint e).effects a ctx b run good, ?_⟩
  obtain ⟨s, read, hs⟩ := good
  cases failed : ctx.success with
  | false =>
    have rollback := (h.atEndpoint e).rollback a ctx b run failed
    exact ⟨s, s, read, hs, rollback.trans read, hs, {on_failure}, fun _ => rfl⟩
  | true =>
    obtain ⟨t, written, update⟩ := (h.atEndpoint e).simulation a ctx b s run failed read hs
    obtain ⟨ht, post⟩ := (h.atEndpoint e).onSuccess s ctx t failed hs update
    exact ⟨s, t, read, hs, written, ht, post, fun f => by simp at f⟩""")
    for i in ids:
        base = f"""(h : Obligations m) {{a b : Raw}} {{ctx : Context}}
    (run : m.run .call_{i} a ctx b) (good : Good m a)"""
        emit("success_" + i, base + f""" (ok : ctx.success = true) :
    ∃ s t, m.decode a = some s ∧ m.decode b = some t ∧ m.update .call_{i} s ctx t ∧
      Policy m t ∧ Claim s t ctx := by
  obtain ⟨s, read, hs⟩ := good
  obtain ⟨t, written, update⟩ := h.call_{i}.simulation a ctx b s run ok read hs
  exact ⟨s, t, read, written, update, h.call_{i}.onSuccess s ctx t ok hs update⟩""")
        emit("failure_" + i, base + """ (failed : ctx.success = false) :
    m.decode b = m.decode a ∧ Good m b ∧ ∃ s, m.decode a = some s ∧ Claim s s ctx := by
  obtain ⟨_, s, t, read, _, written, ht, post, same⟩ := step h run good
  have eq := same failed
  subst t
  exact ⟨written.trans read.symm, ⟨s, written, ht⟩, s, read, post⟩""")
        emit("frame_" + i, base + f""" :
    Frame m .call_{i} a ctx b := (step h run good).1""")

    src.append("""
structure Event (Raw : Type) where
  endpoint : Endpoint
  pre : Raw
  ctx : Context
  post : Raw

inductive Runs (m : Semantics Raw) : Raw → List (Event Raw) → Raw → Prop where
  | nil (a) : Runs m a [] a
  | cons {r : Event Raw} {rs b} : m.run r.endpoint r.pre r.ctx r.post →
      Runs m r.post rs b → Runs m r.pre (r :: rs) b

def History (m : Semantics Raw) (a : Raw) (rs : List (Event Raw)) (b : Raw) : Prop :=
  Good m b ∧
  (∀ r ∈ rs, Checked m r.endpoint r.pre r.ctx r.post) ∧
  m.cpu b = m.cpu a + (rs.map fun r => (m.charge r.endpoint r.pre r.ctx r.post).1).sum ∧
  m.memory b = m.memory a + (rs.map fun r => (m.charge r.endpoint r.pre r.ctx r.post).2).sum
""")
    emit("history", """(h : Obligations m) {a b : Raw} {rs : List (Event Raw)}
    (runs : Runs m a rs b) (good : Good m a) : History m a rs b := by
  induction runs with
  | nil => simp [History, good]
  | @cons r rs b first _ ih =>
    have checked := step h first good
    obtain ⟨s, t, _, _, written, ht, _⟩ := checked.2
    obtain ⟨last, each, cpu, memory⟩ := ih ⟨t, written, ht⟩
    refine ⟨last, ?_, ?_, ?_⟩
    · intro x member
      rcases List.mem_cons.mp member with eq | tail
      · exact eq.symm ▸ checked
      · exact each x tail
    · rw [cpu, checked.1.2.1, List.map_cons, List.sum_cons, Nat.add_assoc]
    · rw [memory, checked.1.2.2, List.map_cons, List.sum_cons, Nat.add_assoc]""")
    emit("reachable", """(h : Obligations m) {a b : Raw} {rs : List (Event Raw)}
    (init : m.initial a) (runs : Runs m a rs b) : History m a rs b :=
  history h runs (initialization h init)""")
    # Reachability is separate from preservation. It requires a realized
    # execution for each endpoint, but never presupposes both outcome classes.
    src.append("""
def Witnessed (m : Semantics Raw) : Prop :=
  ∀ e : Endpoint, ∃ a rs b r, m.initial a ∧ Runs m a rs b ∧ r ∈ rs ∧ r.endpoint = e
""")
    emit("coverage", """(h : Obligations m) (w : Witnessed m) (e : Endpoint) :
    ∃ a rs b r, m.initial a ∧ Runs m a rs b ∧ r ∈ rs ∧ r.endpoint = e ∧
      History m a rs b ∧ Checked m e r.pre r.ctx r.post := by
  obtain ⟨a, rs, b, r, init, runs, member, endpoint⟩ := w e
  have trace := reachable h init runs
  have checked := trace.2.1 r member
  rw [endpoint] at checked
  exact ⟨a, rs, b, r, init, runs, member, endpoint, trace, checked⟩""")
    return "\n".join(src), names
