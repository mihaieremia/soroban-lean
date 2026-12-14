"""Canonical runtime-value dispatch for the selected decoded writer family."""
from .storage_transition import identifier, require


def generate(writers, codecs, params, args):
    encoders, branches, seen = [], [], set()
    for i, writer in enumerate(writers):
        name = identifier(writer["endpoint"].split("::")[-1])
        require(name not in seen, "duplicate writer method")
        seen.add(name)
        slots = range(len(writer.get("inputs", [])))
        abi = [codecs["abi_codecs"][f"{name}::input:{j}"] for j in slots]
        fields = "".join(f" a{j}" for j in slots)
        encoded = ", ".join(f"{codec}.encode a{j}" for j, codec in enumerate(abi))
        encoders.append(f'  | .call{i}{fields} => ⟨id, "{name}", [{encoded}]⟩')
        raw = ", ".join(f"w{j}" for j in slots)
        branch = [f'  if target.function = "{name}" then', '    match target.args with',
                  f'    | [{raw}] =>']
        for j, codec in enumerate(abi):
            pad = "      " + "  " * j
            branch.extend([f"{pad}match {codec}.decode w{j} with", f"{pad}| .error _ => none",
                           f"{pad}| .ok a{j} =>"])
        branch.extend(["      " + "  " * len(abi) + f"some (.call{i}{fields})", "    | _ => none", "  else"])
        branches.extend(branch)
    return f"""
def encodeCall (id : Auth.ContractId) : Call → Auth.Invocation RuntimeVal
{chr(10).join(encoders)}

def parseCall (target : Auth.Invocation RuntimeVal) : Option Call :=
{chr(10).join(branches)}
  none

def resolve (id : Auth.ContractId) (target : Auth.Invocation RuntimeVal) : Option Call :=
  match parseCall target with
  | none => none
  | some a => if encodeCall id a = target then some a else none

theorem dispatch_roundtrip (id : Auth.ContractId) (a : Call) :
    resolve id (encodeCall id a) = some a := by
  cases a <;> simp [resolve, parseCall, encodeCall, ValCodec.roundtrip]

theorem dispatch_exact (id : Auth.ContractId) (target : Auth.Invocation RuntimeVal) (a : Call) :
    resolve id target = some a ↔ encodeCall id a = target := by
  constructor
  · intro ok
    unfold resolve at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok
        assumption
      · cases ok
  · rintro rfl
    exact dispatch_roundtrip id a

def dispatched (target : Auth.Invocation RuntimeVal) (recover : Bool) (a : Call) : External :=
  ⟨target, fun child => do
    action child a
    pure .void, recover⟩

def runResolved (ctx : Context) (id : Auth.ContractId) (target : Auth.Invocation RuntimeVal)
    (recover : Bool) (s : State) : Option Response × State :=
  match resolve id target with
  | none => (none, s)
  | some a =>
    let (r, t) := runTx ((dispatched target recover a).action ctx) s
    (some r, t)

theorem dispatch_rejected (ctx : Context) (id : Auth.ContractId) (target : Auth.Invocation RuntimeVal)
    (recover : Bool) (s : State) (bad : ∀ a, encodeCall id a ≠ target) :
    runResolved ctx id target recover s = (none, s) := by
  unfold runResolved
  split
  · rfl
  · rename_i a ha
    exact False.elim (bad a ((dispatch_exact id target a).mp ha))

theorem dispatch_bound (ctx : Context){params} (id : Auth.ContractId) (targetCall : Auth.Invocation RuntimeVal)
    (recover : Bool) (s : State) (a : Call) (ok : resolve id targetCall = some a) :
    runResolved ctx id targetCall recover s =
      let (r, t) := runTx ((foreign ctx{args} (targetCall, recover, a)).action ctx) s
      (some r, t) := by
  rw [runResolved, ok]
  cases a <;> rfl

theorem dispatch_frame (ctx : Context){params} (id : Auth.ContractId) (targetCall : Auth.Invocation RuntimeVal)
    (recover : Bool) (s : State) (apart : ctx.storage.currentContract ≠ id) :
    (runResolved ctx id targetCall recover s).2.store (target ctx{args}).slot =
      s.store (target ctx{args}).slot := by
  cases h : resolve id targetCall with
  | none => rw [runResolved, h]
  | some a =>
    have eq := (dispatch_exact id targetCall a).mp h
    have ne : ctx.storage.currentContract ≠ targetCall.contract := by
      rw [← eq]
      cases a <;> exact apart
    rw [dispatch_bound ctx{args} id targetCall recover s a h]
    exact external_slot (target ctx{args}) _ (foreign_frame _ targetCall recover _ _ ne) s

structure Resolved (id : Auth.ContractId) where
  invocation : Auth.Invocation RuntimeVal
  recover : Bool
  writer : Call
  checked : resolve id invocation = some writer

def Resolved.dispatch {{id : Auth.ContractId}} (r : Resolved id) : External :=
  dispatched r.invocation r.recover r.writer

theorem dispatch_history (ctx : Context){params} (id : Auth.ContractId)
    (apart : ctx.storage.currentContract ≠ id)
    (xs : Script Call (Resolved id) _) (s : State) :
    let (rs, t) := executeScript (target ctx{args}) (action ctx) Resolved.dispatch (operation ctx{args}) xs s
    agrees (target ctx{args}) (edit ctx{args}) rs ((target ctx{args}).read s) ((target ctx{args}).read t) := by
  apply adaptive_calls
  intro r
  obtain ⟨inv, recover, a, ok⟩ := r
  have eq := (dispatch_exact id inv a).mp ok
  have ne : ctx.storage.currentContract ≠ inv.contract := by
    rw [← eq]
    cases a <;> exact apart
  have frame := foreign_frame (target ctx{args}) inv recover (target ctx{args}) (edit ctx{args} a) ne
  cases a <;> exact frame
"""
