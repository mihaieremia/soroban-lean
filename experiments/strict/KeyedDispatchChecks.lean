-- Append to the generated position proof for KeyedStorage.rs.
namespace RecordProof.Ledger.History
open SorobanLean.Host SorobanLean.Host.LedgerState SrblTypes

example (id : Auth.ContractId) (owner : Domain F_save.input_0) (p : T_Position) :
    resolve id ⟨id, "save", [F_save.input_0.encode owner, T_Position.codec.encode p]⟩ =
      some (.call2 owner p) :=
  dispatch_roundtrip id (.call2 owner p)

example (id : Auth.ContractId) (owner : Domain F_save.input_0) (p : T_Position) :
    resolve id ⟨id, "replace", [T_Position.codec.encode p, F_save.input_0.encode owner]⟩ =
      some (.call1 p owner) :=
  dispatch_roundtrip id (.call1 p owner)

example (ctx : Context) (id other : Auth.ContractId) (different : id ≠ other)
    (fn : String) (args : List RuntimeVal) (recover : Bool) (s : State) :
    runResolved ctx id ⟨other, fn, args⟩ recover s = (none, s) := by
  apply dispatch_rejected
  intro a eq
  apply different
  cases a <;> exact congrArg Auth.Invocation.contract eq

example (ctx : Context) (id : Auth.ContractId) (args : List RuntimeVal) (recover : Bool) (s : State) :
    runResolved ctx id ⟨id, "unknown", args⟩ recover s = (none, s) := by
  rfl

example (ctx : Context) (id : Auth.ContractId) (arg : RuntimeVal) (recover : Bool) (s : State) :
    runResolved ctx id ⟨id, "save", [arg]⟩ recover s = (none, s) := by
  rfl

example (ctx : Context) (id : Auth.ContractId) (arg : RuntimeVal) (recover : Bool) (s : State) :
    runResolved ctx id ⟨id, "save", [.void, arg]⟩ recover s = (none, s) := by
  rfl

example (ctx : Context) (id : Auth.ContractId) (owner : Domain F_save.input_0) (p : T_Position)
    (recover : Bool) (s : State) :
    runResolved ctx id ⟨id, "save", [T_Position.codec.encode p, F_save.input_0.encode owner]⟩ recover s =
      (none, s) := by
  rfl

open SorobanLean.SDK.PinnedDispatch

example (ctx : Context) (owner : Domain F_save.input_0) (targetCall : Dispatch.Target)
    (recover : Bool) (s : State)
    (absent : s.contractTtl (ContractTtl.slot (.code artifactHash)) = none) :
    runInstalled ctx owner targetCall recover s = (none, s) := by
  apply installed_rejected
  left
  cases h : installed ctx s targetCall.contract artifactHash with
  | false => rfl
  | true =>
    obtain ⟨_, bytes, ttl, found, _⟩ := (installed_iff _ _ _ _).mp h
    rw [absent] at found
    cases found

example (ctx : Context) (owner : Domain F_save.input_0) (targetCall : Dispatch.Target)
    (recover : Bool) (s : State) (code : ByteArray) (deadline : Option UInt32)
    (found : s.contractTtl (ContractTtl.slot (.code artifactHash)) =
      some ⟨.wasmBytes code, deadline⟩)
    (changed : codeHash code ≠ artifactHash) :
    runInstalled ctx owner targetCall recover s = (none, s) := by
  apply installed_rejected
  left
  cases h : installed ctx s targetCall.contract artifactHash with
  | false => rfl
  | true =>
    obtain ⟨_, bytes, ttl, loaded, digest⟩ := (installed_iff _ _ _ _).mp h
    rw [found] at loaded
    cases loaded
    contradiction

open SorobanLean.SDK.PinnedDispatch.History

-- A previously admitted deployment must not authorize later attempts.
example (owner : Domain F_save.input_0) (s changed : Snapshot) (a : Call)
    (admitted : installed s.ctx s.state s.ctx.contractId artifactHash = true)
    (stale : installed changed.ctx changed.state changed.ctx.contractId artifactHash = false)
    (i : Dispatch.Target) (target : i.contract = changed.ctx.contractId)
    (recover : Bool) :
    let program : Script Call T_Position :=
      .send .query fun _ => .boundary (fun _ => changed)
        (.send (.write a) fun _ => .send (.external i recover) fun _ => .send .query fun _ => .done)
    let (r, t) := runTx (operation s.ctx owner) s.state
    execute (installedStep owner) program s =
      ([.call .query (.query r), .boundary ⟨s.ctx, t⟩ changed,
        .call (.write a) .rejected, .call (.external i recover) .rejected,
        .call .query .rejected], changed) := by
  have refused := installed_rejected changed.ctx owner i recover changed.state
    (.inl (by rw [target]; exact stale))
  simp only [execute, installedStep, runStep, admitted, stale, refused, ite_true, Bool.false_eq_true, ite_false]

-- Rejection does not prevent a later call after a fresh admitted snapshot.
example (owner : Domain F_save.input_0) (s restored : Snapshot) (a : Call)
    (stale : installed s.ctx s.state s.ctx.contractId artifactHash = false)
    (admitted : installed restored.ctx restored.state restored.ctx.contractId artifactHash = true) :
    let program : Script Call T_Position :=
      .send (.write a) fun _ => .boundary (fun _ => restored) (.send .query fun _ => .done)
    let (r, t) := runTx (operation restored.ctx owner) restored.state
    execute (installedStep owner) program s =
      ([.call (.write a) .rejected, .boundary s restored, .call .query (.query r)], ⟨restored.ctx, t⟩) := by
  simp only [execute, installedStep, runStep, admitted, stale, ite_true, Bool.false_eq_true, ite_false]

end RecordProof.Ledger.History
#assert_module_standard_axioms
