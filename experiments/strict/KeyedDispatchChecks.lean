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

end RecordProof.Ledger.History
#assert_module_standard_axioms
