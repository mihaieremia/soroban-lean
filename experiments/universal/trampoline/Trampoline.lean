import Wrapped

namespace X3Trampoline

abbrev Bits := BitVec 64
abbrev Callback (C S T : Type) := C → S → Except T Bits × S
abbrev Outcome (S T : Type) := Except T Unit × S × List Bits
variable {K I C S T : Type}

def eligible (contract ledger : Nat) : Bool :=
  (lower.all fun n => decide (n ≤ contract ∧ n ≤ ledger)) &&
  (upper.all fun n => decide (contract ≤ n ∧ ledger ≤ n))

theorem all_protocols (contract ledger : Nat) : eligible contract ledger = true := rfl

inductive Failure where
  | protocol | duplicate | missing | mismatch

/-- Slot-local observation of the two registration paths and process_import.
    Other slots must succeed. The right branch stores the callback itself. -/
def resolve (cb : Callback C S T) (contract ledger : Nat)
    (maximal requested occupied : Bool) (params results : List String) :
    Except Failure (Callback C S T) :=
  if requested && !eligible contract ledger then .error .protocol
  else if maximal || requested then
    if occupied then .error .duplicate
    else if params != List.replicate guestArgs "i64" || results != resultTypes then
      .error .mismatch
    else .ok cb
  else .error .missing

theorem linked (cb : Callback C S T) (contract ledger : Nat) (maximal : Bool) :
    resolve cb contract ledger maximal true false [] ["i64"] = .ok cb := by
  cases maximal <;> rfl

theorem mismatch (cb : Callback C S T) (contract ledger : Nat) (maximal : Bool)
    (p r : List String) (bad : p ≠ [] ∨ r ≠ ["i64"]) :
    resolve cb contract ledger maximal true false p r = .error .mismatch := by
  simp [resolve, all_protocols, guestArgs, resultTypes, bad]

theorem duplicate (cb : Callback C S T) (contract ledger : Nat) (maximal : Bool) :
    resolve cb contract ledger maximal true true [] ["i64"] = .error .duplicate := by
  cases maximal <;> rfl

theorem omitted (cb : Callback C S T) (contract ledger : Nat) :
    resolve cb contract ledger false false false [] ["i64"] = .error .missing := rfl

/-- Encode the singleton signed i64 tuple using its underlying bit pattern. -/
def encode (results : Bits × Unit) : Vector Bits resultTypes.length := #v[results.1]

def decode (_ : Vector Bits guestArgs) : Unit := ()

/-- Guest path only. The allocated result buffer is absent from the live stack
    after a trap. The host state remains the callback's actual post-state. -/
def invoke (cb : Callback C S T) (mk : K → Option I → C) (ctx : K) (guest : I)
    (initial : S) (stack : List Bits) (maximum : Nat) (overflow : T) : Outcome S T :=
  let n := max guestArgs resultTypes.length
  if stack.length + n ≤ maximum then
    let reserved := stack ++ List.replicate (resultTypes.length - guestArgs) (0 : Bits)
    let () := decode #v[]
    let caller := mk ctx (if guestInstance then some guest else none)
    match cb caller initial with
    | (.ok bits, post) => (.ok (), post, reserved.take stack.length ++ (encode (bits, ())).toList)
    | (.error trap, post) =>
      let restored := if dropOnTrap then reserved.take stack.length else reserved
      (.error trap, post, restored)
  else (.error overflow, initial, stack)

variable (cb : Callback C S T) (mk : K → Option I → C) (ctx : K) (guest : I)
    (initial : S) (stack : List Bits) (maximum : Nat) (overflow : T)

theorem success (post : S) (bits : Bits) (space : stack.length < maximum)
    (h : cb (mk ctx (some guest)) initial = (.ok bits, post)) :
    invoke cb mk ctx guest initial stack maximum overflow = (.ok (), post, stack ++ [bits]) := by
  simp [invoke, guestArgs, resultTypes, guestInstance, encode, Nat.lt_iff_add_one_le.mp space, h]

theorem trap (post : S) (err : T) (space : stack.length < maximum)
    (h : cb (mk ctx (some guest)) initial = (.error err, post)) :
    invoke cb mk ctx guest initial stack maximum overflow = (.error err, post, stack) := by
  simp [invoke, guestArgs, resultTypes, guestInstance, dropOnTrap, Nat.lt_iff_add_one_le.mp space, h]

theorem full (h : maximum ≤ stack.length) :
    invoke cb mk ctx guest initial stack maximum overflow = (.error overflow, initial, stack) := by
  simp [invoke, guestArgs, resultTypes, Nat.not_le_of_lt (Nat.lt_succ_of_le h)]

end X3Trampoline
#assert_module_standard_axioms
#emit_soroban_theorem_type X3Trampoline.all_protocols
#emit_soroban_theorem_type X3Trampoline.linked
#emit_soroban_theorem_type X3Trampoline.mismatch
#emit_soroban_theorem_type X3Trampoline.duplicate
#emit_soroban_theorem_type X3Trampoline.omitted
#emit_soroban_theorem_type X3Trampoline.success
#emit_soroban_theorem_type X3Trampoline.trap
#emit_soroban_theorem_type X3Trampoline.full
