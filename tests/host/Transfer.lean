import SorobanLean.Host.Transfer

namespace TransferTests

open SorobanLean.Host.Transfer SorobanLean.Host.StrKey

def sender : Address := .account 17
def receiver : Address := .contract 17
def observer : Address := .account 18

def start : Balances := fun a =>
  if a = sender then some 100 else if a = receiver then some 20 else
  if a = observer then some 45 else none

def hook (s : Balances) : Bool := s sender == some 65 && s receiver == some 55

theorem hook_sees_staged_balances :
    ∃ t, execute start sender receiver 35 true hook = .ok t ∧
      t sender = some 65 ∧ t receiver = some 55 ∧ t observer = some 45 := by
  exact ⟨_, rfl, rfl, rfl, rfl⟩

example : transfer start sender receiver 1 false true = .error .denied := rfl
example : transfer start sender sender 0 true true = .error .sameAccount := rfl
example : transfer start sender receiver 101 true true = .error .insufficient := rfl
example : transfer start sender receiver 1 true false = .error .hookFailed := rfl

example : commit start (execute start sender receiver 10 true hook) = start := rfl

example : transfer (fun _ => some 18446744073709551615)
    sender receiver 1 true true = .error .overflow := rfl

example : commit start (transfer start sender (.contract 44) 100 true true)
    (.contract 44) = some 100 := rfl

example : commit start (transfer start (.account 99) (.contract 99) 0 true true)
    (.account 99) = some 0 := rfl

end TransferTests
#assert_module_standard_axioms
