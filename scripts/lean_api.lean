import SorobanLean
import SorobanLeanAeneas

open Lean Elab Command
open SorobanLean.Host Aeneas Aeneas.Std Result

-- Exercise downstream use of instances and syntax beyond the module defining them.
#synth DecidableEq RuntimeVal
#synth DecidableEq (Storage.Slot Auth.ContractId RuntimeVal)

theorem test_unwrap (x y z : Std.I128) (h : (do let s ← x + y; massert (0 ≤ s.val); ok s) = ok z) :
    0 ≤ z.val ∧ z.val = x.val + y.val := by
  aeneas_unwrap_step at h
  aeneas_unwrap
  omega

theorem test_frame (c : Auth.ContractId) (x y : RuntimeVal) :
    (⟨c, .instance, x⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨c, .persistent, y⟩ := by
  soroban_frame

theorem test_witness : SacContractBalance.Fits 250000 := by soroban_witness

theorem test_rollback (n : Int) (h : n ≤ 0) :
    (if n ≤ 0 then Except.error (.contractError 11) else Except.ok n : Except HostError Int) =
      .error (.contractError 11) := by
  soroban_rollback [h]

#assert_module_standard_axioms
#assert_standard_axioms SorobanLean
#assert_standard_axioms SorobanLeanAeneas

set_option maxHeartbeats 0 in
run_cmd do
  let header := (← getEnv).header
  for mod in header.moduleNames, data in header.moduleData do
    unless (`SorobanLean).isPrefixOf mod || (`SorobanLeanAeneas).isPrefixOf mod do continue
    let imports := data.imports.map (·.module.toString)
    IO.println ("IMPORTS " ++ (toJson (mod.toString, imports)).compress)
    for info in data.constants do
      if isPrivateName info.name || info.name.isInternalDetail then continue
      IO.println ("TYPE " ++ (toJson (info.name.toString, toString info.type)).compress)
