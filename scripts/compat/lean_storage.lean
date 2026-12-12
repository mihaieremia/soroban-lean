import SorobanLean.ProofAudit
import SorobanLeanAeneas.ConcreteWitness

open Lean Aeneas.Std.Result
open SorobanLean.Host SorobanLean.SDK SorobanLeanAeneas

run_cmd do
  for mod in (← getEnv).header.moduleNames do
    if (`SorobanLean.OpenZeppelin).isPrefixOf mod then
      throwError "storage consumer unexpectedly imports {mod}"

theorem storage_write_read (env : EnvState) (codec : Storage.Codec Unit RuntimeVal UInt32 RuntimeVal HostError)
    (value : UInt32) (writable : ∀ slot, env.ctx.storage.footprint slot = some .readWrite)
    (roundtrip : codec.decodeValue (codec.encodeValue value) = .ok value) :
    ∃ next, HostBridge.storageSet env .persistent codec () value = ok next ∧
      HostBridge.storageGet next .persistent codec () = ok (some value) := by
  have written := (ConcreteWitness.storageSet_ok env .persistent codec () value writable).1
  exact ⟨_, written, HostBridge.storageGet_after_set written roundtrip⟩

#assert_module_standard_axioms
