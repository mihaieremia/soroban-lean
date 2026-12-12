import StorageContractProof
import SorobanLean.Host.ScValEncode

namespace Storage30
open Aeneas Aeneas.Std Result SorobanLean.Host SorobanLeanAeneas
open storage_contract_aeneas StorageContractProof

abbrev Bytes := List UInt8
abbrev Sample := Std.U32 × Bytes × Bytes × Bytes

def wire (v : RuntimeVal) : Bytes := (ScValEncode.encode v).data.toList

def Encoded (sample : Sample) : Prop :=
  wire .void = sample.2.1 ∧ wire (.u32 sample.1.bv) = sample.2.2.1 ∧
  wire (.u32 sample.1.bv) = sample.2.2.2

/-- Each modeled state feeds the next public write. Each read is on the committed state. -/
inductive Matches : EnvState → List Sample → Prop where
  | nil (s) : Matches s []
  | cons {s t : EnvState} {v : Std.U32} {status stored read : Bytes} {rest : List Sample}
      (publicWrite : LimitContract.set_limit s v = ok ())
      (commit : HostBridge.runAtomic runSet s v = (ok (), t))
      (cell : limitSlotValue t = some (.u32 v.bv))
      (publicRead : LimitContract.get_limit t = ok (some v))
      (bytes : Encoded (v, status, stored, read))
      (tail : Matches t rest) : Matches s ((v, status, stored, read) :: rest)

/-- The input rows are observations, with no premise about execution of Wasm. -/
theorem match_of_bytes (rows : List Sample) (encoded : ∀ row ∈ rows, Encoded row)
    (s : EnvState) (writable : ∀ slot, s.ctx.storage.footprint slot = some .readWrite) :
    Matches s rows := by
  induction rows generalizing s with
  | nil => exact .nil _
  | cons sample rest ih =>
    obtain ⟨v, status, stored, read⟩ := sample
    obtain ⟨t, core⟩ := set_core_can_succeed s v writable
    obtain ⟨commit, getter⟩ := atomic_set_commits_and_next_reads s t v core
    have publicWrite := public_set_succeeds_of_core s t v core
    rw [set_core_eq_host] at core
    obtain ⟨_, set, rfl⟩ := HostBridge.liftStorageError_env_ok core
    rw [List.forall_mem_cons] at encoded
    exact .cons publicWrite commit (Storage.put_contract_data_effect _ _ _ _ _ _ set).1
      getter encoded.1 (ih encoded.2 _ writable)

end Storage30

#emit_soroban_theorem_type Storage30.match_of_bytes
#assert_module_standard_axioms
