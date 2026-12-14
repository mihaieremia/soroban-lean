-- Append only to the position_limits fixture's generated getter.
namespace RecordProof.Ledger.History
open SorobanLean.Host SorobanLean.Host.LedgerState SrblTypes

example : policy (.ok (some ⟨0, 4294967295⟩)) := by
  change (0 : BitVec 128).toInt ≥ 0 ∧ Int.ofNat (4294967295 : UInt64).toNat ≤ 4294967295
  decide

example : ¬ policy (.ok (some ⟨-1, 0⟩)) := by
  intro valid
  have wrong : (-1 : BitVec 128).toInt ≥ 0 := valid.1
  exact (by decide : ¬ (-1 : BitVec 128).toInt ≥ 0) wrong

example : ¬ policy (.ok (some ⟨0, 4294967296⟩)) := by
  intro valid
  have wrong : Int.ofNat (4294967296 : UInt64).toNat ≤ 4294967295 := valid.2
  exact (by decide : ¬ Int.ofNat (4294967296 : UInt64).toNat ≤ 4294967295) wrong

example (e : HostError) : ¬ policy (.error e) := fun h => h
example : ¬ policy (.ok none) := fun h => h

example (ctx : Context) (owner : Domain F_save.input_0) (s t : State)
    (ok : runTx (Writer0.operation ctx owner) s = (.ok (), t)) :
    ¬ policy ((target ctx owner).read t) :=
  (policy_writer_0 ctx owner owner s t rfl ok).mp

end RecordProof.Ledger.History
#assert_module_standard_axioms
