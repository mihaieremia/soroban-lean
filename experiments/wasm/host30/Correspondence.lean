import FeeGoal
import SorobanLean.Host.ScValEncode

namespace Host30
open Aeneas Aeneas.Std FeeExport SorobanLean.Host

/-- External bytes are the complete ScVal XDR returned by the host, not guest handles. -/
def wire (net charged : BitVec 32) : List UInt8 :=
  (ScValEncode.encode (.vector [.u32 net, .u32 charged])).data.toList

def Matches (amount requested : U32) (output : List UInt8) : Prop :=
  ∃ (net charged : U32) (after : World Unit),
    invoke pinned fresh (FeeWords.encode amount) (FeeWords.encode requested) =
      some (75, after) ∧
    after.vector = some (FeeWords.encode net, FeeWords.encode charged) ∧
    charged.val = min amount.val requested.val ∧ net.val + charged.val = amount.val ∧
    wire net.bv charged.bv = output

/-- A sufficient check for a supplied observation. No assumption about an implementation
    of the interpreter or the host occurs in the proof. -/
theorem match_of_bytes (amount requested : U32) (output : List UInt8)
    (bytes : wire (BitVec.ofNat 32 (amount.val - min amount.val requested.val))
      (BitVec.ofNat 32 (min amount.val requested.val)) = output) :
    Matches amount requested output := by
  obtain ⟨net, charged, after, run, vector, cap, sum, _⟩ :=
    fee_export_observation () (fun _ => 0) amount requested
  refine ⟨net, charged, after, run, vector, cap, sum, ?_⟩
  rw [← cap, ← sum, Nat.add_sub_cancel] at bytes
  change wire (BitVec.ofNat 32 net.bv.toNat) (BitVec.ofNat 32 charged.bv.toNat) = output at bytes
  simpa using bytes

end Host30

#emit_soroban_theorem_type Host30.match_of_bytes
#assert_module_standard_axioms
