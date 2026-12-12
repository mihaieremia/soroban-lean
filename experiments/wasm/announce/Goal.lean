import Machine
namespace Announce
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

theorem decoded : (decode pinned).isSome = true := by rfl
theorem auth_missing : decode (pinned.set 0x2d 49) = none := by rfl
theorem event_missing : decode (pinned.set 0x33 48) = none := by rfl
theorem vector_missing : decode (pinned.set 0x27 48) = none := by rfl
def available : Resources := ⟨true,true,true⟩
variable {σ : Type}
theorem concrete_witness :
    invoke pinned available author (encode 10) ⟨[], ()⟩ =
      some (.ok (2, some author, 1048576), ⟨[(topic, encode 10)], ()⟩) := by rfl
theorem unsupported (ledger : Ledger σ) :
    invoke (pinned.set 0x101 0x85) available author (encode 10) ledger = none := by rfl

theorem tag_ok (x : BitVec 32) : ((encode x &&& 255) != 4) = false := by
  simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 32
  · have h' : (4#64).getLsbD i = true → (255#64).getLsbD i = true :=
      (by decide : ∀ j : Fin 32, (4#64).getLsbD j.val = true → (255#64).getLsbD j.val = true) ⟨i,h⟩
    simp [encode, h]; grind
  · have h' : (255#64).getLsbD i = false ∧ (4#64).getLsbD i = false :=
      (by decide : ∀ j : Fin 64, ¬ j.val < 32 → (255#64).getLsbD j.val = false ∧ (4#64).getLsbD j.val = false) ⟨i,hi⟩ h
    simp [h'.1,h'.2]
theorem mask (x : BitVec 32) : encode x &&& 0xffffffff00000004 = encode x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : (32 ≤ i ∨ (4#64).getLsbD i = true) → (18446744069414584324#64).getLsbD i = true :=
    (by decide : ∀ j : Fin 64, (32 ≤ j.val ∨ (4#64).getLsbD j.val = true) → (18446744069414584324#64).getLsbD j.val = true) ⟨i,hi⟩
  simp [encode]
  grind

def ready (wrong : Bool) : Frame :=
  {sp := 1048544, base := 1048544, stack := [.i32 (if wrong then 1 else 0), .i32 0]}

theorem enter (x : BitVec 32) (r : Resources) :
    start pinned r author (encode x) = some (.ok (none, ready false)) := by
  have raw : start pinned r author (encode x) =
      some (.ok (none, ready ((encode x &&& 255) != 4))) := by rfl
  rw [raw, tag_ok]

theorem announcement (x : BitVec 32) (ledger : Ledger σ) :
    invoke pinned available author (encode x) ledger =
      some (.ok (2, some author, 1048576), ⟨ledger.events ++ [(topic, encode x)], ledger.storage⟩) := by
  unfold invoke
  rw [enter]
  conv => rhs; rw [← mask x]
  rfl

theorem unauthorized (x : BitVec 32) (ledger : Ledger σ) (v e : Bool) :
    invoke pinned ⟨false,v,e⟩ author (encode x) ledger = some (.error .unauthorized, ledger) := by
  unfold invoke
  rw [enter]
  rfl

theorem capacity (x : BitVec 32) (ledger : Ledger σ) (e : Bool) :
    invoke pinned ⟨true,false,e⟩ author (encode x) ledger = some (.error .vectorFull, ledger) ∧
    invoke pinned ⟨true,true,false⟩ author (encode x) ledger = some (.error .eventFull, ledger) := by
  constructor <;> unfold invoke <;> rw [enter] <;> rfl

theorem malformed (ledger : Ledger σ) :
    invoke pinned available 0 (encode 10) ledger = some (.error .trap, ledger) ∧
    invoke pinned available author 0 ledger = some (.error .trap, ledger) := by
  constructor <;> rfl

end Announce

#emit_soroban_theorem_type Announce.announcement
#emit_soroban_theorem_type Announce.concrete_witness
#emit_soroban_theorem_type Announce.unauthorized
#emit_soroban_theorem_type Announce.capacity
#emit_soroban_theorem_type Announce.malformed
#emit_soroban_theorem_type Announce.auth_missing
#emit_soroban_theorem_type Announce.event_missing
#emit_soroban_theorem_type Announce.vector_missing
#emit_soroban_theorem_type Announce.unsupported
#assert_module_standard_axioms
