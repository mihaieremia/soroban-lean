import Phase
import GuestBound
import Outer

namespace LedgerCutoff
open SorobanLean.Host Budget LedgerRates LedgerActions LedgerIntegration LedgerPhase GuestBound
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

@[instance_reducible] private def dimEq : DecidableEq Dimension := fun ⟨l,n,p⟩ ⟨a,b,c⟩ =>
  decidable_of_iff (l = a ∧ n = b ∧ p = c) (by simp)

attribute [local instance] dimEq

private theorem installed : updated ⟨41943040,0,0⟩ 1278693 = ⟨41943040,1278693,1278693⟩ := by
  decide

private theorem ready : updated ⟨41943040,1278693,1278693⟩ 30 =
    ⟨41943040,1278723,1278723⟩ := by decide

private theorem complete : updated ⟨41943040,230131,1278723⟩ 2566 =
    ⟨41943040,232697,1278723⟩ := by decide

private theorem released (n : UInt64) :
    (entry n).refund 1048592 = state n ⟨41943040,230131,1278723⟩ := by
  apply congrArg (state n)
  change (⟨41943040,UInt64.ofNat ((1278723 : UInt64).toNat - (1048592 : UInt64).toNat),1278723⟩ : Dimension) = _
  decide

def initial (n : UInt64) := state n ⟨41943040,0,0⟩
def final (n : UInt64) := state n ⟨41943040,232697,1278723⟩
def post (events : List Event) : Answer → List Action
  | .error _ => []
  | .ok _ => events.map Action.charge

def invoke (n : UInt64) (a b c : List Event) :=
  LedgerOuter.frameModel ctx Meter.defaults (initial n)
    (a.map Action.charge) (b.map Action.charge) 1048592 (post c)

private theorem small {x : Nat} (h : x ≤ 100000000) : (UInt64.ofNat x).toNat = x :=
  UInt64.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt h (by decide : 100000000 < UInt64.size))

theorem cutoff (n : UInt64) (a b c : List Event)
    (na : a ≠ []) (nb : b ≠ []) (nc : c ≠ [])
    (ha : profile a = (true,806766,1278693))
    (hb : profile b = (true,2466,30))
    (hc : profile c = (true,16205,2566)) :
    if n.toNat ≤ 99173345 then
      invoke n a b c = (.ok (some (Value.fromU32 9999)), final (UInt64.ofNat (n.toNat + 826655)))
    else ∃ e q, invoke n a b c = (.error e, q) := by
  have A := LedgerPhase.both a n ⟨41943040,0,0⟩ 806766 1278693
    na ha (by decide) (by decide)
  unfold invoke LedgerOuter.frameModel initial
  rcases Classical.em (n.toNat + 806766 ≤ 100000000) with x | x
  · have A := A.1 x
    rw [A]
    rw [installed]
    generalize hm : UInt64.ofNat (n.toNat + 806766) = m
    have mx : m.toNat = n.toNat + 806766 := by rw [← hm]; exact small x
    have B := LedgerPhase.both b m ⟨41943040,1278693,1278693⟩ 2466 30
      nb hb (by decide) (by decide)
    by_cases y : m.toNat + 2466 ≤ 100000000
    · have B := B.1 y
      let k := UInt64.ofNat (m.toNat + 2466)
      have ky : k.toNat = m.toNat + 2466 := small y
      have middle : LedgerOuter.model ctx Meter.defaults
          (state m ⟨41943040,1278693,1278693⟩) (b.map Action.charge) (fun _ => []) =
          modeled ctx Meter.defaults (entry k) := by
        unfold LedgerOuter.model
        rw [B, ready]
        change (finish (modeled ctx Meter.defaults (entry k)).1 (.ok ()),
          (modeled ctx Meter.defaults (entry k)).2) = _
        rfl
      clear_value k
      have G : if k.toNat + 1218 ≤ 100000000 then
          modeled ctx Meter.defaults (entry k) = (.ok (some (Value.fromU32 9999)), entry (UInt64.ofNat (k.toNat + 1218)))
        else ∃ e q, modeled ctx Meter.defaults (entry k) = (.error e, q) := GuestBound.cutoff k
      by_cases z : k.toNat + 1218 ≤ 100000000
      · rw [ite_eq_left z] at G
        let l := UInt64.ofNat (k.toNat + 1218)
        have lz : l.toNat = k.toNat + 1218 := small z
        have C := LedgerPhase.both c l ⟨41943040,230131,1278723⟩ 16205 2566
          nc hc (by decide) (by decide)
        have last : ∀ status t, LedgerActions.run Meter.defaults
            (state l ⟨41943040,230131,1278723⟩) (c.map Action.charge) = (status,t) →
            LedgerActions.run Meter.defaults (entry l)
              (.refund 1048592 :: post c (.ok (some (Value.fromU32 9999)))) = (status,t) :=
          by
            intro status t h
            rw [LedgerActions.run, advance, released]
            exact h
        rw [G] at middle
        change LedgerOuter.model _ _ _ _ _ = (.ok (some (Value.fromU32 9999)), entry l) at middle
        rcases Classical.em (l.toNat + 16205 ≤ 100000000) with w | w
        · have C := C.1 w
          rw [ite_eq_left (by omega : n.toNat ≤ 99173345)]
          rw [complete] at C
          have eq := last _ _ C
          rw [show l.toNat + 16205 = n.toNat + 826655 by omega] at eq
          simp only [middle, eq]
          rfl
        · have C := C.2 w
          obtain ⟨e,q,h⟩ := C
          rw [ite_eq_right (by omega : ¬ n.toNat ≤ 99173345)]
          have eq := last _ _ h
          simp only [middle, eq]
          exact ⟨e,q,rfl⟩
      · rw [ite_eq_right z] at G
        obtain ⟨e,q,h⟩ := G
        rw [h] at middle
        rw [ite_eq_right (by omega : ¬ n.toNat ≤ 99173345)]
        simp only [middle]
        exact ⟨e,q.refund 1048592,rfl⟩
    · have B := B.2 y
      obtain ⟨e,q,h⟩ := B
      rw [ite_eq_right (by omega : ¬ n.toNat ≤ 99173345)]
      simp only [LedgerOuter.model, h]
      exact ⟨e,q.refund 1048592,rfl⟩
  · have A := A.2 x
    obtain ⟨e,q,h⟩ := A
    rw [ite_eq_right (by omega : ¬ n.toNat ≤ 99173345), h]
    exact ⟨e,q,rfl⟩

end LedgerCutoff
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerCutoff.cutoff
