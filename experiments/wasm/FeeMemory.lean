import FeeModule

namespace FeeExport
open FeeWords

abbrev Memory := Nat → Fin 256
abbrev Pair := Word × Word
abbrev limit := 16 * 65536
abbrev frame := limit - 32

def byte (x : Nat) : Nat → Fin 256
  | 0 => ⟨x % 256, Nat.mod_lt _ (by decide)⟩
  | n+1 => byte (x / 256) n

def little : Nat → (Nat → Fin 256) → Nat
  | 0, _ => 0
  | n+1, f => (f 0).val + 256 * little n (fun i => f (i+1))

theorem roundtrip (n x : Nat) (h : x < 256^n) : little n (byte x) = x := by
  induction n generalizing x with
  | zero => simp at h; simp [little, h]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    change x % 256 + 256 * little n (byte (x / 256)) = x
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr h), Nat.mod_add_div]

def store (m : Memory) (p : Nat) (v : Word) : Memory :=
  fun i => if p ≤ i ∧ i < p + 8 then byte v.toNat (i-p) else m i

def load (m : Memory) (p : Nat) : Word :=
  BitVec.ofNat 64 (little 8 (fun i => m (p+i)))

def written (m : Memory) (pair : Pair) : Memory :=
  store (store m (frame+16) pair.2) (frame+8) pair.1

theorem outside (m : Memory) (pair : Pair) (i : Nat)
    (h : i < frame + 8 ∨ frame + 24 ≤ i) : written m pair i = m i := by
  have h8 : ¬ (frame + 8 ≤ i ∧ i < frame + 8 + 8) := by omega
  have h16 : ¬ (frame + 16 ≤ i ∧ i < frame + 16 + 8) := by omega
  simp only [written, store, ite_eq_right h8, ite_eq_right h16]

theorem loaded (m : Memory) (pair : Pair) :
    (load (written m pair) (frame+8), load (written m pair) (frame+16)) = pair := by
  have word (w : Word) : BitVec.ofNat 64 (little 8 (byte w.toNat)) = w := by
    rw [roundtrip 8 _ w.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact Prod.ext (word pair.1) (word pair.2)

structure World (σ : Type) where
  application : σ
  memory : Memory
  sp : BitVec 32
  vector : Option Pair

def initial (app : σ) (mem : Memory) : World σ :=
  ⟨app, mem, BitVec.ofNat 32 limit, none⟩

def completed (app : σ) (mem : Memory) (pair : Pair) : World σ :=
  ⟨app, written mem pair, BitVec.ofNat 32 limit, some pair⟩

-- Model a fresh host vector object at relative index zero.
def handle : Word := 75

def newVector (w : World σ) (address count : Word) : Option (World σ × Word) := do
  let p := (address >>> 32).toNat
  guard (address = tag (address >>> 32) ∧ count = tag 2 ∧ p + 16 ≤ limit)
  guard w.vector.isNone
  let pair := (load w.memory p, load w.memory (p+8))
  pure ({w with vector := some pair}, handle)

end FeeExport

#assert_module_standard_axioms
