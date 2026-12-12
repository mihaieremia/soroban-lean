import SorobanLean.Host.Endian
import SorobanLean.Host.Error
import SorobanLean.Host.Value
import SorobanLean.ProofAudit

/-!
Decoded projection of soroban-env-host 30.0.0, host.rs::vec_new_from_linear_memory
and host/mem_helper.rs::metered_vm_read_vals_from_linear_memory. The caller
supplies VM bytes and decoded u32 arguments. Assume an active VM frame, stable
object tables, sufficient budget for every charge and successful allocation.
Translation resolves relative handles. Integrity checking returns the decoded
value of a valid absolute word. Both callbacks must implement those contracts.
The result omits the fresh vector handle, metering and guest marshalling.
-/

namespace SorobanLean.Host.LinearMemory
open Endian Value

abbrev Translate := Word → Except HostError Word
abbrev Check := Word → Except HostError RuntimeVal

private def words : Nat → List Byte → List Word
  | 0, _ => []
  | n + 1, bytes =>
    BitVec.ofNat 64 (assembleLE (bytes.take 8)) :: words n (bytes.drop 8)

/-- Checked multiplication and addition precede slicing. The translation
    pass completes before the first integrity check. Neither pass reorders values. -/
def vecNew (memory : List Byte) (pos len : UInt32) (translate : Translate) (check : Check) :
    Except HostError RuntimeVal := do
  let size := len.toNat * 8
  if size ≥ 2^32 then throw (.hostError 8 0)
  let stop := pos.toNat + size
  if stop ≥ 2^32 then throw (.hostError 8 0)
  if stop > memory.length then throw (.hostError 1 1)
  let absolute ← (words len.toNat (memory.drop pos.toNat)).mapM translate
  let values ← absolute.mapM check
  return .vector values

theorem vecNew_bounds {memory : List Byte} {pos len : UInt32} {translate : Translate}
    {check : Check} {result : RuntimeVal}
    (ok : vecNew memory pos len translate check = .ok result) :
    pos.toNat + len.toNat * 8 < 2^32 ∧ pos.toNat + len.toNat * 8 ≤ memory.length := by
  simp only [vecNew] at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  omega

private theorem mapped_length {f : α → Except HostError β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_, _, rest⟩ := successfulBind ok
    obtain ⟨zs, tail, done⟩ := successfulBind rest
    cases done
    exact congrArg Nat.succ (ih tail)

theorem vecNew_length {memory : List Byte} {pos len : UInt32} {translate : Translate}
    {check : Check} {result : RuntimeVal}
    (ok : vecNew memory pos len translate check = .ok result) :
    ∃ values, result = .vector values ∧ values.length = len.toNat := by
  have bounds := vecNew_bounds ok
  have mul : ¬ len.toNat * 8 ≥ 2^32 := by omega
  have add : ¬ pos.toNat + len.toNat * 8 ≥ 2^32 := by omega
  have fit : ¬ pos.toNat + len.toNat * 8 > memory.length := by omega
  simp only [vecNew, mul, add, fit, ↓reduceIte] at ok
  obtain ⟨_, resolved, rest⟩ := successfulBind ok
  obtain ⟨values, valid, done⟩ := successfulBind rest
  cases done
  refine ⟨values, rfl, ?_⟩
  rw [mapped_length valid, mapped_length resolved]
  suffices ∀ n bytes, (words n bytes).length = n from this _ _
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih => intro bytes; simp [words, ih]

def encode : List Word → List Byte
  | [] => []
  | w :: ws => disassembleLE w.toNat 8 ++ encode ws

theorem encode_length (ws : List Word) : (encode ws).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [encode, ih, Nat.add_mul, Nat.add_comm]

private theorem read_encode (ws : List Word) (tail : List Byte) :
    words ws.length (encode ws ++ tail) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons, words, encode, List.append_assoc,
        List.take_left' (disassembleLE_length _ 8), List.drop_left' (disassembleLE_length _ 8),
        assemble_disassemble, Nat.mod_eq_of_lt w.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq, ih]

/-- Every checked guest encoding round-trips at any offset, regardless of
    the surrounding bytes. The two premises specify the object-table mapping. -/
theorem vecNew_roundtrip (before after : List Byte) (guest absolute : List Word)
    (values : List RuntimeVal) (translate : Translate) (check : Check)
    (fits : before.length + guest.length * 8 < 2^32)
    (resolved : guest.mapM translate = .ok absolute) (valid : absolute.mapM check = .ok values) :
    vecNew (before ++ encode guest ++ after) (UInt32.ofNat before.length)
      (UInt32.ofNat guest.length) translate check = .ok (.vector values) := by
  have pos : (UInt32.ofNat before.length).toNat = before.length :=
    UInt32.toNat_ofNat_of_lt (by change before.length < 2^32; omega)
  have len : (UInt32.ofNat guest.length).toNat = guest.length :=
    UInt32.toNat_ofNat_of_lt (by change guest.length < 2^32; omega)
  have size : ¬ guest.length * 8 ≥ 2^32 := by omega
  have stop : ¬ before.length + guest.length * 8 ≥ 2^32 := by omega
  have bound : ¬ before.length + guest.length * 8 > before.length + (guest.length * 8 + after.length) :=
    by omega
  simp only [vecNew, pos, len, size, stop, List.append_assoc, List.length_append, encode_length,
    bound, ↓reduceIte, List.drop_left, read_encode, resolved, valid, Bind.bind, Except.bind]
  rfl

/-- Mirror passes a one-element argument vector containing a canonical u32. -/
theorem vecNew_u32 (before after : List Byte) (x : BitVec 32)
    (translate : Translate) (check : Check) (fits : before.length + 8 < 2^32)
    (immediate : translate (fromU32 x) = .ok (fromU32 x))
    (valid : check (fromU32 x) = .ok (.u32 x)) :
    vecNew (before ++ encode [fromU32 x] ++ after) (UInt32.ofNat before.length)
      1 translate check = .ok (.vector [.u32 x]) := by
  apply vecNew_roundtrip before after [fromU32 x] [fromU32 x] _ translate check fits
  · simp [immediate, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · simp [valid, Bind.bind, Except.bind, Pure.pure, Except.pure]

end SorobanLean.Host.LinearMemory
#assert_module_standard_axioms
