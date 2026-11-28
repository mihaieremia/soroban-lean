import Std

namespace SorobanLean.Wasm.Memory

/-!
Operand semantics for integer memory accesses and bulk operations on Wasm32's linear memory.
The VM supplies the decoded offset, validated access width, and initial memory. Page allocation,
segment validation, memory declarations, and metering are separate.
-/

abbrev Byte := BitVec 8
abbrev LinearMemory := Array Byte

inductive Trap where
  | outOfBounds
  deriving DecidableEq, Repr

/-- Effective addresses use mathematical addition, as a 32-bit sum may overflow. -/
def effectiveAddress (address offset : BitVec 32) : Nat :=
  address.toNat + offset.toNat

/-- The initial memory slice is also used for overlap-safe bulk copies. -/
def readBytes (memory : LinearMemory) (start count : Nat) : List Byte :=
  (memory.extract start (start + count)).toList

def writeBytes (memory : LinearMemory) (start : Nat) : List Byte → LinearMemory
  | [] => memory
  | byte :: bytes => writeBytes (memory.setIfInBounds start byte) (start + 1) bytes

def assembleLE : List Byte → Nat
  | [] => 0
  | byte :: bytes => byte.toNat + 256 * assembleLE bytes

def disassembleLE (value : Nat) : Nat → List Byte
  | 0 => []
  | count + 1 => BitVec.ofNat 8 value :: disassembleLE (value / 256) count

def load (memory : LinearMemory) (address offset : BitVec 32)
    (byteCount : Nat) : Except Trap (BitVec (8 * byteCount)) :=
  let start := effectiveAddress address offset
  if start + byteCount ≤ memory.size then
    .ok (BitVec.ofNat (8 * byteCount) (assembleLE (readBytes memory start byteCount)))
  else .error .outOfBounds

def loadU (resultWidth byteCount : Nat) (memory : LinearMemory)
    (address offset : BitVec 32) : Except Trap (BitVec resultWidth) :=
  (load memory address offset byteCount).map (BitVec.setWidth resultWidth)

def loadS (resultWidth byteCount : Nat) (memory : LinearMemory)
    (address offset : BitVec 32) : Except Trap (BitVec resultWidth) :=
  (load memory address offset byteCount).map (BitVec.signExtend resultWidth)

def store (memory : LinearMemory) (address offset : BitVec 32)
    (byteCount : Nat) (value : BitVec w) : Except Trap LinearMemory :=
  let start := effectiveAddress address offset
  if start + byteCount ≤ memory.size then
    .ok (writeBytes memory start (disassembleLE value.toNat byteCount))
  else .error .outOfBounds

/-- Copies a snapshotted slice, allowing the source and destination to overlap. -/
def copy (memory : LinearMemory) (destination source count : BitVec 32) :
    Except Trap LinearMemory :=
  if destination.toNat + count.toNat ≤ memory.size ∧ source.toNat + count.toNat ≤ memory.size then
    .ok (writeBytes memory destination.toNat (readBytes memory source.toNat count.toNat))
  else .error .outOfBounds

/-- Wasm writes only the low eight bits of the i32 fill value. -/
def fill (memory : LinearMemory) (destination value count : BitVec 32) :
    Except Trap LinearMemory :=
  if destination.toNat + count.toNat ≤ memory.size then
    .ok (writeBytes memory destination.toNat (List.replicate count.toNat (value.setWidth 8)))
  else .error .outOfBounds

theorem readBytes_length {memory : LinearMemory} {start count : Nat}
    (bounds : start + count ≤ memory.size) :
    (readBytes memory start count).length = count := by
  simp [readBytes, Nat.min_eq_left (by omega : count ≤ memory.size - start)]

theorem readBytes_get {memory : LinearMemory} {start count i : Nat}
    (bounds : start + count ≤ memory.size) (index : i < count) :
    (readBytes memory start count)[i]? = memory[start + i]? := by
  rw [readBytes, Array.getElem?_toList, Array.getElem?_extract,
    Nat.min_eq_left bounds, show start + count - start = count by omega, ite_eq_left index]

@[simp] theorem writeBytes_size (memory : LinearMemory) (start : Nat) (bytes : List Byte) :
    (writeBytes memory start bytes).size = memory.size := by
  induction bytes generalizing memory start with
  | nil => rfl
  | cons byte bytes ih => simp [writeBytes, ih]

theorem writeBytes_outside (memory : LinearMemory) (bytes : List Byte) {start i : Nat}
    (outside : i < start ∨ start + bytes.length ≤ i) :
    (writeBytes memory start bytes)[i]? = memory[i]? := by
  induction bytes generalizing memory start with
  | nil => rfl
  | cons byte bytes ih =>
      simp only [writeBytes]
      rw [ih _ (by simp at outside; omega)]
      exact Array.getElem?_setIfInBounds_ne (by simp at outside; omega)

theorem writeBytes_inside (memory : LinearMemory) (bytes : List Byte) {start i : Nat}
    (bounds : start + bytes.length ≤ memory.size) (index : i < bytes.length) :
    (writeBytes memory start bytes)[start + i]? = bytes[i]? := by
  induction bytes generalizing memory start i with
  | nil => simp at index
  | cons byte bytes ih =>
      cases i with
      | zero =>
          simp only [Nat.add_zero, writeBytes]
          rw [writeBytes_outside _ _ (Or.inl (by omega))]
          exact Array.getElem?_setIfInBounds_self_of_lt (by simp at bounds; omega)
      | succ i =>
          simp only [writeBytes, List.getElem?_cons_succ]
          rw [show start + (i + 1) = (start + 1) + i by omega]
          apply ih
          · simpa only [Array.size_setIfInBounds] using (show (start + 1) + bytes.length ≤ memory.size by
              simp at bounds
              omega)
          · simpa using index

theorem readBytes_writeBytes (memory : LinearMemory) (bytes : List Byte) {start : Nat}
    (bounds : start + bytes.length ≤ memory.size) :
    readBytes (writeBytes memory start bytes) start bytes.length = bytes := by
  have updatedBounds : start + bytes.length ≤ (writeBytes memory start bytes).size := by
    simpa using bounds
  apply List.ext_getElem?
  intro i
  by_cases hi : i < bytes.length
  · rw [readBytes_get updatedBounds hi, writeBytes_inside memory bytes bounds hi]
  · rw [List.getElem?_eq_none (by rw [readBytes_length updatedBounds]; omega),
      List.getElem?_eq_none (by omega)]

@[simp] theorem disassembleLE_length (value count : Nat) :
    (disassembleLE value count).length = count := by
  induction count generalizing value with
  | zero => rfl
  | succ i ih => simp [disassembleLE, ih]

theorem disassembleLE_get (value : Nat) {count i : Nat} (index : i < count) :
    (disassembleLE value count)[i]? = some (BitVec.ofNat 8 (value / 256^i)) := by
  induction count generalizing value i with
  | zero => simp at index
  | succ count ih =>
      cases i with
      | zero => simp [disassembleLE]
      | succ i =>
          rw [disassembleLE, List.getElem?_cons_succ, ih _ (by omega)]
          rw [Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem assembleLE_lt (bytes : List Byte) :
    assembleLE bytes < 256^bytes.length := by
  induction bytes with
  | nil => decide
  | cons byte bytes ih =>
      have hbyte : byte.toNat < 256 := byte.isLt
      simp only [assembleLE, List.length_cons, Nat.pow_succ']
      omega

theorem assemble_disassemble (value count : Nat) :
    assembleLE (disassembleLE value count) = value % 256^count := by
  induction count generalizing value with
  | zero => simp [disassembleLE, assembleLE, Nat.mod_one]
  | succ count ih =>
      simp only [disassembleLE, assembleLE, BitVec.toNat_ofNat, ih]
      rw [Nat.pow_succ' (m := 256) (n := count)]
      exact Nat.mod_mul.symm

theorem load_spec (memory : LinearMemory) (address offset : BitVec 32) (byteCount : Nat) :
    (load memory address offset byteCount).map BitVec.toNat =
      if effectiveAddress address offset + byteCount ≤ memory.size then
        .ok (assembleLE (readBytes memory (effectiveAddress address offset) byteCount))
      else .error .outOfBounds := by
  simp only [load]
  split
  · rename_i bounds
    have h := assembleLE_lt (readBytes memory (effectiveAddress address offset) byteCount)
    rw [readBytes_length bounds] at h
    simp [Except.map, BitVec.toNat_ofNat, Nat.pow_mul, Nat.mod_eq_of_lt h]
  · rfl

theorem loadU_spec (memory : LinearMemory) (address offset : BitVec 32)
    (width byteCount : Nat) (fits : 8 * byteCount ≤ width) :
    (loadU width byteCount memory address offset).map BitVec.toNat =
      (load memory address offset byteCount).map BitVec.toNat := by
  simp only [loadU]
  cases h : load memory address offset byteCount with
  | error => rfl
  | ok => exact congrArg Except.ok (BitVec.toNat_setWidth_of_le fits)

theorem loadS_spec (memory : LinearMemory) (address offset : BitVec 32)
    (width byteCount : Nat) (fits : 8 * byteCount ≤ width) :
    (loadS width byteCount memory address offset).map BitVec.toInt =
      (load memory address offset byteCount).map BitVec.toInt := by
  simp only [loadS]
  cases h : load memory address offset byteCount with
  | error => rfl
  | ok => exact congrArg Except.ok (BitVec.toInt_signExtend_of_le fits)

theorem load_trap_iff (memory : LinearMemory) (address offset : BitVec 32) (byteCount : Nat) :
    load memory address offset byteCount = .error .outOfBounds ↔
      memory.size < effectiveAddress address offset + byteCount := by
  by_cases h : effectiveAddress address offset + byteCount ≤ memory.size <;> simp [load, h] <;> omega

theorem store_trap_iff (memory : LinearMemory) (address offset : BitVec 32)
    (byteCount : Nat) (value : BitVec w) :
    store memory address offset byteCount value = .error .outOfBounds ↔
      memory.size < effectiveAddress address offset + byteCount := by
  by_cases h : effectiveAddress address offset + byteCount ≤ memory.size <;> simp [store, h] <;> omega

theorem store_spec {memory updated : LinearMemory} {address offset : BitVec 32}
    {byteCount : Nat} {value : BitVec w}
    (done : store memory address offset byteCount value = .ok updated) :
    let start := effectiveAddress address offset
    updated.size = memory.size ∧
    (∀ i, i < byteCount → updated[start + i]? = some (BitVec.ofNat 8 (value.toNat / 256^i))) ∧
    (∀ i, i < start ∨ start + byteCount ≤ i → updated[i]? = memory[i]?) := by
  simp only [store] at done
  split at done
  · rename_i bounds
    cases done
    refine ⟨writeBytes_size _ _ _, ?_, ?_⟩
    · intro i hi
      rw [writeBytes_inside _ _ (by simpa using bounds) (by simpa using hi)]
      exact disassembleLE_get _ hi
    · intro i hi
      exact writeBytes_outside _ _ (by simpa using hi)
  · contradiction

theorem store_load_roundtrip (memory : LinearMemory) (address offset : BitVec 32)
    (byteCount : Nat) (value : BitVec w) :
    ((store memory address offset byteCount value).bind
      (fun updated => load updated address offset byteCount)).map BitVec.toNat =
      if effectiveAddress address offset + byteCount ≤ memory.size then
        .ok (value.toNat % 256^byteCount)
      else .error .outOfBounds := by
  simp only [store]
  split
  · rename_i bounds
    simp only [Except.bind, load_spec, writeBytes_size, ite_eq_left bounds]
    have h := readBytes_writeBytes memory (disassembleLE value.toNat byteCount)
      (by simpa using bounds)
    rw [disassembleLE_length] at h
    rw [h, assemble_disassemble]
  · rfl

theorem copy_trap_iff (memory : LinearMemory) (destination source count : BitVec 32) :
    copy memory destination source count = .error .outOfBounds ↔
      memory.size < destination.toNat + count.toNat ∨ memory.size < source.toNat + count.toNat := by
  by_cases h : destination.toNat + count.toNat ≤ memory.size ∧ source.toNat + count.toNat ≤ memory.size
  · simp [copy, h, Nat.not_lt.mpr h.1, Nat.not_lt.mpr h.2]
  · simp [copy, h]
    omega

theorem copy_spec {memory updated : LinearMemory} {destination source count : BitVec 32}
    (done : copy memory destination source count = .ok updated) :
    updated.size = memory.size ∧
    (∀ i, i < count.toNat → updated[destination.toNat + i]? = memory[source.toNat + i]?) ∧
    (∀ i, i < destination.toNat ∨ destination.toNat + count.toNat ≤ i → updated[i]? = memory[i]?) := by
  simp only [copy] at done
  split at done
  · rename_i bounds
    cases done
    refine ⟨writeBytes_size _ _ _, ?_, ?_⟩
    · intro i hi
      rw [writeBytes_inside _ _ (by simpa [readBytes_length bounds.2] using bounds.1)
        (by simpa [readBytes_length bounds.2] using hi)]
      exact readBytes_get bounds.2 hi
    · intro i hi
      exact writeBytes_outside _ _ (by simpa [readBytes_length bounds.2] using hi)
  · contradiction

theorem fill_trap_iff (memory : LinearMemory) (destination value count : BitVec 32) :
    fill memory destination value count = .error .outOfBounds ↔
      memory.size < destination.toNat + count.toNat := by
  by_cases h : destination.toNat + count.toNat ≤ memory.size <;> simp [fill, h] <;> omega

theorem fill_spec {memory updated : LinearMemory} {destination value count : BitVec 32}
    (done : fill memory destination value count = .ok updated) :
    updated.size = memory.size ∧
    (∀ i, i < count.toNat → updated[destination.toNat + i]? = some (value.setWidth 8)) ∧
    (∀ i, i < destination.toNat ∨ destination.toNat + count.toNat ≤ i → updated[i]? = memory[i]?) := by
  simp only [fill] at done
  split at done
  · rename_i bounds
    cases done
    refine ⟨writeBytes_size _ _ _, ?_, ?_⟩
    · intro i hi
      rw [writeBytes_inside _ _ (by simpa using bounds) (by simpa using hi)]
      simp [hi]
    · intro i hi
      exact writeBytes_outside _ _ (by simpa using hi)
  · contradiction

end SorobanLean.Wasm.Memory
