import SorobanLean.Wasm.Syntax

namespace SorobanLean.Wasm.Operands

/-- The operand stack is written with its top at the head of the list. -/
abbrev Stack := List Value

abbrev bits : ValType → Nat
  | .i32 => 32
  | .i64 => 64

def pack : (width : ValType) → BitVec (bits width) → Value
  | .i32, value => .i32 value
  | .i64, value => .i64 value

def unpack : (width : ValType) → Value → Except Trap (BitVec (bits width))
  | .i32, .i32 value => .ok value
  | .i64, .i64 value => .ok value
  | _, _ => .error .typeMismatch

def pop : (width : ValType) → Stack → Except Trap (BitVec (bits width) × Stack)
  | _, [] => .error .stackUnderflow
  | width, value :: stack => (unpack width value).map fun valueBits => (valueBits, stack)

@[simp] private theorem bind_ok (value : α) (next : α → Except Trap β) :
    ((.ok value : Except Trap α) >>= next) = next value := rfl

@[simp] theorem pack_type (width : ValType) (value : BitVec (bits width)) :
    (pack width value).type = width := by cases width <;> rfl

@[simp] theorem pop_pack (width : ValType) (value : BitVec (bits width)) (stack : Stack) :
    pop width (pack width value :: stack) = .ok (value, stack) := by
  cases width <;> rfl

@[simp] theorem pop_nil (width : ValType) : pop width [] = .error .stackUnderflow := rfl

@[simp] theorem pop_i32 (value : BitVec 32) (stack : Stack) :
    pop .i32 (.i32 value :: stack) = .ok (value, stack) := rfl

@[simp] theorem pop_i64 (value : BitVec 64) (stack : Stack) :
    pop .i64 (.i64 value :: stack) = .ok (value, stack) := rfl

theorem pop_wrong_type (width : ValType) (value : Value) (stack : Stack)
    (wrong : value.type ≠ width) : pop width (value :: stack) = .error .typeMismatch := by
  cases width <;> cases value <;> first | exact (wrong rfl).elim | rfl

theorem pop_ok_iff {width : ValType} {value : BitVec (bits width)} {stack tail : Stack} :
    pop width stack = .ok (value, tail) ↔ stack = pack width value :: tail := by
  constructor
  · intro h
    cases stack with
    | nil => simp at h
    | cons top rest =>
      cases width <;> cases top <;> simp_all [pop, pack, unpack, Except.map, Prod.mk.injEq]
  · rintro rfl
    exact pop_pack _ _ _

def evalNumeric (op : Numeric) (stack : Stack) : Except Trap Stack := do
  match op with
  | .bin width op =>
    let (rhs, stack) ← pop width stack
    let (lhs, tail) ← pop width stack
    let result ← (Integer.evalBin op lhs rhs).mapError Trap.integer
    pure (pack width result :: tail)
  | .rel width op =>
    let (rhs, stack) ← pop width stack
    let (lhs, tail) ← pop width stack
    pure (.i32 (Integer.evalRel op lhs rhs) :: tail)
  | .eqz width =>
    let (value, tail) ← pop width stack
    pure (.i32 (Integer.evalEqz value) :: tail)
  | .un width op =>
    let (value, tail) ← pop width stack
    pure (pack width (Integer.evalUn op value) :: tail)
  | .wrapI64 =>
    let (value, tail) ← pop .i64 stack
    pure (.i32 (Integer.wrapI64 value) :: tail)
  | .extendI32 signed =>
    let (value, tail) ← pop .i32 stack
    pure (.i64 (if signed then Integer.extendI32S value else Integer.extendI32U value) :: tail)
  | .signExtend width lowWidth =>
    if !validSignWidth width lowWidth then throw .invalidModule
    let (value, tail) ← pop width stack
    pure (pack width (Integer.signExtendLow lowWidth value) :: tail)
where
  validSignWidth width lowWidth :=
    lowWidth == 8 || lowWidth == 16 || (width == .i64 && lowWidth == 32)

theorem binary_step (width : ValType) (op : Integer.BinOp)
    (lhs rhs : BitVec (bits width)) (tail : Stack) :
    evalNumeric (.bin width op) (pack width rhs :: pack width lhs :: tail) =
      ((Integer.evalBin op lhs rhs).mapError Trap.integer).map (fun result =>
        pack width result :: tail) := by
  simp [evalNumeric] <;> rfl

theorem add_step (width : ValType) (lhs rhs : BitVec (bits width)) (tail : Stack) :
    evalNumeric (.bin width .add) (pack width rhs :: pack width lhs :: tail) =
      .ok (pack width (lhs + rhs) :: tail) := by
  rw [binary_step]
  rfl

theorem relation_step (width : ValType) (op : Integer.RelOp)
    (lhs rhs : BitVec (bits width)) (tail : Stack) :
    evalNumeric (.rel width op) (pack width rhs :: pack width lhs :: tail) =
      .ok (.i32 (Integer.evalRel op lhs rhs) :: tail) := by
  simp [evalNumeric] <;> rfl

theorem eqz_step (width : ValType) (value : BitVec (bits width)) (tail : Stack) :
    evalNumeric (.eqz width) (pack width value :: tail) =
      .ok (.i32 (Integer.evalEqz value) :: tail) := by
  simp [evalNumeric] <;> rfl

theorem unary_step (width : ValType) (op : Integer.UnOp)
    (value : BitVec (bits width)) (tail : Stack) :
    evalNumeric (.un width op) (pack width value :: tail) =
      .ok (pack width (Integer.evalUn op value) :: tail) := by
  simp [evalNumeric] <;> rfl

theorem wrap_step (value : BitVec 64) (tail : Stack) :
    evalNumeric .wrapI64 (.i64 value :: tail) = .ok (.i32 (Integer.wrapI64 value) :: tail) := rfl

theorem extend_step (signed : Bool) (value : BitVec 32) (tail : Stack) :
    evalNumeric (.extendI32 signed) (.i32 value :: tail) =
      .ok (.i64 (if signed then Integer.extendI32S value else Integer.extendI32U value) :: tail) := rfl

theorem sign_extend_step (width : ValType) (lowWidth : Nat) (value : BitVec (bits width))
    (tail : Stack) (valid : evalNumeric.validSignWidth width lowWidth = true) :
    evalNumeric (.signExtend width lowWidth) (pack width value :: tail) =
      .ok (pack width (Integer.signExtendLow lowWidth value) :: tail) := by
  simp [evalNumeric, valid] <;> rfl

theorem binary_zero_divisor (width : ValType) (lhs : BitVec (bits width)) (tail : Stack) :
    evalNumeric (.bin width .divU) (pack width 0 :: pack width lhs :: tail) =
      .error (.integer .integerDivisionByZero) := by
  rw [binary_step]
  simp [Integer.evalBin, Except.mapError, Except.map]

theorem binary_short_stack (width : ValType) (op : Integer.BinOp)
    (rhs : BitVec (bits width)) :
    evalNumeric (.bin width op) [pack width rhs] = .error .stackUnderflow := by
  simp [evalNumeric] <;> rfl

def pageSize : Nat := 65536

def maxWasm32Pages : Nat := 65536

def pageCount (memory : MemoryState) : Nat := memory.bytes.size / pageSize

def pageAligned (memory : MemoryState) : Prop := memory.bytes.size % pageSize = 0

instance (memory : MemoryState) : Decidable (pageAligned memory) := by
  unfold pageAligned
  infer_instance

def canGrow (memory : MemoryState) (delta : BitVec 32) : Prop :=
  pageCount memory + delta.toNat ≤ min memory.maxPages maxWasm32Pages

instance (memory : MemoryState) (delta : BitVec 32) : Decidable (canGrow memory delta) := by
  unfold canGrow
  infer_instance

def appendPages (memory : MemoryState) (delta : BitVec 32) : MemoryState :=
  { memory with bytes := memory.bytes ++ Array.replicate (delta.toNat * pageSize) 0 }

def validAccess (width : ValType) (byteCount align : Nat) : Prop :=
  byteCount ∈ [1, 2, 4, 8] ∧ byteCount * 8 ≤ bits width ∧ align ≤ Nat.log2 byteCount

instance (width : ValType) (byteCount align : Nat) :
    Decidable (validAccess width byteCount align) := by
  unfold validAccess
  infer_instance

def validLoad (width : ValType) (byteCount align : Nat) (signed : Bool) : Prop :=
  validAccess width byteCount align ∧ (signed = true → byteCount * 8 < bits width)

instance (width : ValType) (byteCount align : Nat) (signed : Bool) :
    Decidable (validLoad width byteCount align signed) := by
  unfold validLoad
  infer_instance

private def read (width : ValType) (byteCount : Nat) (signed : Bool)
    (bytes : Memory.LinearMemory) (address offset : BitVec 32) :=
  if signed then Memory.loadS (bits width) byteCount bytes address offset
  else Memory.loadU (bits width) byteCount bytes address offset

/-- Run one memory instruction after decoding. Allocation metering belongs to the caller.
    Segment instructions use instance data outside this transition. -/
def evalMemory (op : MemoryOp) (memory : Option MemoryState) (stack : Stack) :
    Except Trap (Option MemoryState × Stack) := do
  match op with
  | .init _ | .dataDrop _ => throw .unsupportedInstruction
  | .load width byteCount signed align offset =>
    if ¬ validLoad width byteCount align signed then throw .invalidModule
    let some mem := memory | throw .noMemory
    let (address, tail) ← pop .i32 stack
    let result ← (read width byteCount signed mem.bytes address offset).mapError Trap.memory
    pure (memory, pack width result :: tail)
  | .store width byteCount align offset =>
    if ¬ validAccess width byteCount align then throw .invalidModule
    let some mem := memory | throw .noMemory
    let (value, stack) ← pop width stack
    let (address, tail) ← pop .i32 stack
    let bytes ← (Memory.store mem.bytes address offset byteCount value).mapError Trap.memory
    pure (some { mem with bytes }, tail)
  | .size =>
    let some mem := memory | throw .noMemory
    if ¬ pageAligned mem then throw .invalidModule
    pure (memory, .i32 (BitVec.ofNat 32 (pageCount mem)) :: stack)
  | .grow =>
    let some mem := memory | throw .noMemory
    if ¬ pageAligned mem then throw .invalidModule
    let (delta, tail) ← pop .i32 stack
    if canGrow mem delta then
      pure (some (appendPages mem delta), .i32 (BitVec.ofNat 32 (pageCount mem)) :: tail)
    else
      pure (memory, .i32 (-1) :: tail)
  | .copy =>
    let some mem := memory | throw .noMemory
    let (length, stack) ← pop .i32 stack
    let (source, stack) ← pop .i32 stack
    let (destination, tail) ← pop .i32 stack
    let bytes ← (Memory.copy mem.bytes destination source length).mapError Trap.memory
    pure (some { mem with bytes }, tail)
  | .fill =>
    let some mem := memory | throw .noMemory
    let (length, stack) ← pop .i32 stack
    let (value, stack) ← pop .i32 stack
    let (destination, tail) ← pop .i32 stack
    let bytes ← (Memory.fill mem.bytes destination value length).mapError Trap.memory
    pure (some { mem with bytes }, tail)

theorem size_step (memory : MemoryState) (stack : Stack) (aligned : pageAligned memory) :
    evalMemory .size (some memory) stack =
      .ok (some memory, .i32 (BitVec.ofNat 32 (pageCount memory)) :: stack) := by
  simp [evalMemory, aligned] <;> rfl

theorem grow_success (memory : MemoryState) (delta : BitVec 32) (tail : Stack)
    (aligned : pageAligned memory) (within : canGrow memory delta) :
    evalMemory .grow (some memory) (.i32 delta :: tail) =
      .ok (some (appendPages memory delta), .i32 (BitVec.ofNat 32 (pageCount memory)) :: tail) := by
  simp [evalMemory, aligned, within] <;> rfl

theorem grow_failure (memory : MemoryState) (delta : BitVec 32) (tail : Stack)
    (aligned : pageAligned memory) (outside : ¬ canGrow memory delta) :
    evalMemory .grow (some memory) (.i32 delta :: tail) = .ok (some memory, .i32 (-1) :: tail) := by
  simp [evalMemory, aligned, outside] <;> rfl

theorem append_pages_size (memory : MemoryState) (delta : BitVec 32) :
    (appendPages memory delta).bytes.size = memory.bytes.size + delta.toNat * pageSize := by
  simp [appendPages]

theorem append_pages_count (memory : MemoryState) (delta : BitVec 32) :
    pageCount (appendPages memory delta) = pageCount memory + delta.toNat := by
  simp only [pageCount, append_pages_size]
  exact Nat.add_mul_div_right _ _ (by decide)

theorem append_pages_aligned (memory : MemoryState) (delta : BitVec 32) :
    pageAligned (appendPages memory delta) ↔ pageAligned memory := by
  simp only [pageAligned, append_pages_size, Nat.add_mul_mod_self_right]

theorem append_pages_preserves_byte (memory : MemoryState) (delta : BitVec 32) (i : Nat)
    (inBounds : i < memory.bytes.size) :
    (appendPages memory delta).bytes[i]? = memory.bytes[i]? :=
  Array.getElem?_append_left inBounds

theorem append_pages_new_byte (memory : MemoryState) (delta : BitVec 32) (i : Nat)
    (afterOld : memory.bytes.size ≤ i) (inBounds : i < (appendPages memory delta).bytes.size) :
    (appendPages memory delta).bytes[i]? = some 0 := by
  simp only [appendPages, Array.getElem?_append_right afterOld, Array.getElem?_replicate]
  rw [append_pages_size] at inBounds
  exact ite_eq_left (by omega)

theorem load_step (memory : MemoryState) (address offset : BitVec 32)
    (width : ValType) (byteCount align : Nat) (signed : Bool) (tail : Stack)
    (valid : validLoad width byteCount align signed) :
    evalMemory (.load width byteCount signed align offset) (some memory) (.i32 address :: tail) =
      (((if signed then Memory.loadS else Memory.loadU) (bits width) byteCount
        memory.bytes address offset).mapError Trap.memory).map (fun value =>
          (some memory, pack width value :: tail)) := by
  cases signed <;> simp [evalMemory, valid, read] <;> rfl

theorem store_step (memory : MemoryState) (address offset : BitVec 32)
    (width : ValType) (byteCount align : Nat) (value : BitVec (bits width)) (tail : Stack)
    (valid : validAccess width byteCount align) :
    evalMemory (.store width byteCount align offset) (some memory)
        (pack width value :: .i32 address :: tail) =
      ((Memory.store memory.bytes address offset byteCount value).mapError Trap.memory).map
        (fun bytes => (some { memory with bytes }, tail)) := by
  simp [evalMemory, valid] <;> rfl

theorem copy_step (memory : MemoryState) (destination source length : BitVec 32) (tail : Stack) :
    evalMemory .copy (some memory) (.i32 length :: .i32 source :: .i32 destination :: tail) =
      ((Memory.copy memory.bytes destination source length).mapError Trap.memory).map
        (fun bytes => (some { memory with bytes }, tail)) := by
  simp [evalMemory] <;> rfl

theorem fill_step (memory : MemoryState) (destination value length : BitVec 32) (tail : Stack) :
    evalMemory .fill (some memory) (.i32 length :: .i32 value :: .i32 destination :: tail) =
      ((Memory.fill memory.bytes destination value length).mapError Trap.memory).map
        (fun bytes => (some { memory with bytes }, tail)) := by
  simp [evalMemory] <;> rfl

end SorobanLean.Wasm.Operands
