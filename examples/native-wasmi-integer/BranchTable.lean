import NativeWasmi.Branch

namespace NativeWasmi.BranchTable

open SorobanLean.Wasm
open NativeWasmi.Dispatch (Stack bits32 word32)
open NativeWasmi.Branch (State encodeValue)

inductive Instruction where
  | brTable (len : BitVec 32)
  | brAdjust (offset : BitVec 32)
  | ret (drop keep : BitVec 16)
  | other

/-- Each arm occupies two instruction words, including a root return arm. -/
inductive Arm where
  | branch (offset : BitVec 32) (drop keep : BitVec 16)
  | ret (drop keep : BitVec 16)

def Arm.first : Arm → Instruction
  | .branch offset _ _ => .brAdjust offset
  | .ret drop keep => .ret drop keep

def Arm.second : Arm → Instruction
  | .branch _ drop keep | .ret drop keep => .ret drop keep

def armWords : List Arm → List Instruction
  | [] => []
  | arm :: rest => arm.first :: arm.second :: armWords rest

def lower (targets : List Arm) (fallback : Arm) : List Instruction :=
  .brTable (BitVec.ofNat 32 (targets.length + 1)) :: armWords (targets ++ [fallback])

/-- The index is unpacked as u32 and clamped to the default arm. The
interpreter advances into the arm, whose first word is an instruction. -/
def dispatch (code : List Instruction) (state : State) : Option State := do
  let .brTable count ← code[state.ip]? | none
  let (index, popped) ← state.stack.pop
  let arm := min (bits32 index).toNat (count.toNat - 1)
  let dest := state.ip + (2 * arm + 1)
  if 0 < count.toNat ∧ dest < code.length then
    some ⟨dest, popped⟩
  else
    none

theorem arm_words (arms : List Arm) (i : Nat) :
    (armWords arms)[2 * i]? = arms[i]?.map Arm.first ∧
    (armWords arms)[2 * i + 1]? = arms[i]?.map Arm.second := by
  induction arms generalizing i with
  | nil => simp [armWords]
  | cons arm arms ih =>
    cases i with
    | zero => simp [armWords]
    | succ i =>
      have arith : 2 * (i + 1) = 2 * i + 2 := by omega
      simpa [armWords, arith, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih i

theorem select_default {α : Type} (targets : List α) (fallback : α) (index : Nat) :
    (targets ++ [fallback])[min index targets.length]? =
      some (targets[index]?.getD fallback) := by
  by_cases h : index < targets.length
  · rw [Nat.min_eq_left (Nat.le_of_lt h), List.getElem?_append_left h, List.getElem?_eq_getElem h]
    rfl
  · have out : targets.length ≤ index := by omega
    simp [Nat.min_eq_right out, List.getElem?_eq_none out]

private theorem get_in_middle (beforeCode words suffix : List α) (i : Nat) (word : α)
    (lookup : words[i]? = some word) :
    (beforeCode ++ words ++ suffix)[beforeCode.length + i]? = some word := by
  have inside : i < words.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at lookup
    contradiction
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left inside, lookup]

/-- A translated table's selected opcode and following parameter are found
at the PC produced by native dispatch. The selected arm uses Wasm's
unsigned index and out-of-bounds default rule. -/
theorem dispatch_lowered (beforeCode suffix : List Instruction) (targets : List Arm) (fallback : Arm)
    (countInU32 : targets.length + 1 < 2 ^ 32) (index : BitVec 32)
    (live spare : List (BitVec 64)) :
    let code := beforeCode ++ lower targets fallback ++ suffix
    let dest := beforeCode.length + (2 * min index.toNat targets.length + 1)
    let arm := targets[index.toNat]?.getD fallback
    dispatch code ⟨beforeCode.length, ⟨word32 index :: live, spare⟩⟩ =
      some ⟨dest, ⟨live, word32 index :: spare⟩⟩ ∧
      code[dest]? = some arm.first ∧ code[dest + 1]? = some arm.second := by
  dsimp only
  have entry :
      (beforeCode ++ lower targets fallback ++ suffix)[beforeCode.length]? =
        some (.brTable (BitVec.ofNat 32 (targets.length + 1))) := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
    simp [lower]
  let i := min index.toNat targets.length
  let arm := targets[index.toNat]?.getD fallback
  have offsets := arm_words (targets ++ [fallback]) i
  have selected : (targets ++ [fallback])[i]? = some arm :=
    select_default targets fallback index.toNat
  rw [selected] at offsets
  obtain ⟨first, second⟩ := offsets
  let header := Instruction.brTable (BitVec.ofNat 32 (targets.length + 1))
  have firstAt :
      (beforeCode ++ lower targets fallback ++ suffix)[beforeCode.length + (2 * i + 1)]? =
        some arm.first := by
    simpa only [lower, header, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      get_in_middle (beforeCode ++ [header]) (armWords (targets ++ [fallback])) suffix
        (2 * i) arm.first first
  have secondAt :
      (beforeCode ++ lower targets fallback ++ suffix)[beforeCode.length + (2 * i + 1) + 1]? =
        some arm.second := by
    simpa only [lower, header, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      get_in_middle (beforeCode ++ [header]) (armWords (targets ++ [fallback])) suffix
        (2 * i + 1) arm.second second
  have inside : beforeCode.length + (2 * i + 1) < (beforeCode ++ lower targets fallback ++ suffix).length :=
    List.getElem?_eq_some_iff.mp firstAt |>.1
  have count : (BitVec.ofNat 32 (targets.length + 1)).toNat = targets.length + 1 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt countInU32
  have decoded : bits32 (word32 index) = index :=
    NativeWasmi.Dispatch.decode_encode .i32 index
  refine ⟨?_, firstAt, secondAt⟩
  unfold dispatch
  dsimp only
  rw [entry]
  change (if _ then _ else none) = _
  rw [count, decoded, Nat.add_sub_cancel]
  exact ite_eq_left ⟨Nat.zero_lt_succ _, inside⟩

def adjust (stack : Stack) (drop keep : Nat) : Option Stack :=
  if drop = 0 then
    some stack
  else if keep = 0 ∧ drop ≤ stack.live.length then
    some ⟨stack.live.drop drop, (stack.live.take drop).reverse ++ stack.spare⟩
  else if keep = 1 then
    Branch.adjustOne stack drop
  else
    none

/-- The selected non-root arm is a BrAdjust instruction followed by
its Return parameter. Supported arms keep at most one value. -/
def executeArm (code : List Instruction) (state : State) : Option State := do
  let .brAdjust offset ← code[state.ip]? | none
  let .ret drop keep ← code[state.ip + 1]? | none
  let dest := (state.ip : Int) + offset.toInt
  if 0 ≤ dest ∧ dest.toNat < code.length then
    let stack ← adjust state.stack drop.toNat keep.toNat
    some ⟨dest.toNat, stack⟩
  else
    none

theorem adjust_sound (kept : Option (BitVec 64)) (discarded base spare : List (BitVec 64)) :
    adjust ⟨kept.toList ++ discarded ++ base, spare⟩ discarded.length kept.toList.length =
      some ⟨kept.toList ++ base, ((kept.toList ++ discarded).take discarded.length).reverse ++ spare⟩ := by
  by_cases empty : discarded = []
  · simp [adjust, empty]
  · have positive : 0 < discarded.length := by
      by_contra h
      have zero : discarded.length = 0 := by omega
      exact empty (List.length_eq_zero_iff.mp zero)
    cases kept with
    | none => simp [adjust, Nat.ne_of_gt positive]
    | some word =>
      simpa [adjust, Nat.ne_of_gt positive] using Branch.adjustOne_sound word discarded base spare positive

private theorem lookup_map (f : α → β) (arms : List α) (fallback : α) (i : Nat) :
    (arms.map f)[i]?.getD (f fallback) = f (arms[i]?.getD fallback) := by
  rw [List.getElem?_map]
  cases arms[i]? <;> rfl

/-- For any compiled table, if the selected arm is a non-root block with
zero or one result, the two native steps correspond to one Lean br_table
step. The selected arm's resolved address and block label must agree. -/
theorem to_block (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (rest : List Instr) (target : VM.Label) (outer : List VM.Label)
    (index : BitVec 32) (kept : Option Value) (discarded : List Value) (spare : List (BitVec 64))
    (beforeCode suffix : List Instruction) (targets : List (Nat × Arm)) (fallback : Nat × Arm)
    (depth : Nat) (src dst offset : BitVec 32) (drop keep : BitVec 16)
    (continuationAt : Nat → List Instr)
    (countInU32 : targets.length + 1 < 2 ^ 32)
    (chosen : targets[index.toNat]?.getD fallback = (depth, .branch offset drop keep))
    (selected : state.frame.labels.drop depth = target :: outer)
    (block : target.kind = .block)
    (result : target.result = kept.map Value.type)
    (stack : state.frame.stack = .i32 index :: (kept.toList ++ discarded ++ target.base))
    (dropEncoded : drop.toNat = discarded.length)
    (keepEncoded : keep.toNat = kept.toList.length)
    (srcAddress : src.toNat = beforeCode.length + (2 * min index.toNat targets.length + 1))
    (resolvedOffset : Branch.offsetFrom src dst = some offset)
    (destinationInCode : dst.toNat < (beforeCode ++ lower (targets.map Prod.snd) fallback.2 ++ suffix).length)
    (labelCode : continuationAt dst.toNat = target.continuation) :
    let code := beforeCode ++ lower (targets.map Prod.snd) fallback.2 ++ suffix
    let vmBefore := { state with frame := { state.frame with
      code := .brTable (targets.map Prod.fst).toArray fallback.1 :: rest } }
    let vmAfter := { state with frame := { state.frame with
      stack := kept.toList ++ target.base, labels := outer, code := target.continuation } }
    let nativeBefore := State.mk beforeCode.length ⟨state.frame.stack.map encodeValue, spare⟩
    let nativeSpare := (((kept.toList ++ discarded).map encodeValue).take discarded.length).reverse ++
      word32 index :: spare
    VM.step m host limits vmBefore = .next vmAfter ∧
      (dispatch code nativeBefore >>= executeArm code) =
        some ⟨dst.toNat, ⟨vmAfter.frame.stack.map encodeValue, nativeSpare⟩⟩ ∧
      continuationAt dst.toNat = vmAfter.frame.code := by
  have depthLookup : (targets.map Prod.fst).toArray[index.toNat]?.getD fallback.1 = depth := by
    rw [List.getElem?_toArray, lookup_map, chosen]
  have armLookup : (targets.map Prod.snd)[index.toNat]?.getD fallback.2 = .branch offset drop keep := by
    rw [lookup_map, chosen]
  have displacement := Branch.offset_destination src dst offset resolvedOffset
  have adjustStack := adjust_sound (kept.map encodeValue) (discarded.map encodeValue)
    (target.base.map encodeValue) (word32 index :: spare)
  have keptWords : (kept.map encodeValue).toList = kept.toList.map encodeValue := by
    cases kept <;> rfl
  simp only [keptWords, List.length_map] at adjustStack
  have lowered := dispatch_lowered beforeCode suffix (targets.map Prod.snd) fallback.2
    (by simpa using countInU32) index ((kept.toList ++ discarded ++ target.base).map encodeValue) spare
  simp only [List.length_map, ← srcAddress, armLookup, Arm.first, Arm.second] at lowered
  obtain ⟨nativeStep, armFirst, armSecond⟩ := lowered
  dsimp only
  constructor
  · rw [VM.branch_table_step]
    have branch := VM.branch_to_block m host limits
      { state with frame := { state.frame with stack := kept.toList ++ discarded ++ target.base } }
      depth rest target outer selected block
    simp only [stack, depthLookup]
    cases kept <;> simp [result] at branch ⊢ <;> rw [branch]
  · constructor
    · simp only [stack, List.map_cons, encodeValue, NativeWasmi.Dispatch.encodeWord]
      rw [nativeStep]
      change executeArm _ _ = _
      unfold executeArm
      dsimp only
      rw [armFirst]
      dsimp only [Bind.bind, Option.bind]
      rw [armSecond]
      change (if _ then _ else none) = _
      rw [displacement]
      simp only [Int.natCast_nonneg, Int.toNat_natCast, destinationInCode, and_self, ite_true]
      rw [dropEncoded, keepEncoded]
      simp only [List.map_append]
      rw [adjustStack]
    · exact labelCode

end NativeWasmi.BranchTable
