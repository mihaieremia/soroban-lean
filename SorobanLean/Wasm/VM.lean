import SorobanLean.Wasm.Operands

namespace SorobanLean.Wasm.VM

/-! Execution of decoded, validated Wasm with an explicit per-invocation host boundary.
The step limit is supplied by the caller. It is independent of Stellar CPU and memory charges. -/

inductive LabelKind where
  | block
  | loop (body : List Instr)

structure Label where
  kind : LabelKind
  result : Option ValType
  base : List Value
  continuation : List Instr

structure Frame where
  result : Option ValType
  stack : List Value := []
  locals : Array Value := #[]
  code : List Instr := []
  labels : List Label := []

structure Instance where
  globals : Array Value := #[]
  memory : Option MemoryState := none
  table : Option (Array (Option Nat)) := none
  data : Array ByteArray := #[]
  elements : Array (Array Nat) := #[]

structure State (σ : Type) where
  frame : Frame
  callers : List Frame := []
  inst : Instance
  host : σ

structure HostReply (σ : Type) where
  result : Except Trap (Option Value)
  memory : Option MemoryState
  state : σ

abbrev Host (σ : Type) := Import → Array Value → Option MemoryState → σ → HostReply σ

inductive Step (σ : Type) where
  | next (state : State σ)
  | done (result : Except Trap (Option Value)) (state : State σ)

structure LimitsConfig where
  pages : Nat := 1024
  tableElements : Nat := 65536
  locals : Nat := 65536
  deriving Repr

private def index {α : Type} (array : Array α) (i : Nat) : Except Trap α :=
  match array[i]? with
  | some value => .ok value
  | none => .error .badIndex

private def writeRange {α : Type} (array : Array α) (start : Nat)
    (values : Array α) : Array α :=
  values.foldl (fun (a, i) value => (a.setIfInBounds i value, i + 1)) (array, start) |>.1

private def readByteArray (source : ByteArray) (start size : Nat) : Array (BitVec 8) :=
  (source.data.extract start (start + size)).map UInt8.toBitVec

private def validateLimits (limits : Limits) (max : Nat) : Except Trap Nat := do
  if limits.max.any (limits.min > ·) then throw .invalidModule
  if limits.min > max then throw .resourceLimit
  return min (limits.max.getD max) max

def instantiate (m : Module) (limits : LimitsConfig := {}) : Except Trap Instance := do
  let mut memory : Option MemoryState ← m.memory.mapM fun decl => do
    if decl.min > 65536 || decl.max.any (· > 65536) then throw .invalidModule
    let maxPages ← validateLimits decl (min limits.pages 65536)
    return ⟨Array.replicate (decl.min * 65536) 0, maxPages⟩
  let mut data := #[]
  for segment in m.data do
    match segment with
    | .passive bytes => data := data.push bytes
    | .active offset bytes =>
      let some mem := memory | throw .noMemory
      if offset.toNat + bytes.size > mem.bytes.size then throw (.memory .outOfBounds)
      let contents := writeRange mem.bytes offset.toNat (readByteArray bytes 0 bytes.size)
      memory := some { mem with bytes := contents }
      data := data.push ByteArray.empty
  let mut table ← m.table.mapM fun decl => do
    let _ ← validateLimits decl limits.tableElements
    return Array.replicate decl.min none
  let mut elements := #[]
  for segment in m.elements do
    match segment with
    | .passive funcs => elements := elements.push funcs
    | .declarative _ => elements := elements.push #[]
    | .active offset funcs =>
      let some t := table | throw .noTable
      if offset.toNat + funcs.size > t.size then throw .badIndex
      table := some (writeRange t offset.toNat (funcs.map some))
      elements := elements.push #[]
  return { globals := m.globals.map (·.init), memory, data, table, elements }

def functionType (m : Module) (i : Nat) : Except Trap FuncType := do
  let typeIndex ←
    if i < m.imports.size then (index m.imports i).map Import.typeIndex
    else (index m.functions (i - m.imports.size)).map Function.typeIndex
  index m.types typeIndex

private def takeArguments (params : Array ValType) (s : List Value) :
    Except Trap (Array Value × List Value) := do
  let args := (s.take params.size).reverse.toArray
  if args.size != params.size then throw .stackUnderflow
  if args.map Value.type != params then throw .typeMismatch
  return (args, s.drop params.size)

private def checkResult (expected : Option ValType) (value : Option Value) : Except Trap Unit :=
  if value.map Value.type = expected then .ok () else .error .typeMismatch

private def takeResult (result : Option ValType) (s : List Value) : Except Trap (Option Value) :=
  match result, s with
  | none, _ => .ok none
  | some _, [] => .error .stackUnderflow
  | some ty, value :: _ =>
      if value.type = ty then .ok (some value) else .error .typeMismatch

private def pushResult (s : List Value) (value : Option Value) : List Value :=
  value.toList ++ s

private def newFrame (fn : Function) (ty : FuncType) (args : Array Value)
    (limits : LimitsConfig) : Except Trap Frame := do
  let numLocals := fn.locals.foldl (fun n (count, _) => n + count) args.size
  if numLocals > limits.locals then throw .resourceLimit
  let locals := fn.locals.foldl (fun acc (count, kind) => acc ++ Array.replicate count kind.zero) args
  return { result := ty.result, locals, code := fn.body }

private def enter (frame : Frame) (kind : LabelKind) (result : Option ValType)
    (body : List Instr) : Frame :=
  { frame with
    code := body
    labels := ⟨kind, result, frame.stack, frame.code⟩ :: frame.labels }

private def finish (s : State σ) (ret : Option Value) : Step σ :=
  match s.callers with
  | [] => .done (.ok ret) s
  | parent :: callers =>
    .next { s with frame := { parent with stack := pushResult parent.stack ret }, callers }

private def naturalEnd (s : State σ) : Except Trap (Step σ) := do
  match s.frame.labels with
  | [] =>
    let value ← takeResult s.frame.result s.frame.stack
    if s.frame.stack != value.toList then throw .typeMismatch
    return finish s value
  | target :: labels =>
    let value ← takeResult target.result s.frame.stack
    let stack := pushResult target.base value
    if s.frame.stack != stack then throw .typeMismatch
    return .next { s with frame := { s.frame with stack, labels, code := target.continuation } }

private def branch (s : State σ) (depth : Nat) : Except Trap (Step σ) := do
  if depth = s.frame.labels.length then
    return finish s (← takeResult s.frame.result s.frame.stack)
  let rest := s.frame.labels.drop depth
  let target :: remain := rest | throw .badBranch
  match target.kind with
  | .loop body =>
    return .next { s with frame := { s.frame with stack := target.base, labels := rest, code := body } }
  | .block =>
    let value ← takeResult target.result s.frame.stack
    let stack := pushResult target.base value
    return .next { s with frame := { s.frame with stack, labels := remain, code := target.continuation } }

private def call (m : Module) (host : Host σ) (limits : LimitsConfig)
    (s : State σ) (i : Nat) : Except Trap (Step σ) := do
  let ty ← functionType m i
  let (args, stack) ← takeArguments ty.params s.frame.stack
  if i < m.imports.size then
    let imported ← index m.imports i
    let reply := host imported args s.inst.memory s.host
    let updated := { s with host := reply.state, inst := { s.inst with memory := reply.memory } }
    match reply.result with
    | .error trap => return .done (.error trap) updated
    | .ok result =>
      checkResult ty.result result
      return .next { updated with frame := { s.frame with stack := pushResult stack result } }
  else
    let fn ← index m.functions (i - m.imports.size)
    let frame ← newFrame fn ty args limits
    return .next { s with frame, callers := { s.frame with stack } :: s.callers }

private def setLocal (s : State σ) (i : Nat) (keep : Bool) : Except Trap (Step σ) := do
  let value :: rest := s.frame.stack | throw .stackUnderflow
  let old ← index s.frame.locals i
  if old.type != value.type then throw .typeMismatch
  let locals := s.frame.locals.setIfInBounds i value
  let stack := if keep then s.frame.stack else rest
  return .next { s with frame := { s.frame with locals, stack } }

private def popI32 (stack : List Value) : Except Trap (BitVec 32 × List Value) :=
  match stack with
  | .i32 value :: rest => .ok (value, rest)
  | [] => .error .stackUnderflow
  | _ => .error .typeMismatch

private def outputStack (s : State σ) (stack : List Value) : Step σ :=
  .next { s with frame := { s.frame with stack } }

private def memoryInit (s : State σ) (segment : Nat) : Except Trap (Step σ) := do
  let bytes ← index s.inst.data segment
  let (count, rest) ← popI32 s.frame.stack
  let (source, rest) ← popI32 rest
  let (dest, stack) ← popI32 rest
  let some memory := s.inst.memory | throw .noMemory
  if source.toNat + count.toNat > bytes.size || dest.toNat + count.toNat > memory.bytes.size then
    throw (.memory .outOfBounds)
  let written := readByteArray bytes source.toNat count.toNat
  let memory := some { memory with bytes := writeRange memory.bytes dest.toNat written }
  return .next { s with inst := { s.inst with memory }, frame := { s.frame with stack } }

private def tableInit (s : State σ) (segment : Nat) : Except Trap (Step σ) := do
  let functions ← index s.inst.elements segment
  let (count, rest) ← popI32 s.frame.stack
  let (source, rest) ← popI32 rest
  let (dest, stack) ← popI32 rest
  let some table := s.inst.table | throw .noTable
  if source.toNat + count.toNat > functions.size || dest.toNat + count.toNat > table.size then
    throw .badIndex
  let slice := functions.extract source.toNat (source.toNat + count.toNat)
  let table := some (writeRange table dest.toNat (slice.map some))
  return .next { s with inst := { s.inst with table }, frame := { s.frame with stack } }

private def tableCopy (s : State σ) : Except Trap (Step σ) := do
  let (count, rest) ← popI32 s.frame.stack
  let (source, rest) ← popI32 rest
  let (dest, stack) ← popI32 rest
  let some table := s.inst.table | throw .noTable
  if source.toNat + count.toNat > table.size || dest.toNat + count.toNat > table.size then
    throw .badIndex
  let slice := table.extract source.toNat (source.toNat + count.toNat)
  let table := some (writeRange table dest.toNat slice)
  return .next { s with inst := { s.inst with table }, frame := { s.frame with stack } }

private def instruction (m : Module) (host : Host σ) (limits : LimitsConfig) (s : State σ) :
    Instr → Except Trap (Step σ)
  | .unreachable => .error .unreachable
  | .nop => .ok (.next s)
  | .const value => .ok (outputStack s (value :: s.frame.stack))
  | .numeric op => return outputStack s (← Operands.evalNumeric op s.frame.stack)
  | .memory (.init segment) => memoryInit s segment
  | .memory (.dataDrop segment) => do
    let _ ← index s.inst.data segment
    return .next { s with inst := { s.inst with
      data := s.inst.data.setIfInBounds segment ByteArray.empty } }
  | .memory op => do
    let (memory, stack) ← Operands.evalMemory op s.inst.memory s.frame.stack
    return .next { s with inst := { s.inst with memory }, frame := { s.frame with stack } }
  | .block result body => .ok (.next { s with frame := enter s.frame .block result body })
  | .loop result body => .ok (.next { s with frame := enter s.frame (.loop body) result body })
  | .ite result yes no => do
    let (cond, stack) ← popI32 s.frame.stack
    let body := if cond = 0 then no else yes
    return .next { s with frame := enter { s.frame with stack } .block result body }
  | .br depth => branch s depth
  | .brIf depth => do
    let (cond, stack) ← popI32 s.frame.stack
    let s := { s with frame := { s.frame with stack } }
    if cond = 0 then return .next s else branch s depth
  | .brTable targets other => do
    let (cond, stack) ← popI32 s.frame.stack
    branch { s with frame := { s.frame with stack } } (targets[cond.toNat]?.getD other)
  | .ret => return finish s (← takeResult s.frame.result s.frame.stack)
  | .call i => call m host limits s i
  | .callIndirect expected => do
    let (i, stack) ← popI32 s.frame.stack
    let some table := s.inst.table | throw .noTable
    let some fn ← index table i.toNat | throw .uninitializedElement
    let ty ← functionType m fn
    let expectedType ← index m.types expected
    if ty != expectedType then throw .indirectCallTypeMismatch
    call m host limits { s with frame := { s.frame with stack } } fn
  | .drop =>
    match s.frame.stack with
    | _ :: stack => .ok (outputStack s stack)
    | [] => .error .stackUnderflow
  | .select => do
    let (cond, rhs :: lhs :: stack) ← popI32 s.frame.stack | throw .stackUnderflow
    if lhs.type != rhs.type then throw .typeMismatch
    return outputStack s ((if cond = 0 then rhs else lhs) :: stack)
  | .localGet i => return outputStack s ((← index s.frame.locals i) :: s.frame.stack)
  | .localSet i => setLocal s i false
  | .localTee i => setLocal s i true
  | .globalGet i => return outputStack s ((← index s.inst.globals i) :: s.frame.stack)
  | .globalSet i => do
    let decl ← index m.globals i
    if !decl.mutable then throw .immutableGlobal
    let value :: stack := s.frame.stack | throw .stackUnderflow
    if decl.init.type != value.type then throw .typeMismatch
    let globals := s.inst.globals.setIfInBounds i value
    return .next { s with inst := { s.inst with globals }, frame := { s.frame with stack } }
  | .tableInit segment => tableInit s segment
  | .elemDrop segment => do
    let _ ← index s.inst.elements segment
    return .next { s with inst := { s.inst with
      elements := s.inst.elements.setIfInBounds segment #[] } }
  | .tableCopy => tableCopy s

def step (m : Module) (host : Host σ) (limits : LimitsConfig) (state : State σ) : Step σ :=
  let result := match state.frame.code with
    | [] => naturalEnd state
    | op :: code => instruction m host limits { state with frame := { state.frame with code } } op
  match result with
  | .error trap => .done (.error trap) state
  | .ok next => next

def run (m : Module) (host : Host σ) (limits : LimitsConfig) :
    Nat → State σ → Except Trap (Option Value) × State σ
  | 0, state => (.error .outOfFuel, state)
  | fuel+1, state =>
    match step m host limits state with
    | .next state => run m host limits fuel state
    | .done result state => (result, state)

/-- Raising the step limit preserves any successful run and its state. -/
theorem run_ok_more_fuel (m : Module) (host : Host σ) (limits : LimitsConfig)
    (fuel extra : Nat) (state returned : State σ) (value : Option Value)
    (success : run m host limits fuel state = (.ok value, returned)) :
    run m host limits (fuel + extra) state = (.ok value, returned) := by
  induction fuel generalizing state with
  | zero => simp [run] at success
  | succ fuel ih =>
    rw [Nat.succ_add, run]
    cases h : step m host limits state with
    | next next =>
      rw [run, h] at success
      exact ih next success
    | done result final =>
      rwa [run, h] at success

theorem constant_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (value : Value) (rest : List Instr) :
    step m host limits { state with frame := { state.frame with code := .const value :: rest } } =
      .next { state with frame := { state.frame with code := rest, stack := value :: state.frame.stack } } :=
  rfl

theorem nop_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) :
    step m host limits { state with frame := { state.frame with code := .nop :: rest } } =
      .next { state with frame := { state.frame with code := rest } } :=
  rfl

theorem unreachable_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) :
    let failing := { state with frame := { state.frame with code := .unreachable :: rest } }
    step m host limits failing = .done (.error .unreachable) failing :=
  rfl

theorem drop_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) :
    let before := { state with frame := { state.frame with code := .drop :: rest } }
    step m host limits before =
      match state.frame.stack with
      | [] => .done (.error .stackUnderflow) before
      | _ :: stack => .next { state with frame := { state.frame with stack, code := rest } } := by
  cases h : state.frame.stack <;> simp [step, instruction, outputStack, h]

theorem select_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (cond : BitVec 32) (lhs rhs : Value)
    (sameType : lhs.type = rhs.type) :
    step m host limits { state with frame := { state.frame with
      code := .select :: rest, stack := .i32 cond :: rhs :: lhs :: state.frame.stack } } =
      .next { state with frame := { state.frame with
        code := rest
        stack := (if cond = 0 then rhs else lhs) :: state.frame.stack } } := by
  simp [step, instruction, popI32, outputStack, sameType] <;> rfl

theorem local_get_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (i : Nat) :
    let before := { state with frame := { state.frame with code := .localGet i :: rest } }
    step m host limits before =
      match state.frame.locals[i]? with
      | none => .done (.error .badIndex) before
      | some value => .next { state with frame := { state.frame with
          code := rest, stack := value :: state.frame.stack } } := by
  cases h : state.frame.locals[i]? <;> simp [step, instruction, index, h, outputStack] <;> rfl

theorem global_get_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (i : Nat) :
    let before := { state with frame := { state.frame with code := .globalGet i :: rest } }
    step m host limits before =
      match state.inst.globals[i]? with
      | none => .done (.error .badIndex) before
      | some value => .next { state with frame := { state.frame with
          code := rest, stack := value :: state.frame.stack } } := by
  cases h : state.inst.globals[i]? <;> simp [step, instruction, index, h, outputStack] <;> rfl

/-- Covers both decoded local writes. A tee keeps the input on the stack. -/
theorem local_write_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (i : Nat) (keep : Bool) :
    let op := if keep then Instr.localTee i else Instr.localSet i
    let before := { state with frame := { state.frame with code := op :: rest } }
    step m host limits before =
      match state.frame.stack with
      | [] => .done (.error .stackUnderflow) before
      | value :: tail =>
        match state.frame.locals[i]? with
        | none => .done (.error .badIndex) before
        | some old =>
          if old.type = value.type then
            .next { state with frame := { state.frame with
              locals := state.frame.locals.setIfInBounds i value
              stack := if keep then value :: tail else tail
              code := rest } }
          else .done (.error .typeMismatch) before := by
  cases keep <;> cases hs : state.frame.stack with
  | nil => simp [step, instruction, setLocal, hs] <;> rfl
  | cons value tail =>
    cases hl : state.frame.locals[i]? with
    | none => simp [step, instruction, setLocal, index, hs, hl] <;> rfl
    | some old =>
      by_cases hty : old.type = value.type <;>
        simp [step, instruction, setLocal, index, hs, hl, hty] <;> rfl

theorem global_set_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (i : Nat) :
    let before := { state with frame := { state.frame with code := .globalSet i :: rest } }
    step m host limits before =
      match m.globals[i]? with
      | none => .done (.error .badIndex) before
      | some decl =>
        if decl.mutable then
          match state.frame.stack with
          | [] => .done (.error .stackUnderflow) before
          | value :: tail =>
            if decl.init.type = value.type then
              .next { state with
                inst := { state.inst with globals := state.inst.globals.setIfInBounds i value }
                frame := { state.frame with stack := tail, code := rest } }
            else .done (.error .typeMismatch) before
        else .done (.error .immutableGlobal) before := by
  cases hg : m.globals[i]? with
  | none => simp [step, instruction, index, hg] <;> rfl
  | some decl =>
    cases hm : decl.mutable with
    | false => simp [step, instruction, index, hg, hm] <;> rfl
    | true =>
      cases hs : state.frame.stack with
      | nil => simp [step, instruction, index, hg, hm, hs] <;> rfl
      | cons value tail =>
        by_cases hty : decl.init.type = value.type <;>
          simp [step, instruction, index, hg, hm, hs, hty] <;> rfl

theorem branch_to_loop (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (depth : Nat) (rest body : List Instr) (target : Label)
    (outer : List Label) (selected : state.frame.labels.drop depth = target :: outer)
    (loop : target.kind = .loop body) :
    step m host limits { state with frame := { state.frame with code := .br depth :: rest } } =
      .next { state with frame := { state.frame with
        stack := target.base, labels := target :: outer, code := body } } := by
  have inside : depth ≠ state.frame.labels.length := by
    intro h
    simp [h] at selected
  simp [step, instruction, branch, inside, selected, loop] <;> rfl

theorem branch_bad_depth (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (depth : Nat) (rest : List Instr) (beyond : state.frame.labels.length < depth) :
    let before := { state with frame := { state.frame with code := .br depth :: rest } }
    step m host limits before = .done (.error .badBranch) before := by
  have empty : state.frame.labels.drop depth = [] :=
    List.drop_eq_nil_of_le (Nat.le_of_lt beyond)
  simp [step, instruction, branch, Nat.ne_of_gt beyond, empty] <;> rfl

theorem branch_to_block (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (depth : Nat) (rest : List Instr) (target : Label)
    (outer : List Label) (selected : state.frame.labels.drop depth = target :: outer)
    (block : target.kind = .block) :
    let before := { state with frame := { state.frame with code := .br depth :: rest } }
    let next := fun (result : Option Value) =>
      Step.next { state with frame := { state.frame with
        stack := result.toList ++ target.base, labels := outer, code := target.continuation } }
    step m host limits before =
      match target.result, state.frame.stack with
      | none, _ => next none
      | some _, [] => .done (.error .stackUnderflow) before
      | some ty, value :: _ =>
        if value.type = ty then next (some value)
        else .done (.error .typeMismatch) before := by
  have inside : depth ≠ state.frame.labels.length := by
    intro h
    simp [h] at selected
  cases hr : target.result with
  | none => simp [step, instruction, branch, inside, selected, block, takeResult, pushResult, hr] <;> rfl
  | some ty =>
    cases hs : state.frame.stack with
    | nil =>
      simp [step, instruction, branch, inside, selected, block, takeResult, pushResult, hr, hs] <;> rfl
    | cons value tail =>
      by_cases hty : value.type = ty <;>
        simp [step, instruction, branch, inside, selected, block, takeResult, pushResult, hr, hs, hty] <;>
        rfl

theorem branch_to_function (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) :
    let before := { state with frame := { state.frame with
      code := .br state.frame.labels.length :: rest } }
    let next := fun (result : Option Value) =>
      match state.callers with
      | [] => Step.done (.ok result) { state with frame := { state.frame with code := rest } }
      | caller :: callers =>
        .next { state with frame := { caller with stack := result.toList ++ caller.stack }, callers }
    step m host limits before =
      match state.frame.result, state.frame.stack with
      | none, _ => next none
      | some _, [] => .done (.error .stackUnderflow) before
      | some ty, value :: _ =>
        if value.type = ty then next (some value)
        else .done (.error .typeMismatch) before := by
  cases hr : state.frame.result with
  | none => simp [step, instruction, branch, takeResult, finish, pushResult, hr] <;> rfl
  | some ty =>
    cases hs : state.frame.stack with
    | nil => simp [step, instruction, branch, takeResult, hr, hs] <;> rfl
    | cons value tail =>
      by_cases hty : value.type = ty <;>
        simp [step, instruction, branch, takeResult, finish, pushResult, hr, hs, hty] <;>
        rfl

theorem branch_if_zero (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (depth : Nat) (rest : List Instr) :
    step m host limits { state with frame := { state.frame with
      code := .brIf depth :: rest, stack := .i32 0 :: state.frame.stack } } =
      .next { state with frame := { state.frame with code := rest } } := by
  simp [step, instruction, popI32]
  rfl

private def exportType (m : Module) (name : String) (args : Array Value) :
    Except Trap (Export × FuncType) := do
  let some exported := m.exports.find? fun item => item.name = name && item.kind = .func
    | throw .unknownExport
  let ty ← functionType m exported.index
  if args.map Value.type != ty.params then throw .typeMismatch
  return (exported, ty)

private def startExport (m : Module) (inst : Instance) (host : Host σ) (initial : σ)
    (exported : Export) (ty : FuncType) (args : Array Value) (limits : LimitsConfig) :
    Except Trap (Step σ) :=
  let caller : Frame := { result := ty.result, stack := args.toList.reverse }
  let state : State σ := { frame := caller, inst, host := initial }
  call m host limits state exported.index

private def finishExport (m : Module) (host : Host σ) (initial : σ)
    (fuel : Nat) (limits : LimitsConfig) (begun : Except Trap (Step σ)) :
    Except Trap (Option Value) × σ :=
  match begun with
  | .error trap => (.error trap, initial)
  | .ok (.done result updated) => (result, updated.host)
  | .ok (.next state) =>
    let (result, updated) := run m host limits fuel state
    (result, updated.host)

/-- Run an export after instantiation, keeping host effects available for frame rollback. -/
def runExportOnInstance (m : Module) (inst : Instance) (host : Host σ) (initial : σ)
    (name : String) (args : Array Value) (fuel : Nat) (limits : LimitsConfig := {}) :
    Except Trap (Option Value) × σ :=
  finishExport m host initial fuel limits do
    let (exported, ty) ← exportType m name args
    startExport m inst host initial exported ty args limits

def runExport (m : Module) (host : Host σ) (initial : σ) (name : String)
    (args : Array Value) (fuel : Nat) (limits : LimitsConfig := {}) :
    Except Trap (Option Value × σ) :=
  let (result, updated) := finishExport m host initial fuel limits do
    let (exported, ty) ← exportType m name args
    let inst ← instantiate m limits
    startExport m inst host initial exported ty args limits
  result.map (·, updated)

private theorem startExport_defined (m : Module) (host : Host σ) (initial : σ)
    (args : Array Value) (limits : LimitsConfig)
    (entry : Export) (ty : FuncType) (fn : Function) (inst : Instance)
    (foundType : functionType m entry.index = .ok ty)
    (argumentTypes : args.map Value.type = ty.params)
    (defined : m.imports.size ≤ entry.index)
    (foundFunction : m.functions[entry.index - m.imports.size]? = some fn)
    (capacity : fn.locals.foldl (fun n (count, _) => n + count) args.size ≤ limits.locals) :
    let locals := fn.locals.foldl (fun acc (count, kind) => acc ++ Array.replicate count kind.zero) args
    let start : State σ :=
      { frame := { result := ty.result, locals, code := fn.body }
        callers := [{ result := ty.result }]
        inst
        host := initial }
    startExport m inst host initial entry ty args limits = .ok (.next start) := by
  have length : ty.params.size = args.size := by
    simpa using (congrArg Array.size argumentTypes).symm
  have taken : takeArguments ty.params args.toList.reverse = .ok (args, []) := by
    have bound : args.toList.reverse.length ≤ args.size := by simp
    simp [takeArguments, length, List.take_of_length_le bound, List.drop_of_length_le bound,
      argumentTypes, Pure.pure, Except.pure]
  have indexed : index m.functions (entry.index - m.imports.size) = .ok fn := by
    simp [index, foundFunction]
  have frame : newFrame fn ty args limits =
      .ok ⟨ty.result, [],
        fn.locals.foldl (fun acc (count, kind) => acc ++ Array.replicate count kind.zero) args,
        fn.body, []⟩ := by
    simp only [newFrame, ite_eq_right (Nat.not_lt.mpr capacity)]
    rfl
  simp [startExport, call, foundType, taken, indexed, Nat.not_lt.mpr defined, frame,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A defined export on an existing instance runs from its decoded argument
    frame and preserves the final host state for either outcome. -/
theorem runExportOnInstance_defined (m : Module) (host : Host σ) (initial : σ) (name : String)
    (args : Array Value) (fuel : Nat) (limits : LimitsConfig)
    (entry : Export) (ty : FuncType) (fn : Function) (inst : Instance)
    (foundExport : (m.exports.find? fun item => item.name = name && item.kind = .func) = some entry)
    (foundType : functionType m entry.index = .ok ty)
    (argumentTypes : args.map Value.type = ty.params)
    (defined : m.imports.size ≤ entry.index)
    (foundFunction : m.functions[entry.index - m.imports.size]? = some fn)
    (capacity : fn.locals.foldl (fun n (count, _) => n + count) args.size ≤ limits.locals) :
    let locals := fn.locals.foldl (fun acc (count, kind) => acc ++ Array.replicate count kind.zero) args
    let start : State σ :=
      { frame := { result := ty.result, locals, code := fn.body }
        callers := [{ result := ty.result }]
        inst
        host := initial }
    let (result, updated) := run m host limits fuel start
    runExportOnInstance m inst host initial name args fuel limits = (result, updated.host) := by
  have begun := startExport_defined m host initial args limits entry ty fn inst
    foundType argumentTypes defined foundFunction capacity
  simp [runExportOnInstance, finishExport, exportType, foundExport, foundType, argumentTypes,
    begun, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A defined export starts its body with the decoded arguments and zeroed
    locals in the instantiated module. -/
theorem runExport_defined (m : Module) (host : Host σ) (initial : σ) (name : String)
    (args : Array Value) (fuel : Nat) (limits : LimitsConfig)
    (entry : Export) (ty : FuncType) (fn : Function) (inst : Instance)
    (foundExport : (m.exports.find? fun item => item.name = name && item.kind = .func) = some entry)
    (foundType : functionType m entry.index = .ok ty)
    (argumentTypes : args.map Value.type = ty.params)
    (defined : m.imports.size ≤ entry.index)
    (foundFunction : m.functions[entry.index - m.imports.size]? = some fn)
    (initialized : instantiate m limits = .ok inst)
    (capacity : fn.locals.foldl (fun n (count, _) => n + count) args.size ≤ limits.locals) :
    let locals := fn.locals.foldl (fun acc (count, kind) => acc ++ Array.replicate count kind.zero) args
    let start : State σ :=
      { frame := { result := ty.result, locals, code := fn.body }
        callers := [{ result := ty.result }]
        inst
        host := initial }
    let (result, updated) := run m host limits fuel start
    runExport m host initial name args fuel limits = result.map (·, updated.host) := by
  have begun := startExport_defined m host initial args limits entry ty fn inst
    foundType argumentTypes defined foundFunction capacity
  simp [runExport, finishExport, exportType, foundExport, foundType, argumentTypes,
    initialized, begun, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem numeric_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (op : Numeric) (stack result : List Value) (rest : List Instr)
    (evaluated : Operands.evalNumeric op stack = .ok result) :
    step m host limits { state with frame := { state.frame with
      code := .numeric op :: rest, stack } } =
      .next { state with frame := { state.frame with code := rest, stack := result } } := by
  simp [step, instruction, outputStack, evaluated, Bind.bind, Except.bind,
    Pure.pure, Except.pure] <;> rfl

theorem integer_binary_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (width : ValType) (op : Integer.BinOp)
    (lhs rhs : BitVec (Operands.bits width))
    (tail : List Value) (rest : List SorobanLean.Wasm.Instr) :
    let before := { state with frame := { state.frame with
      stack := Operands.pack width rhs :: Operands.pack width lhs :: tail, code := .numeric (.bin width op) :: rest } }
    VM.step m host limits before =
      match Integer.evalBin op lhs rhs with
      | .ok value => .next { state with frame := { state.frame with
          code := rest, stack := Operands.pack width value :: tail } }
      | .error trap => .done (.error (.integer trap)) before := by
  have evaluated : Operands.evalNumeric (.bin width op) (Operands.pack width rhs :: Operands.pack width lhs :: tail) =
      (Integer.evalBin op lhs rhs |>.mapError Trap.integer
        |>.map (fun value => Operands.pack width value :: tail)) := by
    cases result : Integer.evalBin op lhs rhs <;>
      simp [Operands.evalNumeric, result, Bind.bind, Except.bind,
        Pure.pure, Except.pure, Except.mapError, Except.map]

  cases result : Integer.evalBin op lhs rhs <;>
    simp [step, instruction, outputStack, evaluated, result, Bind.bind, Except.bind,
      Pure.pure, Except.pure, Except.mapError, Except.map] <;> rfl

theorem i64_add_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (lhs rhs : BitVec 64) :
    step m host limits { state with frame := { state.frame with
      code := .numeric (.bin .i64 .add) :: rest, stack := .i64 rhs :: .i64 lhs :: state.frame.stack } } =
      .next { state with frame := { state.frame with
        code := rest
        stack := .i64 (lhs + rhs) :: state.frame.stack } } := by
  have operandResult :
      Operands.evalNumeric (.bin .i64 .add) (.i64 rhs :: .i64 lhs :: state.frame.stack) =
        .ok (.i64 (lhs + rhs) :: state.frame.stack) :=
    Operands.add_step .i64 lhs rhs state.frame.stack
  simp [step, instruction, operandResult, outputStack] <;> rfl

theorem block_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (result : Option ValType) (body rest : List Instr) :
    step m host limits { state with frame := { state.frame with code := .block result body :: rest } } =
      .next { state with frame := { state.frame with
        code := body
        labels := ⟨.block, result, state.frame.stack, rest⟩ :: state.frame.labels } } :=
  rfl

theorem loop_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (result : Option ValType) (body rest : List Instr) :
    step m host limits { state with frame := { state.frame with code := .loop result body :: rest } } =
      .next { state with frame := { state.frame with
        code := body
        labels := ⟨.loop body, result, state.frame.stack, rest⟩ :: state.frame.labels } } :=
  rfl

theorem if_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (result : Option ValType) (yes no rest : List Instr) :
    let before := { state with frame := { state.frame with code := .ite result yes no :: rest } }
    step m host limits before =
      match state.frame.stack with
      | [] => .done (.error .stackUnderflow) before
      | .i32 cond :: stack => .next { state with frame := { state.frame with
          stack
          code := if cond = 0 then no else yes
          labels := ⟨.block, result, stack, rest⟩ :: state.frame.labels } }
      | .i64 _ :: _ => .done (.error .typeMismatch) before := by
  cases hs : state.frame.stack with
  | nil => simp [step, instruction, popI32, hs] <;> rfl
  | cons value stack =>
    cases value <;> simp [step, instruction, popI32, hs, enter] <;> rfl

theorem return_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) :
    let before := { state with frame := { state.frame with code := .ret :: rest } }
    let branchState := { state with frame := { state.frame with
      code := .br state.frame.labels.length :: rest } }
    step m host limits before =
      match step m host limits branchState with
      | .done (.error trap) _ => .done (.error trap) before
      | other => other := by
  simp [step, instruction, branch]
  cases hr : takeResult state.frame.result state.frame.stack with
  | error trap => first | rfl | simp [hr]
  | ok result => cases hc : state.callers <;> first | rfl | simp [hr, finish, hc]

theorem end_label_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (target : Label) (outer : List Label)
    (labels : state.frame.labels = target :: outer) :
    let before := { state with frame := { state.frame with code := [] } }
    let next := fun (result : Option Value) =>
      let stack := result.toList ++ target.base
      if state.frame.stack = stack then
        Step.next { state with frame := { state.frame with
          stack, labels := outer, code := target.continuation } }
      else .done (.error .typeMismatch) before
    step m host limits before =
      match target.result, state.frame.stack with
      | none, _ => next none
      | some _, [] => .done (.error .stackUnderflow) before
      | some ty, value :: _ =>
        if value.type = ty then next (some value)
        else .done (.error .typeMismatch) before := by
  cases hr : target.result with
  | none =>
    by_cases hs : state.frame.stack = target.base <;>
      simp [step, naturalEnd, labels, takeResult, pushResult, hr, hs] <;> rfl
  | some ty =>
    cases hs : state.frame.stack with
    | nil => simp [step, naturalEnd, labels, takeResult, hr, hs] <;> rfl
    | cons value tail =>
      by_cases hty : value.type = ty
      · by_cases hbase : tail = target.base <;>
          simp [step, naturalEnd, labels, takeResult, pushResult, hr, hs, hty, hbase] <;> rfl
      · simp [step, naturalEnd, labels, takeResult, hr, hs, hty] <;> rfl

theorem end_function_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (labels : state.frame.labels = []) :
    let before := { state with frame := { state.frame with code := [] } }
    let next := fun (result : Option Value) =>
      if state.frame.stack = result.toList then
        match state.callers with
        | [] => Step.done (.ok result) before
        | caller :: callers =>
          .next { state with frame := { caller with stack := result.toList ++ caller.stack }, callers }
      else .done (.error .typeMismatch) before
    step m host limits before =
      match state.frame.result, state.frame.stack with
      | none, _ => next none
      | some _, [] => .done (.error .stackUnderflow) before
      | some ty, value :: _ =>
        if value.type = ty then next (some value)
        else .done (.error .typeMismatch) before := by
  cases hr : state.frame.result with
  | none => cases hs : state.frame.stack <;> cases hc : state.callers <;>
      simp [step, naturalEnd, labels, takeResult, finish, pushResult, hr, hs] <;> (try rw [hc]) <;> rfl
  | some ty =>
    cases hs : state.frame.stack with
    | nil => simp [step, naturalEnd, labels, takeResult, hr, hs] <;> rfl
    | cons value tail =>
      by_cases hty : value.type = ty
      · by_cases htail : tail = [] <;> cases hc : state.callers <;>
          simp [step, naturalEnd, labels, takeResult, finish, pushResult, hr, hs, hty, htail] <;>
          (try rw [hc]) <;> rfl
      · simp [step, naturalEnd, labels, takeResult, hr, hs, hty] <;> rfl

/-- A branch's own failure reports the pre-step state chosen by its caller. -/
private theorem branch_trap_state (state first second : State σ) (depth : Nat) :
    (match branch state depth with
    | .error trap => Step.done (.error trap) first
    | .ok next => next) =
    match (match branch state depth with
      | .error trap => Step.done (.error trap) second
      | .ok next => next) with
    | .done (.error trap) _ => .done (.error trap) first
    | other => other := by
  by_cases hf : depth = state.frame.labels.length
  · cases hr : takeResult state.frame.result state.frame.stack with
    | error trap => simp [branch, hf, hr] <;> rfl
    | ok result => cases hc : state.callers <;> simp [branch, hf, hr, finish, hc] <;> rfl
  · cases hl : state.frame.labels.drop depth with
    | nil => simp [branch, hf, hl] <;> rfl
    | cons target outer =>
      cases hk : target.kind with
      | loop body => simp [branch, hf, hl, hk] <;> rfl
      | block =>
        cases hr : takeResult target.result state.frame.stack <;>
          simp [branch, hf, hl, hk, hr] <;> rfl

theorem branch_if_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (depth : Nat) (rest : List Instr) :
    let before := { state with frame := { state.frame with code := .brIf depth :: rest } }
    step m host limits before =
      match state.frame.stack with
      | [] => .done (.error .stackUnderflow) before
      | .i64 _ :: _ => .done (.error .typeMismatch) before
      | .i32 cond :: stack =>
        if cond = 0 then .next { state with frame := { state.frame with stack, code := rest } }
        else
          let branchState := { state with frame := { state.frame with
            stack, code := .br depth :: rest } }
          match step m host limits branchState with
          | .done (.error trap) _ => .done (.error trap) before
          | other => other := by
  cases hs : state.frame.stack with
  | nil => simp [step, instruction, popI32, hs] <;> rfl
  | cons value stack =>
    cases value with
    | i64 _ => simp [step, instruction, popI32, hs] <;> rfl
    | i32 cond =>
      by_cases hz : cond = 0#32
      · simp [step, instruction, popI32, hs, hz] <;> rfl
      · simp [step, instruction, popI32, hs, hz]
        apply branch_trap_state

theorem branch_table_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (targets : Array Nat) (fallback : Nat) (rest : List Instr) :
    let before := { state with frame := { state.frame with code := .brTable targets fallback :: rest } }
    step m host limits before =
      match state.frame.stack with
      | [] => .done (.error .stackUnderflow) before
      | .i64 _ :: _ => .done (.error .typeMismatch) before
      | .i32 cond :: stack =>
        let depth := targets[cond.toNat]?.getD fallback
        let branchState := { state with frame := { state.frame with stack, code := .br depth :: rest } }
        match step m host limits branchState with
        | .done (.error trap) _ => .done (.error trap) before
        | other => other := by
  cases hs : state.frame.stack with
  | nil => simp [step, instruction, popI32, hs] <;> rfl
  | cons value stack =>
    cases value with
    | i64 _ => simp [step, instruction, popI32, hs] <;> rfl
    | i32 cond =>
      simp [step, instruction, popI32, hs]
      apply branch_trap_state
/-- `memory.init` checks the segment before the memory and both ranges before the copy. -/
theorem memory_init_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (segment : Nat) (count source dest : BitVec 32) :
    let before := { state with frame := { state.frame with
      code := .memory (.init segment) :: rest
      stack := .i32 count :: .i32 source :: .i32 dest :: state.frame.stack } }
    step m host limits before =
      match state.inst.data[segment]? with
      | none => .done (.error .badIndex) before
      | some bytes =>
        match state.inst.memory with
        | none => .done (.error .noMemory) before
        | some memory =>
          if source.toNat + count.toNat ≤ bytes.size ∧ dest.toNat + count.toNat ≤ memory.bytes.size then
            let written := (bytes.data.extract source.toNat (source.toNat + count.toNat)).map UInt8.toBitVec
            let updated := { memory with bytes := writeRange memory.bytes dest.toNat written }
            .next { state with
              frame := { state.frame with code := rest }
              inst := { state.inst with memory := some updated } }
          else .done (.error (.memory .outOfBounds)) before := by
  cases hd : state.inst.data[segment]? with
  | none => simp [step, instruction, memoryInit, index, hd] <;> rfl
  | some bytes =>
    cases hm : state.inst.memory with
    | none => simp [step, instruction, memoryInit, index, popI32, hd, hm] <;> rfl
    | some memory =>
      by_cases hs : source.toNat + count.toNat ≤ bytes.size <;>
        by_cases ht : dest.toNat + count.toNat ≤ memory.bytes.size <;>
        simp [step, instruction, memoryInit, index, popI32, readByteArray, hd, hm,
          hs, ht, Nat.not_lt.mpr, Nat.lt_of_not_ge] <;> rfl

/-- An existing data segment becomes empty. An invalid segment traps before any update. -/
theorem data_drop_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (segment : Nat) :
    let before := { state with frame := { state.frame with code := .memory (.dataDrop segment) :: rest } }
    step m host limits before =
      match state.inst.data[segment]? with
      | none => .done (.error .badIndex) before
      | some _ => .next { state with
          frame := { state.frame with code := rest }
          inst := { state.inst with data := state.inst.data.setIfInBounds segment ByteArray.empty } } := by
  cases h : state.inst.data[segment]? <;> simp [step, instruction, index, h] <;> rfl

/-- `table.init` validates a passive segment and both ranges before writing entries. -/
theorem table_init_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (segment : Nat) (count source dest : BitVec 32) :
    let before := { state with frame := { state.frame with
      code := .tableInit segment :: rest
      stack := .i32 count :: .i32 source :: .i32 dest :: state.frame.stack } }
    step m host limits before =
      match state.inst.elements[segment]? with
      | none => .done (.error .badIndex) before
      | some functions =>
        match state.inst.table with
        | none => .done (.error .noTable) before
        | some table =>
          if source.toNat + count.toNat ≤ functions.size ∧ dest.toNat + count.toNat ≤ table.size then
            let written := (functions.extract source.toNat (source.toNat + count.toNat)).map some
            .next { state with
              frame := { state.frame with code := rest }
              inst := { state.inst with table := some (writeRange table dest.toNat written) } }
          else .done (.error .badIndex) before := by
  cases he : state.inst.elements[segment]? with
  | none => simp [step, instruction, tableInit, index, he] <;> rfl
  | some functions =>
    cases ht : state.inst.table with
    | none => simp [step, instruction, tableInit, index, popI32, he, ht] <;> rfl
    | some table =>
      by_cases hs : source.toNat + count.toNat ≤ functions.size <;>
        by_cases hd : dest.toNat + count.toNat ≤ table.size <;>
        simp [step, instruction, tableInit, index, popI32, he, ht, hs, hd,
          Nat.not_lt.mpr, Nat.lt_of_not_ge] <;> rfl

/-- An existing element segment becomes empty. An invalid segment traps before any update. -/
theorem elem_drop_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (segment : Nat) :
    let before := { state with frame := { state.frame with code := .elemDrop segment :: rest } }
    step m host limits before =
      match state.inst.elements[segment]? with
      | none => .done (.error .badIndex) before
      | some _ => .next { state with
          frame := { state.frame with code := rest }
          inst := { state.inst with elements := state.inst.elements.setIfInBounds segment #[] } } := by
  cases h : state.inst.elements[segment]? <;> simp [step, instruction, index, h] <;> rfl

/-- `table.copy` reads the source slice from the old table, including if the ranges overlap. -/
theorem table_copy_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (count source dest : BitVec 32) :
    let before := { state with frame := { state.frame with
      code := .tableCopy :: rest
      stack := .i32 count :: .i32 source :: .i32 dest :: state.frame.stack } }
    step m host limits before =
      match state.inst.table with
      | none => .done (.error .noTable) before
      | some table =>
        if source.toNat + count.toNat ≤ table.size ∧ dest.toNat + count.toNat ≤ table.size then
          let written := table.extract source.toNat (source.toNat + count.toNat)
          .next { state with
            frame := { state.frame with code := rest }
            inst := { state.inst with table := some (writeRange table dest.toNat written) } }
        else .done (.error .badIndex) before := by
  cases ht : state.inst.table with
  | none => simp [step, instruction, tableCopy, popI32, ht] <;> rfl
  | some table =>
    by_cases hs : source.toNat + count.toNat ≤ table.size <;>
      by_cases hd : dest.toNat + count.toNat ≤ table.size <;>
      simp [step, instruction, tableCopy, popI32, ht, hs, hd,
        Nat.not_lt.mpr, Nat.lt_of_not_ge] <;> rfl

/-- A direct import call checks arguments before entering the host. A host error keeps its
returned memory and host state. A VM argument or result type error keeps the original state. -/
theorem call_import_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (i : Nat) (ty : FuncType) (imported : Import)
    (isImport : i < m.imports.size) (foundImport : m.imports[i]? = some imported)
    (foundType : functionType m i = .ok ty) :
    let before := { state with frame := { state.frame with code := .call i :: rest } }
    let args := (state.frame.stack.take ty.params.size).reverse.toArray
    step m host limits before =
      if args.size ≠ ty.params.size then .done (.error .stackUnderflow) before
      else if args.map Value.type ≠ ty.params then .done (.error .typeMismatch) before
      else
        let reply := host imported args state.inst.memory state.host
        let updated := { state with
          host := reply.state
          inst := { state.inst with memory := reply.memory }
          frame := { state.frame with code := rest } }
        match reply.result with
        | .error trap => .done (.error trap) updated
        | .ok value =>
          if value.map Value.type = ty.result then
            .next { updated with frame := { updated.frame with
              stack := value.toList ++ state.frame.stack.drop ty.params.size } }
          else .done (.error .typeMismatch) before := by
  let args := (state.frame.stack.take ty.params.size).reverse.toArray
  have hi : index m.imports i = .ok imported := by unfold index; rw [foundImport]
  by_cases hsize : args.size = ty.params.size
  · by_cases htypes : args.map Value.type = ty.params
    · have taken : takeArguments ty.params state.frame.stack =
          .ok (args, state.frame.stack.drop ty.params.size) := by
        simp [args] at hsize htypes
        simp [takeArguments, args, hsize, htypes] <;> rfl
      cases hresult : (host imported args state.inst.memory state.host).result with
      | error trap =>
        simp [step, instruction, call, isImport, hi, foundType, taken]
        have hresultExpanded := hresult
        simp [args] at hsize htypes hresultExpanded
        simp [hsize, htypes, hresult, hresultExpanded] <;> rfl
      | ok value =>
        have hresultExpanded := hresult
        by_cases htype : value.map Value.type = ty.result <;>
          simp [step, instruction, call, isImport, hi, foundType, taken] <;>
          simp [args] at hsize htypes hresultExpanded <;>
          simp [hsize, htypes, hresult, hresultExpanded, checkResult, htype, pushResult] <;> rfl
    · have taken : takeArguments ty.params state.frame.stack = .error .typeMismatch := by
        simp [args] at hsize htypes
        simp [takeArguments, hsize, htypes] <;> rfl
      simp [step, instruction, call, foundType, taken]
      simp [args] at hsize htypes
      simp [hsize, htypes] <;> rfl
  · have taken : takeArguments ty.params state.frame.stack = .error .stackUnderflow := by
      simp [args] at hsize
      simp [takeArguments, hsize] <;> rfl
    simp [step, instruction, call, foundType, taken]
    simp [args] at hsize
    simp [hsize] <;> rfl

/-- A direct internal call either pushes a new frame or traps before changing the state. -/
theorem call_defined_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (i : Nat) (ty : FuncType) (fn : Function)
    (isDefined : m.imports.size ≤ i) (foundFunction : m.functions[i - m.imports.size]? = some fn)
    (foundType : functionType m i = .ok ty) :
    let before := { state with frame := { state.frame with code := .call i :: rest } }
    let args := (state.frame.stack.take ty.params.size).reverse.toArray
    let localsCount := fn.locals.foldl (fun n (count, _) => n + count) args.size
    step m host limits before =
      if args.size ≠ ty.params.size then .done (.error .stackUnderflow) before
      else if args.map Value.type ≠ ty.params then .done (.error .typeMismatch) before
      else if localsCount > limits.locals then .done (.error .resourceLimit) before
      else
        let locals := fn.locals.foldl (fun acc (count, kind) => acc ++ Array.replicate count kind.zero) args
        .next { state with
          frame := { result := ty.result, locals, code := fn.body }
          callers := { state.frame with code := rest, stack := state.frame.stack.drop ty.params.size } :: state.callers } := by
  let args := (state.frame.stack.take ty.params.size).reverse.toArray
  let localsCount := fn.locals.foldl (fun n (count, _) => n + count) args.size
  have hImport : ¬ i < m.imports.size := Nat.not_lt.mpr isDefined
  have hi : index m.functions (i - m.imports.size) = .ok fn := by
    unfold index
    rw [foundFunction]
  by_cases hsize : args.size = ty.params.size
  · by_cases htypes : args.map Value.type = ty.params
    · have taken : takeArguments ty.params state.frame.stack =
          .ok (args, state.frame.stack.drop ty.params.size) := by
        simp [args] at hsize htypes
        simp [takeArguments, args, hsize, htypes] <;> rfl
      by_cases hlocals : localsCount > limits.locals
      · have hframe : newFrame fn ty args limits = .error .resourceLimit := by
          simp only [newFrame, localsCount, ite_eq_left hlocals]
          rfl
        simp [step, instruction, call, hImport, hi, foundType, taken]
        simp [args, localsCount] at hsize htypes hlocals
        simp [hsize] at hlocals
        simp [hsize, htypes, hlocals, hframe] <;> rfl
      · let locals := fn.locals.foldl (fun acc (count, kind) => acc ++ Array.replicate count kind.zero) args
        have hframe : newFrame fn ty args limits = .ok { result := ty.result, locals, code := fn.body } := by
          simp only [newFrame, localsCount, ite_eq_right hlocals, locals]
          rfl
        simp [step, instruction, call, hImport, hi, foundType, taken]
        simp [args, localsCount] at hsize htypes hlocals
        simp [hsize] at hlocals
        simp [hsize, htypes, Nat.not_lt.mpr hlocals, hframe, locals, args] <;> rfl
    · have taken : takeArguments ty.params state.frame.stack = .error .typeMismatch := by
        simp [args] at hsize htypes
        simp [takeArguments, hsize, htypes] <;> rfl
      simp [step, instruction, call, foundType, taken]
      simp [args] at hsize htypes
      simp [hsize, htypes] <;> rfl
  · have taken : takeArguments ty.params state.frame.stack = .error .stackUnderflow := by
      simp [args] at hsize
      simp [takeArguments, hsize] <;> rfl
    simp [step, instruction, call, foundType, taken]
    simp [args] at hsize
    simp [hsize] <;> rfl

/-- A missing function or function type traps before the call reads its arguments. -/
theorem call_missing_type_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (i : Nat) (trap : Trap)
    (missingType : functionType m i = .error trap) :
    let before := { state with frame := { state.frame with code := .call i :: rest } }
    step m host limits before = .done (.error trap) before := by
  simp [step, instruction, call, missingType] <;> rfl

/-- An indirect call validates its table entry and signature before dispatching the callee. -/
theorem call_indirect_step (m : Module) (host : Host σ) (limits : LimitsConfig)
    (state : State σ) (rest : List Instr) (expected : Nat) (selector : BitVec 32) :
    let before := { state with frame := { state.frame with
      code := .callIndirect expected :: rest
      stack := .i32 selector :: state.frame.stack } }
    step m host limits before =
      match state.inst.table with
      | none => .done (.error .noTable) before
      | some table =>
        match table[selector.toNat]? with
        | none => .done (.error .badIndex) before
        | some none => .done (.error .uninitializedElement) before
        | some (some fn) =>
          match functionType m fn, m.types[expected]? with
          | .error trap, _ => .done (.error trap) before
          | .ok _, none => .done (.error .badIndex) before
          | .ok ty, some expectedType =>
            if ty = expectedType then
              match call m host limits { state with frame := { state.frame with code := rest } } fn with
              | .error trap => .done (.error trap) before
              | .ok next => next
            else .done (.error .indirectCallTypeMismatch) before := by
  cases ht : state.inst.table with
  | none => simp [step, instruction, popI32, ht] <;> rfl
  | some table =>
    cases he : table[selector.toNat]? with
    | none => simp [step, instruction, popI32, index, ht, he] <;> rfl
    | some entry =>
      cases entry with
      | none => simp [step, instruction, popI32, index, ht, he] <;> rfl
      | some fn =>
        cases hf : functionType m fn with
        | error trap => simp [step, instruction, popI32, index, ht, he, hf] <;> rfl
        | ok ty =>
          cases hexp : m.types[expected]? with
          | none => simp [step, instruction, popI32, index, ht, he, hf, hexp] <;> rfl
          | some expectedType =>
            by_cases hsig : ty = expectedType <;>
              simp [step, instruction, popI32, index, ht, he, hf, hexp, hsig] <;> rfl

end SorobanLean.Wasm.VM
