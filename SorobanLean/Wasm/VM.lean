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

def runExport (m : Module) (host : Host σ) (initial : σ) (name : String)
    (args : Array Value) (fuel : Nat) (limits : LimitsConfig := {}) :
    Except Trap (Option Value × σ) := do
  let some exported := m.exports.find? fun item => item.name = name && item.kind = .func
    | throw .unknownExport
  let ty ← functionType m exported.index
  if args.map Value.type != ty.params then throw .typeMismatch
  let inst ← instantiate m limits
  let caller : Frame := { result := ty.result, stack := args.toList.reverse }
  let state : State σ := { frame := caller, inst, host := initial }
  match ← call m host limits state exported.index with
  | .done result updated => return (← result, updated.host)
  | .next state =>
    let (result, updated) := run m host limits fuel state
    return (← result, updated.host)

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

end SorobanLean.Wasm.VM
