import SorobanLean.Wasm.Operands

namespace SorobanLean.Wasm.Validate

inductive Error where
  | stackUnderflow
  | expectedType (expected actual : ValType)
  | extraValues
  | selectTypeMismatch
  | unknownType (index : Nat)
  | unknownFunction (index : Nat)
  | unknownLocal (index : Nat)
  | unknownGlobal (index : Nat)
  | immutableGlobal (index : Nat)
  | unknownLabel (depth : Nat)
  | branchTableTypeMismatch (depth : Nat)
  | missingMemory
  | missingTable
  | invalidMemoryAccess
  | invalidSignExtension
  | badMemoryLimits
  | badTableLimits
  | badExportIndex (name : String)
  | duplicateExport (name : String)
  | sectionLimit (sectionName : String)
  | tooManyParameters (typeIndex : Nat)
  | tooManyLocals
  | unknownData (index : Nat)
  | missingDataCount
  | wrongDataCount
  | unknownElement (index : Nat)
  | function (index : Nat) (cause : Error)
  deriving DecidableEq, Repr

inductive StackType where
  | known (type : ValType)
  | unknown
  deriving DecidableEq, Repr

/-- The stack contains only the values above the current control-frame height. -/
structure Frame where
  stack : List StackType := []
  unreachable : Bool := false
  deriving DecidableEq, Repr

def popAny (frame : Frame) : Except Error (StackType × Frame) :=
  match frame.stack with
  | actual :: rest => .ok (actual, { frame with stack := rest })
  | [] =>
    if frame.unreachable then .ok (.unknown, frame) else .error .stackUnderflow

def popType (expected : ValType) (frame : Frame) : Except Error Frame :=
  match popAny frame with
  | .error cause => .error cause
  | .ok (.unknown, rest) => .ok rest
  | .ok (.known actual, rest) =>
    if actual = expected then .ok rest else .error (.expectedType expected actual)

def pushType (type : ValType) (frame : Frame) : Frame :=
  { frame with stack := .known type :: frame.stack }

def markUnreachable (_ : Frame) : Frame := { unreachable := true }

private def popResult (result : Option ValType) (frame : Frame) : Except Error Frame :=
  match result with
  | none => .ok frame
  | some type => popType type frame

private def pushResult (result : Option ValType) (frame : Frame) : Frame :=
  match result with
  | none => frame
  | some type => pushType type frame

/-- A frame may end with its declared result, with no extra operands above its floor. -/
def close (result : Option ValType) (frame : Frame) : Except Error Unit :=
  match popResult result frame with
  | .error cause => .error cause
  | .ok rest => if rest.stack.isEmpty then .ok () else .error .extraValues

structure Context where
  wasm : Module
  functions : Array FuncType
  params : Array ValType
  locals : Array (Nat × ValType)
  result : Option ValType
  labels : List (Option ValType)

private def requireSome (cause : Error) : Option α → Except Error α
  | some value => .ok value
  | none => .error cause

private def localGroupType (index : Nat) : List (Nat × ValType) → Option ValType
  | [] => none
  | (count, type) :: rest =>
    if index < count then some type else localGroupType (index - count) rest

private def localType (ctx : Context) (index : Nat) : Except Error ValType :=
  match ctx.params[index]? with
  | some type => .ok type
  | none => requireSome (.unknownLocal index)
      (localGroupType (index - ctx.params.size) ctx.locals.toList)

private def needMemory (wasm : Module) : Except Error Unit :=
  if wasm.memory.isSome then .ok () else .error .missingMemory

private def needTable (wasm : Module) : Except Error Unit :=
  if wasm.table.isSome then .ok () else .error .missingTable

private def needData (wasm : Module) (index : Nat) : Except Error Unit := do
  let some count := wasm.dataCount | throw .missingDataCount
  if index < count then pure () else throw (.unknownData index)

private def needElement (wasm : Module) (index : Nat) : Except Error Unit :=
  if index < wasm.elements.size then .ok () else .error (.unknownElement index)

private def inspectType (wasm : Module) (index : Nat) : Except Error FuncType :=
  requireSome (.unknownType index) wasm.types[index]?

private def labelType (ctx : Context) (depth : Nat) : Except Error (Option ValType) :=
  requireSome (.unknownLabel depth) ctx.labels[depth]?

private def applyCall (type : FuncType) (frame : Frame) : Except Error Frame := do
  let rest ← type.params.toList.reverse.foldlM (fun current arg => popType arg current) frame
  pure (pushResult type.result rest)

private def unary (arg result : ValType) (frame : Frame) : Except Error Frame :=
  (popType arg frame).map (pushType result)

private def binary (arg result : ValType) (frame : Frame) : Except Error Frame := do
  let afterRight ← popType arg frame
  unary arg result afterRight

private def popThreeI32 (frame : Frame) : Except Error Frame := do
  let afterTop ← popType .i32 frame
  let afterNext ← popType .i32 afterTop
  popType .i32 afterNext

private def select (frame : Frame) : Except Error Frame := do
  let afterCondition ← popType .i32 frame
  let (rhs, afterRight) ← popAny afterCondition
  let (lhs, tail) ← popAny afterRight
  let selected ← match lhs, rhs with
    | .unknown, actual | actual, .unknown => pure actual
    | .known left, .known right =>
      if left = right then pure (.known left) else throw .selectTypeMismatch
  pure { tail with stack := selected :: tail.stack }

private def numeric (op : Numeric) (frame : Frame) : Except Error Frame :=
  match op with
  | .bin width _ => binary width width frame
  | .rel width _ => binary width .i32 frame
  | .eqz width => unary width .i32 frame
  | .un width _ => unary width width frame
  | .wrapI64 => unary .i64 .i32 frame
  | .extendI32 _ => unary .i32 .i64 frame
  | .signExtend width lowWidth =>
    if Operands.evalNumeric.validSignWidth width lowWidth then unary width width frame
    else .error .invalidSignExtension

private def memory (wasm : Module) (op : MemoryOp) (frame : Frame) : Except Error Frame := do
  match op with
  | .dataDrop segment =>
    needData wasm segment
    pure frame
  | other =>
    needMemory wasm
    match other with
    | .load width byteCount signed align _ =>
      if Operands.validLoad width byteCount align signed then unary .i32 width frame
      else throw .invalidMemoryAccess
    | .store width byteCount align _ =>
      if ¬ Operands.validAccess width byteCount align then throw .invalidMemoryAccess
      let afterValue ← popType width frame
      popType .i32 afterValue
    | .size => pure (pushType .i32 frame)
    | .grow => unary .i32 .i32 frame
    | .copy | .fill => popThreeI32 frame
    | .init segment =>
      needData wasm segment
      popThreeI32 frame
    | .dataDrop _ => pure frame

mutual
  private def checkBody (ctx : Context) (body : List Instr) (frame : Frame) :
      Except Error Frame :=
    match body with
    | [] => .ok frame
    | op :: remaining => do
      let afterOp ← checkInstr ctx op frame
      checkBody ctx remaining afterOp
  termination_by sizeOf body
  decreasing_by all_goals simp_wf; omega

  private def checkInstr (ctx : Context) (op : Instr) (frame : Frame) :
      Except Error Frame := do
    match op with
    | .unreachable => pure (markUnreachable frame)
    | .nop => pure frame
    | .block result body =>
      let inner := { ctx with labels := result :: ctx.labels }
      close result (← checkBody inner body {})
      pure (pushResult result frame)
    | .loop result body =>
      let inner := { ctx with labels := none :: ctx.labels }
      close result (← checkBody inner body {})
      pure (pushResult result frame)
    | .ite result thenBody elseBody =>
      let afterCondition ← popType .i32 frame
      let inner := { ctx with labels := result :: ctx.labels }
      close result (← checkBody inner thenBody {})
      close result (← checkBody inner elseBody {})
      pure (pushResult result afterCondition)
    | .br depth =>
      let target ← labelType ctx depth
      let rest ← popResult target frame
      pure (markUnreachable rest)
    | .brIf depth =>
      let target ← labelType ctx depth
      let afterCondition ← popType .i32 frame
      let rest ← popResult target afterCondition
      pure (pushResult target rest)
    | .brTable targets other =>
      let target ← labelType ctx other
      for depth in targets do
        if (← labelType ctx depth) ≠ target then throw (.branchTableTypeMismatch depth)
      let afterSelector ← popType .i32 frame
      let rest ← popResult target afterSelector
      pure (markUnreachable rest)
    | .ret =>
      let rest ← popResult ctx.result frame
      pure (markUnreachable rest)
    | .call index =>
      let type ← requireSome (.unknownFunction index) ctx.functions[index]?
      applyCall type frame
    | .callIndirect typeIndex =>
      needTable ctx.wasm
      let type ← inspectType ctx.wasm typeIndex
      let afterSelector ← popType .i32 frame
      applyCall type afterSelector
    | .drop => (popAny frame).map Prod.snd
    | .select => select frame
    | .localGet index =>
      pure (pushType (← localType ctx index) frame)
    | .localSet index =>
      popType (← localType ctx index) frame
    | .localTee index =>
      let type ← localType ctx index
      unary type type frame
    | .globalGet index =>
      let global ← requireSome (.unknownGlobal index) ctx.wasm.globals[index]?
      pure (pushType global.init.type frame)
    | .globalSet index =>
      let global ← requireSome (.unknownGlobal index) ctx.wasm.globals[index]?
      if !global.mutable then throw (.immutableGlobal index)
      popType global.init.type frame
    | .const value => pure (pushType value.type frame)
    | .numeric op => numeric op frame
    | .memory op => memory ctx.wasm op frame
    | .tableInit segment =>
      needTable ctx.wasm
      needElement ctx.wasm segment
      popThreeI32 frame
    | .elemDrop segment =>
      needElement ctx.wasm segment
      pure frame
    | .tableCopy =>
      needTable ctx.wasm
      popThreeI32 frame
  termination_by sizeOf op
  decreasing_by all_goals simp_wf; omega
end

private def maxIndex : Nat := 4294967295

-- These static bounds are shared by Wasmi's parser and Soroban's Wasm analysis parser.
private def maxLocals : Nat := 50000

private def checkSectionSizes (wasm : Module) : Except Error Unit := do
  if wasm.types.size > 1000000 then throw (.sectionLimit "type")
  if wasm.imports.size + wasm.functions.size > 1000000 then throw (.sectionLimit "function")
  if wasm.globals.size > 1000000 then throw (.sectionLimit "global")
  if wasm.exports.size > 100000 then throw (.sectionLimit "export")
  if wasm.elements.size > 100000 then throw (.sectionLimit "element")
  if wasm.data.size > 100000 then throw (.sectionLimit "data")
  for i in [:wasm.types.size] do
    let some type := wasm.types[i]? | throw (.unknownType i)
    if type.params.size > 1000 then throw (.tooManyParameters i)

private def checkLimits (upper : Nat) (limits : Limits) : Bool :=
  let max := limits.max.getD upper
  limits.min ≤ max && max ≤ upper

private def checkExports (wasm : Module) (functionCount : Nat) : Except Error Unit := do
  let mut seen : Std.HashSet String := {}
  for entry in wasm.exports do
    if seen.contains entry.name then throw (.duplicateExport entry.name)
    seen := seen.insert entry.name
    let valid := match entry.kind with
      | .func => decide (entry.index < functionCount)
      | .table => wasm.table.isSome && entry.index == 0
      | .memory => wasm.memory.isSome && entry.index == 0
      | .global => decide (entry.index < wasm.globals.size)
    if !valid then throw (.badExportIndex entry.name)

private def checkSegments (wasm : Module) (functionCount : Nat) : Except Error Unit := do
  if let some count := wasm.dataCount then
    if count ≠ wasm.data.size then throw .wrongDataCount
  for segment in wasm.data do
    if let .active .. := segment then needMemory wasm
  for segment in wasm.elements do
    let functions ← match segment with
      | .active _ functions => do
        needTable wasm
        pure functions
      | .passive functions | .declarative functions => pure functions
    for index in functions do
      if index ≥ functionCount then throw (.unknownFunction index)

private def checkFunction (wasm : Module) (functions : Array FuncType) (fn : Function)
    (type : FuncType) : Except Error Unit := do
  let count := fn.locals.foldl (fun total group => total + group.1) type.params.size
  if count > maxLocals then throw .tooManyLocals
  let ctx : Context := ⟨wasm, functions, type.params, fn.locals, type.result, [type.result]⟩
  close type.result (← checkBody ctx fn.body {})

/-- Core type validation of the decoded, integer-only, single-result Wasm profile.
    The bounds here apply to decoded declarations. Byte-level limits, Wasmi engine
    runtime limits, and Soroban host-linking policy belong to their own layers. -/
def validate (wasm : Module) : Except Error Unit := do
  checkSectionSizes wasm
  if let some memory := wasm.memory then
    if !checkLimits 65536 memory then throw .badMemoryLimits
  if let some table := wasm.table then
    if !checkLimits maxIndex table || table.min > 10000000 then throw .badTableLimits
  let imports ← wasm.imports.mapM (fun entry => inspectType wasm entry.typeIndex)
  let defined ← wasm.functions.mapM (fun fn => inspectType wasm fn.typeIndex)
  let functions := imports ++ defined
  checkExports wasm functions.size
  checkSegments wasm functions.size
  for i in [:wasm.functions.size] do
    let some fn := wasm.functions[i]? | throw (.unknownFunction (imports.size + i))
    let some type := defined[i]? | throw (.unknownFunction (imports.size + i))
    (checkFunction wasm functions fn type).mapError (.function (imports.size + i))

@[simp] theorem pop_reachable_empty :
    popAny {} = .error .stackUnderflow := rfl

@[simp] theorem pop_unreachable_empty :
    popAny { unreachable := true } = .ok (.unknown, { unreachable := true }) := rfl

@[simp] theorem pop_typed_unreachable_empty (type : ValType) :
    popType type { unreachable := true } = .ok { unreachable := true } := rfl

@[simp] theorem pop_pushed (type : ValType) (frame : Frame) :
    popType type (pushType type frame) = .ok frame := by
  cases frame
  simp [popType, pushType, popAny] <;> rfl

theorem popped_wrong_type (expected actual : ValType) (frame : Frame)
    (mismatch : actual ≠ expected) :
    popType expected (pushType actual frame) = .error (.expectedType expected actual) := by
  cases frame
  simp [popType, pushType, popAny, mismatch] <;> rfl

theorem close_void_iff (frame : Frame) :
    close none frame = .ok () ↔ frame.stack = [] := by
  obtain ⟨stack, _⟩ := frame
  cases stack <;> simp [close, popResult]

/-- Frame completion consumes exactly one value or draws it from an unreachable floor. -/
theorem close_value_iff (type : ValType) (frame : Frame) :
    close (some type) frame = .ok () ↔
      frame.stack = [.known type] ∨ frame.stack = [.unknown] ∨
      (frame.stack = [] ∧ frame.unreachable = true) := by
  obtain ⟨stack, dead⟩ := frame
  cases stack with
  | nil => cases dead <;> simp [close, popResult, popType, popAny]
  | cons top rest =>
    cases top with
    | unknown => cases rest <;> simp [close, popResult, popType, popAny]
    | known actual =>
      by_cases same : actual = type
      · subst actual
        cases rest <;> simp [close, popResult, popType, popAny]
      · cases rest <;> simp [close, popResult, popType, popAny, same]

end SorobanLean.Wasm.Validate
