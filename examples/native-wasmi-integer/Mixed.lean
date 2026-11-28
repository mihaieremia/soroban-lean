import NativeWasmi.Comparison
import NativeWasmi.Lowering

namespace NativeWasmi.Mixed

open SorobanLean.Wasm

abbrev Word := BitVec 64

/-- Type indices record the decoder's operand types. The executor's live
slots and backing slots still consist of untyped Wasmi words. -/
inductive Stack : List ValType → Type where
  | nil : Stack []
  | push {width : ValType} {tail : List ValType} (word : Word) (rest : Stack tail) :
      Stack (width :: tail)

def Stack.words : Stack types → List Word
  | .nil => []
  | .push word rest => word :: rest.words

def Stack.values : Stack types → List Value
  | .nil => []
  | @Stack.push width _ word rest => Dispatch.decodeValue width word :: rest.values

private def Stack.raw (stack : Stack types) (spare : List Word) : Dispatch.Stack :=
  ⟨stack.words, spare⟩

inductive Operation : List ValType → List ValType → Type where
  | immediate {tail : List ValType} (width : ValType) (bits : BitVec 32) :
      Operation tail (width :: tail)
  | binary {tail : List ValType} (width : ValType) (op : Dispatch.Opcode) :
      Operation (width :: width :: tail) (width :: tail)
  | relation {tail : List ValType} (width : ValType) (op : Integer.RelOp) :
      Operation (width :: width :: tail) (.i32 :: tail)
  | eqz {tail : List ValType} (width : ValType) :
      Operation (width :: tail) (.i32 :: tail)
  | unary {tail : List ValType} (width : ValType) (op : Integer.UnOp) :
      Operation (width :: tail) (width :: tail)
  | convert {source target : ValType} {tail : List ValType} (op : Dispatch.Conversion source target) :
      Operation (source :: tail) (target :: tail)

def Operation.wasm : Operation inputs outputs → Instr
  | .immediate width bits => .const (Operands.pack width (Dispatch.immediate width bits))
  | .binary width op => .numeric (.bin width op.wasm)
  | .relation width op => .numeric (.rel width op)
  | .eqz width => .numeric (.eqz width)
  | .unary width op => .numeric (.un width op)
  | .convert op => .numeric op.wasm

private def replaced (tail : Stack types) (stack : Dispatch.Stack) :
    Option (Stack (width :: types) × List Word) :=
  match stack.live with
  | head :: _ => some (.push head tail, stack.spare)
  | [] => none

private def integerTrap : Code.trap.TrapCode → Option Integer.Trap
  | .IntegerDivisionByZero => some .integerDivisionByZero
  | .IntegerOverflow => some .integerOverflow
  | _ => none

private theorem integerTrap_native (trap : Integer.Trap) :
    integerTrap (Dispatch.nativeTrap trap) = some trap := by cases trap <;> rfl

private def topTwoResult (tail : Stack types) (result : Dispatch.EvalResult) :
    Option (Except Integer.Trap (Stack (width :: types) × List Word)) :=
  match result with
  | .ok stack => (replaced tail stack).map Except.ok
  | .trap trap _ => (integerTrap trap).map Except.error

/-- Reuse the audited stack operations on the full native stack. The typing
indices recover the shape of the unchanged tail and the type of the new top. -/
def Operation.run : Operation inputs outputs → Stack inputs → List Word →
    Option (Except Integer.Trap (Stack outputs × List Word))
  | .immediate width bits, stack, spare => do
      let updated ← (stack.raw spare).push (Dispatch.encodeWord width (Dispatch.immediate width bits))
      (replaced stack updated).map Except.ok
  | .binary width op, .push rhs (.push lhs tail), spare => do
      let updated ← Dispatch.evalTop2 ⟨rhs :: lhs :: tail.words, spare⟩ (Dispatch.kernel width op)
      topTwoResult tail updated
  | .relation width op, .push rhs (.push lhs tail), spare => do
      let updated ← Comparison.evalNativeRel width op ⟨rhs :: lhs :: tail.words, spare⟩
      topTwoResult tail updated
  | .eqz width, .push word tail, spare => do
      let updated ← Comparison.evalNativeEqz width ⟨word :: tail.words, spare⟩
      (replaced tail updated).map Except.ok
  | .unary width op, .push word tail, spare => do
      let updated ← Dispatch.evalUnary width op ⟨word :: tail.words, spare⟩
      (replaced tail updated).map Except.ok
  | .convert op, .push word tail, spare => do
      let updated ← Dispatch.evalConversion op ⟨word :: tail.words, spare⟩
      (replaced tail updated).map Except.ok

inductive Body : List ValType → ValType → Type where
  | ret : Body [result] result
  | next (op : Operation inputs outputs) (rest : Body outputs result) : Body inputs result

def Body.wasm : Body inputs result → List Instr
  | .ret => []
  | .next op rest => op.wasm :: rest.wasm

/-- The native root return keeps the single live result slot. -/
def Body.run : Body inputs result → Stack inputs → List Word → Option (Except Integer.Trap Value)
  | .ret, .push word .nil, _ => some (.ok (Dispatch.decodeValue result word))
  | .next op rest, stack, spare => do
      match ← op.run stack spare with
      | .ok (updated, backing) => rest.run updated backing
      | .error trap => some (.error trap)

abbrev Visit (types : List ValType) (input : Instr) :=
  Σ after, { op : Operation types after // op.wasm = input }

private def visitUnary (types : List ValType) (source target : ValType)
    (input : Instr)
    (make : ∀ tail, { op : Operation (source :: tail) (target :: tail) // op.wasm = input }) :
    Option (Visit types input) :=
  match types with
  | [] => none
  | actual :: tail =>
    if same : actual = source then
      by subst actual; exact some ⟨target :: tail, make tail⟩
    else none

private def visitBinary (types : List ValType) (source target : ValType)
    (input : Instr)
    (make : ∀ tail, { op : Operation (source :: source :: tail) (target :: tail) // op.wasm = input }) :
    Option (Visit types input) :=
  match types with
  | right :: left :: tail =>
    if same : right = source ∧ left = source then
      by obtain ⟨rfl, rfl⟩ := same; exact some ⟨target :: tail, make tail⟩
    else none
  | _ => none

private def visitConversion {source target : ValType} (types : List ValType)
    (op : Dispatch.Conversion source target) : Option (Visit types (.numeric op.wasm)) :=
  visitUnary types source target _ (fun _ => ⟨.convert op, rfl⟩)

def visit (types : List ValType) : (input : Instr) → Option (Visit types input)
  | .const (.i32 bits) =>
      some ⟨.i32 :: types, .immediate .i32 bits, rfl⟩
  | .const (.i64 bits) =>
    match narrow : Lowering.narrowI64 bits with
    | some immediate =>
      some ⟨.i64 :: types, .immediate .i64 immediate, by
        simp [Operation.wasm, Dispatch.immediate, Operands.pack, Lowering.narrowI64_sound narrow]⟩
    | none => none
  | .numeric (.bin width op) =>
    visitBinary types width width _ (fun _ =>
      ⟨.binary width (Lowering.opcode op), by simp [Operation.wasm, Lowering.opcode_roundtrip]⟩)
  | .numeric (.rel width op) => visitBinary types width .i32 _ (fun _ => ⟨.relation width op, rfl⟩)
  | .numeric (.eqz width) => visitUnary types width .i32 _ (fun _ => ⟨.eqz width, rfl⟩)
  | .numeric (.un width op) => visitUnary types width width _ (fun _ => ⟨.unary width op, rfl⟩)
  | .numeric .wrapI64 => visitConversion types .i32WrapI64
  | .numeric (.extendI32 true) => visitConversion types .i64ExtendI32S
  | .numeric (.extendI32 false) => visitConversion types .i64ExtendI32U
  | .numeric (.signExtend .i32 8) => visitConversion types .i32Extend8S
  | .numeric (.signExtend .i32 16) => visitConversion types .i32Extend16S
  | .numeric (.signExtend .i64 8) => visitConversion types .i64Extend8S
  | .numeric (.signExtend .i64 16) => visitConversion types .i64Extend16S
  | .numeric (.signExtend .i64 32) => visitConversion types .i64Extend32S
  | _ => none

/-- Lower a decoded reachable body and check its stack types. The proof
attached to the result certifies the correspondence of decoded instructions. -/
def compile (result : ValType) (types : List ValType) :
    (input : List Instr) → Option { body : Body types result // body.wasm = input }
  | [] => if done : types = [result] then
      by subst types; exact some ⟨.ret, rfl⟩
    else none
  | input :: rest => do
    let ⟨after, op⟩ ← visit types input
    let body ← compile result after rest
    some ⟨.next op.val body.val, by simp [Body.wasm, op.property, body.property]⟩

private def atFrame (state : VM.State σ) (code : List Instr) (stack : List Value) : VM.State σ :=
  { state with frame := { state.frame with code, stack } }

theorem Operation.run_sound (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (op : Operation inputs outputs) (stack : Stack inputs)
    (spare : List Word) (rest : List Instr) {outcome : Except Integer.Trap (Stack outputs × List Word)}
    (executed : op.run stack spare = some outcome) :
    let initial := atFrame state (op.wasm :: rest) stack.values
    VM.step m host limits initial =
      match outcome with
      | .ok (updated, _) => .next (atFrame state rest updated.values)
      | .error trap => .done (.error (.integer trap)) initial := by
  dsimp
  cases op with
  | immediate width bits =>
    cases spare with
    | nil => simp [Operation.run, Stack.raw, Dispatch.Stack.push] at executed
    | cons slot spare =>
      simp [Operation.run, Stack.raw, Dispatch.Stack.push, replaced] at executed
      subst outcome
      simpa [atFrame, Operation.wasm, Stack.values, Dispatch.decodeValue] using
        VM.constant_step m host limits (atFrame state state.frame.code stack.values)
          (Operands.pack width (Dispatch.immediate width bits)) rest
  | binary width op =>
    cases stack with
    | push rhs stack =>
      cases stack with
      | push lhs tail =>
        have modeled := VM.integer_binary_step m host limits state width op.wasm
          (Dispatch.decodeWord width lhs) (Dispatch.decodeWord width rhs) tail.values rest
        cases evaluation : Integer.evalBin op.wasm (Dispatch.decodeWord width lhs)
          (Dispatch.decodeWord width rhs) with
        | ok bits =>
          simp [Operation.run, Dispatch.evalTop2, Dispatch.Stack.pop, Dispatch.kernel_eq,
            evaluation, Except.map, Except.mapError, topTwoResult, replaced] at executed
          subst outcome
          simpa [atFrame, Operation.wasm, Stack.values, Dispatch.decodeValue, evaluation] using modeled
        | error trap =>
          simp [Operation.run, Dispatch.evalTop2, Dispatch.Stack.pop, Dispatch.kernel_eq,
            evaluation, Except.map, Except.mapError, topTwoResult, integerTrap_native] at executed
          subst outcome
          simpa [atFrame, Operation.wasm, Stack.values, Dispatch.decodeValue, evaluation] using modeled
  | relation width op =>
    cases stack with
    | push rhs stack =>
      cases stack with
      | push lhs tail =>
        obtain ⟨native, modeled⟩ :=
          Comparison.relation_step m host limits state width op lhs rhs tail.words spare tail.values rest
        simp [Operation.run, native, topTwoResult, replaced] at executed
        subst outcome
        simpa [atFrame, Operation.wasm, Stack.values, Dispatch.decodeValue, Dispatch.decodeWord,
          Dispatch.bits32, Operands.pack] using modeled
  | eqz width =>
    cases stack with
    | push word tail =>
      obtain ⟨native, modeled⟩ :=
        Comparison.eqz_step m host limits state width word tail.words spare tail.values rest
      simp [Operation.run, native, replaced] at executed
      subst outcome
      simpa [atFrame, Operation.wasm, Stack.values, Dispatch.decodeValue, Dispatch.decodeWord,
        Dispatch.bits32, Operands.pack] using modeled
  | unary width op =>
    cases stack with
    | push word tail =>
      obtain ⟨native, modeled⟩ :=
        Dispatch.unary_step m host limits state width op word tail.words spare tail.values rest
      simp [Operation.run, native, replaced] at executed
      subst outcome
      simpa [atFrame, Operation.wasm, Stack.values, Dispatch.decodeValue] using modeled
  | convert op =>
    cases stack with
    | push word tail =>
      obtain ⟨native, modeled⟩ :=
        Dispatch.conversion_step m host limits state op word tail.words spare tail.values rest
      simp [Operation.run, native, replaced] at executed
      subst outcome
      simpa [atFrame, Operation.wasm, Stack.values, Dispatch.decodeValue] using modeled

def observe : Except Integer.Trap Value → VM.Result
  | .ok value => .ok (some value)
  | .error trap => .error (.integer trap)

theorem Body.run_sound (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (body : Body types result) (stack : Stack types) (spare : List Word)
    (resultType : state.frame.result = some result) (labels : state.frame.labels = [])
    (callers : state.callers = []) {outcome : Except Integer.Trap Value}
    (executed : body.run stack spare = some outcome) :
    ∃ steps ≤ body.wasm.length + 1, ∃ final,
      VM.Terminates (VM.step m host limits) (atFrame state body.wasm stack.values)
        steps (observe outcome) final := by
  induction body generalizing spare outcome with
  | @ret finalType =>
    cases stack with
    | push word tail =>
      cases tail
      simp [Body.run] at executed
      subst outcome
      let initial := atFrame state [] (Stack.push (width := finalType) word Stack.nil).values
      refine ⟨1, by simp [Body.wasm], initial, .done ?_⟩
      have stop := VM.end_function_step m host limits initial (by simpa [initial, atFrame] using labels)
      simpa [initial, atFrame, Body.wasm, Stack.values, observe, resultType, callers,
        Dispatch.decodeValue, Operands.pack_type] using stop
  | next op rest ih =>
    cases evaluated : op.run stack spare with
    | none => simp [Body.run, evaluated] at executed
    | some result =>
      cases result with
      | error trap =>
        simp [Body.run, evaluated] at executed
        subst outcome
        refine ⟨1, by simp [Body.wasm], atFrame state (op.wasm :: rest.wasm) stack.values, .done ?_⟩
        simpa [Body.wasm, observe] using op.run_sound m host limits state stack spare rest.wasm evaluated
      | ok next =>
        obtain ⟨updated, backing⟩ := next
        simp [Body.run, evaluated] at executed
        obtain ⟨steps, bound, final, terminates⟩ := ih updated backing resultType executed
        refine ⟨steps + 1, by simp [Body.wasm]; omega, final, .next ?_ terminates⟩
        simpa [Body.wasm] using op.run_sound m host limits state stack spare rest.wasm evaluated

theorem compiled_matches_run (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (result : ValType)
    (compiled : { body : Body [] result // body.wasm = state.frame.code })
    (spare : List Word) (bound : state.frame.code.length + 1 ≤ fuel)
    (empty : state.frame.stack = []) (resultType : state.frame.result = some result)
    (labels : state.frame.labels = []) (callers : state.callers = [])
    {outcome : Except Integer.Trap Value} (execution : compiled.val.run .nil spare = some outcome) :
    ∃ final, VM.run m host limits fuel state = (observe outcome, final) := by
  obtain ⟨steps, count, final, terminated⟩ :=
    compiled.val.run_sound m host limits state .nil spare resultType labels callers execution
  have start : atFrame state compiled.val.wasm Stack.nil.values = state := by
    rw [compiled.property]
    change atFrame state state.frame.code [] = state
    rw [← empty]
    cases state with | mk frame _ _ _ => cases frame; rfl
  rw [start] at terminated
  rw [compiled.property] at count
  exact ⟨final, terminated.run_eq (Nat.le_trans count bound)⟩

def run (result : ValType) (code : List Instr) (spare : List Word) :
    Option (Except Integer.Trap Value) := do
  let built ← compile result [] code
  built.val.run .nil spare

theorem run_matches_vm (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (result : ValType) (spare : List Word)
    (bound : state.frame.code.length + 1 ≤ fuel)
    (empty : state.frame.stack = []) (resultType : state.frame.result = some result)
    (labels : state.frame.labels = []) (callers : state.callers = [])
    {outcome : Except Integer.Trap Value} (execution : run result state.frame.code spare = some outcome) :
    ∃ final, VM.run m host limits fuel state = (observe outcome, final) := by
  cases lowered : compile result [] state.frame.code with
  | none => simp [run, lowered] at execution
  | some built =>
    simp [run, lowered] at execution
    exact compiled_matches_run m host limits state result built spare bound empty resultType labels callers execution

private def sampleHost : VM.Host Unit :=
  fun _ _ memory _ => ⟨.error (.hostError 0 0), memory, ()⟩

private theorem conversionSample {source target : ValType} (op : Dispatch.Conversion source target)
    (word : Word) (live spare : List Word) :
    Dispatch.evalConversion op ⟨word :: live, spare⟩ =
      some ⟨Dispatch.encodeWord target (op.result (Dispatch.decodeWord source word)) :: live, spare⟩ :=
  (Dispatch.conversion_step {} sampleHost {} ⟨{ result := none }, [], {}, ()⟩ op word live spare [] []).1

private def sampleBody : Body [] .i64 :=
  .next (.immediate .i32 0xffffffff) (.next (.convert .i64ExtendI32U) .ret)

theorem mixed_samples :
    sampleBody.run .nil [0] = some (.ok (.i64 0xffffffff)) := by
  simp [sampleBody, Body.run, Operation.run, Stack.raw,
    Stack.words, Dispatch.Stack.push, replaced, conversionSample, Dispatch.Conversion.result,
    Dispatch.decodeValue, Dispatch.decodeWord, Dispatch.encodeWord, Dispatch.immediate,
    Operands.pack, Integer.extendI32U]

end NativeWasmi.Mixed
