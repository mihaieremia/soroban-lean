import NativeWasmi.Comparison
import NativeWasmi.ConstPool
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
  | pooled {tail : List ValType} (reference : ConstRef) (word : Word) :
      Operation tail (.i64 :: tail)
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
  | .pooled _ value => .const (.i64 value)
  | .binary width op => .numeric (.bin width op.wasm)
  | .relation width op => .numeric (.rel width op)
  | .eqz width => .numeric (.eqz width)
  | .unary width op => .numeric (.un width op)
  | .convert op => .numeric op.wasm

def Operation.Resolves (pool : ConstPool) : Operation inputs outputs → Prop
  | .pooled reference value => pool.get reference = some value
  | _ => True

private theorem Operation.resolves_later (op : Operation inputs outputs)
    {before after : ConstPool}
    (preserves : before.Extends after) (resolved : op.Resolves before) :
    op.Resolves after := by
  cases op <;> first | exact preserves resolved | trivial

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
def Operation.run (pool : ConstPool) : Operation inputs outputs → Stack inputs → List Word →
    Option (Except Integer.Trap (Stack outputs × List Word))
  | .immediate width bits, stack, spare => do
      let updated ← (stack.raw spare).push (Dispatch.encodeWord width (Dispatch.immediate width bits))
      (replaced stack updated).map Except.ok
  | .pooled reference _, stack, spare => do
      let value ← pool.get reference
      let updated ← (stack.raw spare).push value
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

def Body.Resolves (pool : ConstPool) : Body inputs result → Prop
  | .ret => True
  | .next op rest => op.Resolves pool ∧ rest.Resolves pool

private theorem Body.resolves_later (body : Body inputs result) {before after : ConstPool}
    (preserves : before.Extends after) (resolved : body.Resolves before) :
    body.Resolves after := by
  induction body with
  | ret => trivial
  | next op _ ih => exact ⟨op.resolves_later preserves resolved.1, ih resolved.2⟩

/-- The native root return keeps the single live result slot. -/
def Body.run (pool : ConstPool) : Body inputs result → Stack inputs → List Word → Option (Except Integer.Trap Value)
  | .ret, .push word .nil, _ => some (.ok (Dispatch.decodeValue result word))
  | .next op rest, stack, spare => do
      match ← op.run pool stack spare with
      | .ok (updated, backing) => rest.run pool updated backing
      | .error trap => some (.error trap)

structure Visit (initial : ConstPool) (types : List ValType) (input : Instr) where
  after : List ValType
  op : Operation types after
  pool : ConstPool
  lowered : op.wasm = input
  preserves : initial.Extends pool
  resolved : op.Resolves pool

private def visitUnary (pool : ConstPool) (types : List ValType) (source target : ValType)
    (input : Instr)
    (make : ∀ tail, { op : Operation (source :: tail) (target :: tail) //
      op.wasm = input ∧ op.Resolves pool }) : Option (Visit pool types input) :=
  match types with
  | [] => none
  | actual :: tail =>
    if same : actual = source then
      by
        subst actual
        let op := make tail
        exact some ⟨target :: tail, op.val, pool, op.property.1, .refl pool, op.property.2⟩
    else none

private def visitBinary (pool : ConstPool) (types : List ValType) (source target : ValType)
    (input : Instr)
    (make : ∀ tail, { op : Operation (source :: source :: tail) (target :: tail) //
      op.wasm = input ∧ op.Resolves pool }) : Option (Visit pool types input) :=
  match types with
  | right :: left :: tail =>
    if same : right = source ∧ left = source then
      by
        obtain ⟨rfl, rfl⟩ := same
        let op := make tail
        exact some ⟨target :: tail, op.val, pool, op.property.1, .refl pool, op.property.2⟩
    else none
  | _ => none

private def visitConversion {source target : ValType} (pool : ConstPool) (types : List ValType)
    (op : Dispatch.Conversion source target) : Option (Visit pool types (.numeric op.wasm)) :=
  visitUnary pool types source target _ (fun _ => ⟨.convert op, rfl, trivial⟩)

private def visitI64 (pool : ConstPool) (types : List ValType) (bits : Word) :
    Option (Visit pool types (.const (.i64 bits))) :=
  match narrow : Lowering.narrowI64 bits with
  | some immediate =>
    some ⟨.i64 :: types, .immediate .i64 immediate, pool, by
      simp [Operation.wasm, Dispatch.immediate, Operands.pack, Lowering.narrowI64_sound narrow],
      .refl pool, trivial⟩
  | none => do
    let allocated ← pool.allocate bits
    some ⟨.i64 :: types, .pooled allocated.reference bits, allocated.pool, rfl,
      allocated.preserves, allocated.resolves⟩

def visit (pool : ConstPool) (types : List ValType) : (input : Instr) → Option (Visit pool types input)
  | .const (.i32 bits) =>
      some ⟨.i32 :: types, .immediate .i32 bits, pool, rfl, .refl pool, trivial⟩
  | .const (.i64 bits) => visitI64 pool types bits
  | .numeric (.bin width op) =>
    visitBinary pool types width width _ (fun _ =>
      ⟨.binary width (Lowering.opcode op), by simp [Operation.wasm, Lowering.opcode_roundtrip], trivial⟩)
  | .numeric (.rel width op) => visitBinary pool types width .i32 _ (fun _ => ⟨.relation width op, rfl, trivial⟩)
  | .numeric (.eqz width) => visitUnary pool types width .i32 _ (fun _ => ⟨.eqz width, rfl, trivial⟩)
  | .numeric (.un width op) => visitUnary pool types width width _ (fun _ => ⟨.unary width op, rfl, trivial⟩)
  | .numeric .wrapI64 => visitConversion pool types .i32WrapI64
  | .numeric (.extendI32 true) => visitConversion pool types .i64ExtendI32S
  | .numeric (.extendI32 false) => visitConversion pool types .i64ExtendI32U
  | .numeric (.signExtend .i32 8) => visitConversion pool types .i32Extend8S
  | .numeric (.signExtend .i32 16) => visitConversion pool types .i32Extend16S
  | .numeric (.signExtend .i64 8) => visitConversion pool types .i64Extend8S
  | .numeric (.signExtend .i64 16) => visitConversion pool types .i64Extend16S
  | .numeric (.signExtend .i64 32) => visitConversion pool types .i64Extend32S
  | _ => none

theorem visit_pooled {pool : ConstPool} {types : List ValType} {bits : Word}
    {allocation : ConstPool.Allocation pool bits}
    (wide : Lowering.narrowI64 bits = none) (allocated : pool.allocate bits = some allocation) :
    visit pool types (.const (.i64 bits)) =
      some ⟨.i64 :: types, .pooled allocation.reference bits, allocation.pool, rfl,
        allocation.preserves, allocation.resolves⟩ := by
  change visitI64 pool types bits = _
  unfold visitI64
  split
  · rename_i immediate inline
    rw [wide] at inline
    contradiction
  · rw [allocated]
    rfl

theorem visit_i64_has_lowering (pool : ConstPool) (types : List ValType) (bits : Word)
    (room : pool.words.length < 2 ^ 32) :
    ∃ lowered, visit pool types (.const (.i64 bits)) = some lowered := by
  cases narrow : Lowering.narrowI64 bits with
  | none =>
    obtain ⟨allocation, allocated⟩ := pool.allocate_room bits room
    exact ⟨_, visit_pooled narrow allocated⟩
  | some immediate =>
    change ∃ lowered, visitI64 pool types bits = some lowered
    unfold visitI64
    split
    · exact ⟨_, rfl⟩
    · rename_i wide
      rw [narrow] at wide
      contradiction

structure Compiled (initial : ConstPool) (types : List ValType) (result : ValType) (input : List Instr) where
  pool : ConstPool
  body : Body types result
  lowered : body.wasm = input
  preserves : initial.Extends pool
  resolved : body.Resolves pool

/-- Lower a decoded reachable body and check its stack types. The result
certifies the decoded instructions and all lookups in the final engine pool. -/
def compile (result : ValType) (types : List ValType) (initial : ConstPool) :
    (input : List Instr) → Option (Compiled initial types result input)
  | [] => if done : types = [result] then
      by subst types; exact some ⟨initial, .ret, rfl, .refl initial, trivial⟩
    else none
  | input :: rest => do
    let step ← visit initial types input
    let tail ← compile result step.after step.pool rest
    some ⟨tail.pool, .next step.op tail.body, by simp [Body.wasm, step.lowered, tail.lowered],
      step.preserves.trans tail.preserves, ⟨step.op.resolves_later tail.preserves step.resolved, tail.resolved⟩⟩

private def atFrame (state : VM.State σ) (code : List Instr) (stack : List Value) : VM.State σ :=
  { state with frame := { state.frame with code, stack } }

theorem Operation.run_sound (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (op : Operation inputs outputs) (pool : ConstPool) (stack : Stack inputs)
    (spare : List Word) (rest : List Instr) {outcome : Except Integer.Trap (Stack outputs × List Word)}
    (resolved : op.Resolves pool) (executed : op.run pool stack spare = some outcome) :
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
  | pooled reference value =>
    have lookup : pool.get reference = some value := resolved
    cases spare with
    | nil => simp [Operation.run, lookup, Stack.raw, Dispatch.Stack.push] at executed
    | cons slot spare =>
      simp [Operation.run, lookup, Stack.raw, Dispatch.Stack.push, replaced] at executed
      subst outcome
      simpa [atFrame, Operation.wasm, Stack.values, Dispatch.decodeValue, Dispatch.decodeWord, Operands.pack] using
        VM.constant_step m host limits (atFrame state state.frame.code stack.values) (.i64 value) rest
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
    (state : VM.State σ) (body : Body types result) (pool : ConstPool) (stack : Stack types) (spare : List Word)
    (resultType : state.frame.result = some result) (labels : state.frame.labels = [])
    (callers : state.callers = []) {outcome : Except Integer.Trap Value}
    (resolved : body.Resolves pool) (executed : body.run pool stack spare = some outcome) :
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
    have sound : op.Resolves pool ∧ rest.Resolves pool := resolved
    cases evaluated : op.run pool stack spare with
    | none => simp [Body.run, evaluated] at executed
    | some result =>
      cases result with
      | error trap =>
        simp [Body.run, evaluated] at executed
        subst outcome
        refine ⟨1, by simp [Body.wasm], atFrame state (op.wasm :: rest.wasm) stack.values, .done ?_⟩
        simpa [Body.wasm, observe] using Operation.run_sound m host limits state op pool stack spare
          rest.wasm sound.1 evaluated
      | ok next =>
        obtain ⟨updated, backing⟩ := next
        simp [Body.run, evaluated] at executed
        obtain ⟨steps, bound, final, terminates⟩ := ih updated backing resultType sound.2 executed
        refine ⟨steps + 1, by simp [Body.wasm]; omega, final, .next ?_ terminates⟩
        simpa [Body.wasm] using Operation.run_sound m host limits state op pool stack spare rest.wasm sound.1 evaluated

theorem compiled_matches_run (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (result : ValType) {initial : ConstPool}
    (compiled : Compiled initial [] result state.frame.code) {current : ConstPool}
    (spare : List Word) (preserves : compiled.pool.Extends current) (bound : state.frame.code.length + 1 ≤ fuel)
    (empty : state.frame.stack = []) (resultType : state.frame.result = some result)
    (labels : state.frame.labels = []) (callers : state.callers = [])
    {outcome : Except Integer.Trap Value} (execution : compiled.body.run current .nil spare = some outcome) :
    ∃ final, VM.run m host limits fuel state = (observe outcome, final) := by
  obtain ⟨steps, count, final, terminated⟩ :=
    compiled.body.run_sound m host limits state current .nil spare resultType labels callers
      (compiled.body.resolves_later preserves compiled.resolved) execution
  have start : atFrame state compiled.body.wasm Stack.nil.values = state := by
    rw [compiled.lowered]
    change atFrame state state.frame.code [] = state
    rw [← empty]
    cases state with | mk frame _ _ _ => cases frame; rfl
  rw [start] at terminated
  rw [compiled.lowered] at count
  exact ⟨final, terminated.run_eq (Nat.le_trans count bound)⟩

def run (result : ValType) (code : List Instr) (spare : List Word) (initial : ConstPool := .empty) :
    Option (Except Integer.Trap Value) := do
  let built ← compile result [] initial code
  built.body.run built.pool .nil spare

theorem run_matches_vm (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (result : ValType) (spare : List Word) {initial : ConstPool}
    (bound : state.frame.code.length + 1 ≤ fuel)
    (empty : state.frame.stack = []) (resultType : state.frame.result = some result)
    (labels : state.frame.labels = []) (callers : state.callers = [])
    {outcome : Except Integer.Trap Value} (execution : run result state.frame.code spare initial = some outcome) :
    ∃ final, VM.run m host limits fuel state = (observe outcome, final) := by
  cases lowered : compile result [] initial state.frame.code with
  | none => simp [run, lowered] at execution
  | some built =>
    simp [run, lowered] at execution
    exact compiled_matches_run m host limits state result built spare (.refl built.pool) bound empty resultType
      labels callers execution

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
    sampleBody.run .empty .nil [0] = some (.ok (.i64 0xffffffff)) := by
  simp [sampleBody, Body.run, Operation.run, Stack.raw,
    Stack.words, Dispatch.Stack.push, replaced, conversionSample, Dispatch.Conversion.result,
    Dispatch.decodeValue, Dispatch.decodeWord, Dispatch.encodeWord, Dispatch.immediate,
    Operands.pack, Integer.extendI32U]

private def samplePool : ConstPool :=
  ⟨[0x10000002a], by simp, by decide⟩

private def pooledBody : Body [] .i32 :=
  .next (.pooled ⟨0, by decide⟩ 0x10000002a) (.next (.convert .i32WrapI64) .ret)

theorem pooled_sample : pooledBody.run samplePool .nil [0] = some (.ok (.i32 42)) := by
  simp [pooledBody, samplePool, ConstPool.get, Body.run, Operation.run, Stack.raw, Stack.words,
    Dispatch.Stack.push, replaced, conversionSample, Dispatch.Conversion.result,
    Dispatch.decodeValue, Dispatch.decodeWord, Dispatch.encodeWord, Dispatch.bits32, Dispatch.word32,
    Operands.pack, Integer.wrapI64]

end NativeWasmi.Mixed
