import NativeWasmi.Bridge
import SorobanLean.Wasm.Execution

namespace NativeWasmi.Dispatch

open Aeneas.Std
open SorobanLean.Wasm
open SorobanLean.Wasm.VM (ForwardSimulation NativeTerminates)

/-- The live prefix and spare suffix of Wasmi's allocation, ordered away
from the cursor. Moving the cursor leaves the backing slot intact. -/
structure Stack where
  live : List (BitVec 64)
  spare : List (BitVec 64)

def Stack.pop (s : Stack) : Option (BitVec 64 × Stack) :=
  match s.live with
  | rhs :: tail => some (rhs, ⟨tail, rhs :: s.spare⟩)
  | [] => none

def Stack.push (s : Stack) (word : BitVec 64) : Option Stack :=
  match s.spare with
  | _ :: spare => some ⟨word :: s.live, spare⟩
  | [] => none

/-- A unary visitor overwrites the live top slot at the current cursor. -/
def Stack.evalTop (s : Stack) (kernel : BitVec 64 → Option (BitVec 64)) : Option Stack := do
  let word :: tail := s.live | none
  let result ← kernel word
  some { s with live := result :: tail }

/-- The visitor result includes the native stack cursor on a trap. The
borrowed pointer to the lhs cell does not move the executor's cursor. -/
inductive EvalResult where
  | ok (stack : Stack)
  | trap (code : Code.trap.TrapCode) (stack : Stack)

def evalTop2 (stack : Stack)
    (kernel : BitVec 64 → BitVec 64 → Option (Except Code.trap.TrapCode (BitVec 64))) :
    Option EvalResult := do
  let (rhs, popped) ← stack.pop
  match popped.live with
  | [] => none
  | lhs :: tail =>
    match ← kernel lhs rhs with
    | .ok result => some (.ok ⟨result :: tail, popped.spare⟩)
    | .error trap => some (.trap trap popped)

inductive Opcode where
  | add | sub | mul | divS | divU | remS | remU
  | and | or | xor | shl | shrS | shrU | rotl | rotr
  deriving DecidableEq

def Opcode.wasm : Opcode → Integer.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .divS => .divS
  | .divU => .divU
  | .remS => .remS
  | .remU => .remU
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .shl => .shl
  | .shrS => .shrS
  | .shrU => .shrU
  | .rotl => .rotl
  | .rotr => .rotr

abbrev bits32 (word : BitVec 64) : BitVec 32 := word.truncate 32
abbrev word32 (bits : BitVec 32) : BitVec 64 := bits.zeroExtend 64

def encodeArithmetic (extract : α → BitVec 64) :
    Aeneas.Std.Result α → Option (Except Code.trap.TrapCode (BitVec 64)) :=
  fun result => match result.match with
  | .ok value => some (.ok (extract value))
  | _ => none

private def encodeFallible (extract : α → BitVec 64) :
    Aeneas.Std.Result (core.result.Result α Code.trap.TrapCode) →
      Option (Except Code.trap.TrapCode (BitVec 64)) :=
  fun result => match result.match with
  | .ok (.Ok value) => some (.ok (extract value))
  | .ok (.Err trap) => some (.error trap)
  | _ => none

def i32Kernel (op : Opcode) (lhs rhs : BitVec 64) :
    Option (Except Code.trap.TrapCode (BitVec 64)) :=
  let l : I32 := ⟨bits32 lhs⟩
  let r : I32 := ⟨bits32 rhs⟩
  let lu : U32 := ⟨bits32 lhs⟩
  let ru : U32 := ⟨bits32 rhs⟩
  match op with
  | .add => encodeArithmetic (fun value => word32 value.bv) (Code.I32.Insts.Wasmi_coreValueArithmeticOpsI32.add l r)
  | .sub => encodeArithmetic (fun value => word32 value.bv) (Code.I32.Insts.Wasmi_coreValueArithmeticOpsI32.sub l r)
  | .mul => encodeArithmetic (fun value => word32 value.bv) (Code.I32.Insts.Wasmi_coreValueArithmeticOpsI32.mul l r)
  | .divS => encodeFallible (fun value => word32 value.bv) (Code.I32.Insts.Wasmi_coreValueIntegerI32.div l r)
  | .divU => encodeFallible (fun value => word32 value.bv) (Code.U32.Insts.Wasmi_coreValueIntegerU32.div lu ru)
  | .remS => encodeFallible (fun value => word32 value.bv) (Code.I32.Insts.Wasmi_coreValueIntegerI32.rem l r)
  | .remU => encodeFallible (fun value => word32 value.bv) (Code.U32.Insts.Wasmi_coreValueIntegerU32.rem lu ru)
  | .and => encodeArithmetic (fun value => word32 value.bv) (Code.proof_i32_and l r)
  | .or => encodeArithmetic (fun value => word32 value.bv) (Code.proof_i32_or l r)
  | .xor => encodeArithmetic (fun value => word32 value.bv) (Code.proof_i32_xor l r)
  | .shl => encodeArithmetic (fun value => word32 value.bv) (Code.proof_i32_shl l r)
  | .shrS => encodeArithmetic (fun value => word32 value.bv) (Code.proof_i32_shr_s l r)
  | .shrU => encodeArithmetic (fun value => word32 value.bv) (Code.proof_i32_shr_u lu ru)
  | .rotl => encodeArithmetic (fun value => word32 value.bv) (Code.I32.Insts.Wasmi_coreValueIntegerI32.rotl l r)
  | .rotr => encodeArithmetic (fun value => word32 value.bv) (Code.I32.Insts.Wasmi_coreValueIntegerI32.rotr l r)

def i64Kernel (op : Opcode) (lhs rhs : BitVec 64) :
    Option (Except Code.trap.TrapCode (BitVec 64)) :=
  let l : I64 := ⟨lhs⟩
  let r : I64 := ⟨rhs⟩
  let lu : U64 := ⟨lhs⟩
  let ru : U64 := ⟨rhs⟩
  match op with
  | .add => encodeArithmetic (·.bv) (Code.I64.Insts.Wasmi_coreValueArithmeticOpsI64.add l r)
  | .sub => encodeArithmetic (·.bv) (Code.I64.Insts.Wasmi_coreValueArithmeticOpsI64.sub l r)
  | .mul => encodeArithmetic (·.bv) (Code.I64.Insts.Wasmi_coreValueArithmeticOpsI64.mul l r)
  | .divS => encodeFallible (·.bv) (Code.I64.Insts.Wasmi_coreValueIntegerI64.div l r)
  | .divU => encodeFallible (·.bv) (Code.U64.Insts.Wasmi_coreValueIntegerU64.div lu ru)
  | .remS => encodeFallible (·.bv) (Code.I64.Insts.Wasmi_coreValueIntegerI64.rem l r)
  | .remU => encodeFallible (·.bv) (Code.U64.Insts.Wasmi_coreValueIntegerU64.rem lu ru)
  | .and => encodeArithmetic (·.bv) (Code.proof_i64_and l r)
  | .or => encodeArithmetic (·.bv) (Code.proof_i64_or l r)
  | .xor => encodeArithmetic (·.bv) (Code.proof_i64_xor l r)
  | .shl => encodeArithmetic (·.bv) (Code.proof_i64_shl l r)
  | .shrS => encodeArithmetic (·.bv) (Code.proof_i64_shr_s l r)
  | .shrU => encodeArithmetic (·.bv) (Code.proof_i64_shr_u lu ru)
  | .rotl => encodeArithmetic (·.bv) (Code.I64.Insts.Wasmi_coreValueIntegerI64.rotl l r)
  | .rotr => encodeArithmetic (·.bv) (Code.I64.Insts.Wasmi_coreValueIntegerI64.rotr l r)

def nativeTrap : Integer.Trap → Code.trap.TrapCode
  | .integerDivisionByZero => .IntegerDivisionByZero
  | .integerOverflow => .IntegerOverflow

theorem i32Kernel_eq (op : Opcode) (lhs rhs : BitVec 64) :
    i32Kernel op lhs rhs =
      some ((Integer.evalBin op.wasm (bits32 lhs) (bits32 rhs)).map word32
        |>.mapError nativeTrap) := by
  cases op with
  | add => rfl
  | sub => rfl
  | mul => rfl
  | divS => simp only [i32Kernel, Opcode.wasm]; rw [Bridge.i32_divS]
            cases Integer.evalBin .divS (bits32 lhs) (bits32 rhs) with
            | ok _ => rfl
            | error t => cases t <;> rfl
  | divU => simp only [i32Kernel, Opcode.wasm]; rw [Bridge.i32_divU]
            cases Integer.evalBin .divU (bits32 lhs) (bits32 rhs) with
            | ok _ => rfl
            | error t => cases t <;> rfl
  | remS => simp only [i32Kernel, Opcode.wasm]; rw [Bridge.i32_remS]
            cases Integer.evalBin .remS (bits32 lhs) (bits32 rhs) with
            | ok _ => rfl
            | error t => cases t <;> rfl
  | remU => simp only [i32Kernel, Opcode.wasm]; rw [Bridge.i32_remU]
            cases Integer.evalBin .remU (bits32 lhs) (bits32 rhs) with
            | ok _ => rfl
            | error t => cases t <;> rfl
  | and | or | xor | shl | shrS | shrU | rotl | rotr =>
    simp only [i32Kernel, Opcode.wasm,
      Bridge.i32_and, Bridge.i32_or, Bridge.i32_xor, Bridge.i32_shl,
      Bridge.i32_shrS, Bridge.i32_shrU, Bridge.i32_rotl, Bridge.i32_rotr]
    all_goals rfl

theorem i64Kernel_eq (op : Opcode) (lhs rhs : BitVec 64) :
    i64Kernel op lhs rhs =
      some ((Integer.evalBin op.wasm lhs rhs).map id
        |>.mapError nativeTrap) := by
  cases op with
  | add => rfl
  | sub => rfl
  | mul => rfl
  | divS => simp only [i64Kernel, Opcode.wasm]; rw [Bridge.i64_divS]
            cases Integer.evalBin .divS lhs rhs with
            | ok _ => rfl
            | error t => cases t <;> rfl
  | divU => simp only [i64Kernel, Opcode.wasm]; rw [Bridge.i64_divU]
            cases Integer.evalBin .divU lhs rhs with
            | ok _ => rfl
            | error t => cases t <;> rfl
  | remS => simp only [i64Kernel, Opcode.wasm]; rw [Bridge.i64_remS]
            cases Integer.evalBin .remS lhs rhs with
            | ok _ => rfl
            | error t => cases t <;> rfl
  | remU => simp only [i64Kernel, Opcode.wasm]; rw [Bridge.i64_remU]
            cases Integer.evalBin .remU lhs rhs with
            | ok _ => rfl
            | error t => cases t <;> rfl
  | and | or | xor | shl | shrS | shrU | rotl | rotr =>
    simp only [i64Kernel, Opcode.wasm,
      Bridge.i64_and, Bridge.i64_or, Bridge.i64_xor, Bridge.i64_shl,
      Bridge.i64_shrS, Bridge.i64_shrU, Bridge.i64_rotl, Bridge.i64_rotr]
    all_goals rfl

def decodeWord : (width : ValType) → BitVec 64 → BitVec (Operands.bits width)
  | .i32 => bits32
  | .i64 => id

def decodeValue (width : ValType) (word : BitVec 64) : Value :=
  Operands.pack width (decodeWord width word)

def encodeWord : (width : ValType) → BitVec (Operands.bits width) → BitVec 64
  | .i32 => word32
  | .i64 => id

@[simp] theorem decode_encode (width : ValType) (bits : BitVec (Operands.bits width)) :
    decodeWord width (encodeWord width bits) = bits := by
  cases width <;> simp [decodeWord, encodeWord, bits32, word32]

/-- The sign extension applies to the i64 visitor's signed 32-bit immediate.
The shared Const32 visitor instead reads native-endian bytes as a u32. -/
def immediate : (width : ValType) → BitVec 32 → BitVec (Operands.bits width)
  | .i32 => id
  | .i64 => fun bits => bits.signExtend 64

def kernel : ValType → Opcode → BitVec 64 → BitVec 64 →
    Option (Except Code.trap.TrapCode (BitVec 64))
  | .i32 => i32Kernel
  | .i64 => i64Kernel

theorem kernel_eq (width : ValType) (op : Opcode) (lhs rhs : BitVec 64) :
    kernel width op lhs rhs =
      some ((Integer.evalBin op.wasm (decodeWord width lhs) (decodeWord width rhs)).map (encodeWord width)
        |>.mapError nativeTrap) := by
  cases width
  · exact i32Kernel_eq op lhs rhs
  · exact i64Kernel_eq op lhs rhs

private def unaryKernel :
    (width : ValType) → Integer.UnOp → BitVec (Operands.bits width) → Result (BitVec (Operands.bits width))
  | .i32, .clz, value => (·.bv) <$> Code.I32.Insts.Wasmi_coreValueIntegerI32.leading_zeros ⟨value⟩
  | .i32, .ctz, value => (·.bv) <$> Code.I32.Insts.Wasmi_coreValueIntegerI32.trailing_zeros ⟨value⟩
  | .i32, .popcnt, value => (·.bv) <$> Code.I32.Insts.Wasmi_coreValueIntegerI32.count_ones ⟨value⟩
  | .i64, .clz, value => (·.bv) <$> Code.I64.Insts.Wasmi_coreValueIntegerI64.leading_zeros ⟨value⟩
  | .i64, .ctz, value => (·.bv) <$> Code.I64.Insts.Wasmi_coreValueIntegerI64.trailing_zeros ⟨value⟩
  | .i64, .popcnt, value => (·.bv) <$> Code.I64.Insts.Wasmi_coreValueIntegerI64.count_ones ⟨value⟩

private theorem unaryKernel_eq (width : ValType) (op : Integer.UnOp) (value : BitVec (Operands.bits width)) :
    unaryKernel width op value = .ok (Integer.evalUn op value) := by
  cases width <;> cases op <;> simp only [unaryKernel, Bridge.i32_clz, Bridge.i32_ctz,
    Bridge.i32_popcnt, Bridge.i64_clz, Bridge.i64_ctz, Bridge.i64_popcnt,
    map_eq_pure_bind, bind_tc_ok, pure_tc_eq]

private def evalScalarTop (source target : ValType)
    (kernel : BitVec (Operands.bits source) → Result (BitVec (Operands.bits target)))
    (stack : Stack) : Option Stack :=
  stack.evalTop fun word =>
    match (kernel (decodeWord source word)).match with
    | .ok result => some (encodeWord target result)
    | _ => none

def evalUnary (width : ValType) (op : Integer.UnOp) (stack : Stack) : Option Stack :=
  evalScalarTop width width (unaryKernel width op) stack

/-- The unary count visitor updates the same top operand as the typed VM
step, preserving the operand width, stack height and spare slots. -/
theorem unary_step (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (width : ValType) (op : Integer.UnOp) (word : BitVec 64)
    (live spare : List (BitVec 64)) (tail : List Value) (rest : List SorobanLean.Wasm.Instr) :
    let value := decodeWord width word
    let result := Integer.evalUn op value
    evalUnary width op ⟨word :: live, spare⟩ = some ⟨encodeWord width result :: live, spare⟩ ∧
    VM.step m host limits { state with frame := { state.frame with
      code := .numeric (.un width op) :: rest, stack := Operands.pack width value :: tail } } =
      .next { state with frame := { state.frame with code := rest, stack := Operands.pack width result :: tail } } := by
  dsimp
  constructor
  · simp only [evalUnary, evalScalarTop, Stack.evalTop, unaryKernel_eq]
    rfl
  · exact VM.numeric_step m host limits state _ _ _ rest (Operands.unary_step width op _ tail)

/-- Each pinned conversion specifies the operand and result widths. -/
inductive Conversion : ValType → ValType → Type where
  | i32WrapI64 : Conversion .i64 .i32
  | i64ExtendI32S : Conversion .i32 .i64
  | i64ExtendI32U : Conversion .i32 .i64
  | i32Extend8S : Conversion .i32 .i32
  | i32Extend16S : Conversion .i32 .i32
  | i64Extend8S : Conversion .i64 .i64
  | i64Extend16S : Conversion .i64 .i64
  | i64Extend32S : Conversion .i64 .i64

section

variable {source target : ValType}

def Conversion.wasm : Conversion source target → Numeric
  | .i32WrapI64 => .wrapI64
  | .i64ExtendI32S => .extendI32 true
  | .i64ExtendI32U => .extendI32 false
  | .i32Extend8S => .signExtend .i32 8
  | .i32Extend16S => .signExtend .i32 16
  | .i64Extend8S => .signExtend .i64 8
  | .i64Extend16S => .signExtend .i64 16
  | .i64Extend32S => .signExtend .i64 32

def Conversion.result : Conversion source target →
    BitVec (Operands.bits source) → BitVec (Operands.bits target)
  | .i32WrapI64 => Integer.wrapI64
  | .i64ExtendI32S => Integer.extendI32S
  | .i64ExtendI32U => Integer.extendI32U
  | .i32Extend8S => Integer.signExtendLow 8
  | .i32Extend16S => Integer.signExtendLow 16
  | .i64Extend8S => Integer.signExtendLow 8
  | .i64Extend16S => Integer.signExtendLow 16
  | .i64Extend32S => Integer.signExtendLow 32

private def Conversion.kernel : Conversion source target →
    BitVec (Operands.bits source) → Result (BitVec (Operands.bits target))
  | .i32WrapI64, value =>
    (·.bv) <$> Code.I64.Insts.Wasmi_coreValueWrapIntoI32.wrap_into ⟨value⟩
  | .i64ExtendI32S, value =>
    (·.bv) <$> Code.I32.Insts.Wasmi_coreValueExtendIntoI64.extend_into ⟨value⟩
  | .i64ExtendI32U, value =>
    (·.bv) <$> Code.U32.Insts.Wasmi_coreValueExtendIntoI64.extend_into ⟨value⟩
  | .i32Extend8S, value =>
    (·.bv) <$> Code.I32.Insts.Wasmi_coreValueSignExtendFromI8.sign_extend_from ⟨value⟩
  | .i32Extend16S, value =>
    (·.bv) <$> Code.I32.Insts.Wasmi_coreValueSignExtendFromI16.sign_extend_from ⟨value⟩
  | .i64Extend8S, value =>
    (·.bv) <$> Code.I64.Insts.Wasmi_coreValueSignExtendFromI8.sign_extend_from ⟨value⟩
  | .i64Extend16S, value =>
    (·.bv) <$> Code.I64.Insts.Wasmi_coreValueSignExtendFromI16.sign_extend_from ⟨value⟩
  | .i64Extend32S, value =>
    (·.bv) <$> Code.I64.Insts.Wasmi_coreValueSignExtendFromI32.sign_extend_from ⟨value⟩

private theorem Conversion.kernel_eq (op : Conversion source target) (value : BitVec (Operands.bits source)) :
    op.kernel value = .ok (op.result value) := by
  cases op <;> simp only [Conversion.kernel, Conversion.result,
    Bridge.i32_wrap_i64, Bridge.i64_extend_i32_s, Bridge.i64_extend_i32_u,
    Bridge.i32_extend8_s, Bridge.i32_extend16_s, Bridge.i64_extend8_s, Bridge.i64_extend16_s,
    Bridge.i64_extend32_s, map_eq_pure_bind, bind_tc_ok, pure_tc_eq]

private theorem Conversion.operand_step (op : Conversion source target)
    (value : BitVec (Operands.bits source)) (tail : List Value) :
    Operands.evalNumeric op.wasm (Operands.pack source value :: tail) =
      .ok (Operands.pack target (op.result value) :: tail) := by
  cases op <;> first
    | exact Operands.wrap_step value tail
    | exact Operands.extend_step _ value tail
    | exact Operands.sign_extend_step _ _ value tail (by decide)

def evalConversion (op : Conversion source target) (stack : Stack) : Option Stack :=
  evalScalarTop source target op.kernel stack

/-- A native unary conversion replaces the stack word. The matching Wasm
step records the resulting width and preserves the rest of the frame. -/
theorem conversion_step (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (op : Conversion source target) (word : BitVec 64)
    (live spare : List (BitVec 64)) (tail : List Value) (rest : List SorobanLean.Wasm.Instr) :
    let value := decodeWord source word
    let result := op.result value
    evalConversion op ⟨word :: live, spare⟩ = some ⟨encodeWord target result :: live, spare⟩ ∧
    VM.step m host limits { state with frame := { state.frame with
      code := .numeric op.wasm :: rest, stack := Operands.pack source value :: tail } } =
      .next { state with frame := { state.frame with code := rest, stack := Operands.pack target result :: tail } } := by
  dsimp
  constructor
  · simp only [evalConversion, evalScalarTop, Stack.evalTop, Conversion.kernel_eq]
    rfl
  · exact VM.numeric_step m host limits state _ _ _ rest (op.operand_step _ _)

end

/-- The fragment uses a single operand width throughout. The width selects the
    actual Wasmi visitor for immediate and binary instructions. -/
inductive Instr where
  | immediate32 (value : BitVec 32)
  | binary (op : Opcode)
  | ret

def Instr.lower (width : ValType) : Instr → List SorobanLean.Wasm.Instr
  | .immediate32 value => [.const (Operands.pack width (immediate width value))]
  | .binary op => [.numeric (.bin width op.wasm)]
  | .ret => []

structure State where
  code : List Instr
  ip : Nat
  stack : Stack

inductive Transition where
  | next (state : State)
  | ret (word : BitVec 64)
  | trap (code : Code.trap.TrapCode) (state : State)

def step (width : ValType) (s : State) : Option Transition :=
  match s.code with
  | [] => none
  | .immediate32 value :: rest =>
    (s.stack.push (encodeWord width (immediate width value))).map fun stack =>
      .next ⟨rest, s.ip + 1, stack⟩
  | .binary op :: rest => do
    let result ← evalTop2 s.stack (kernel width op)
    match result with
    | .ok stack => some (.next ⟨rest, s.ip + 1, stack⟩)
    | .trap trap stack => some (.trap trap { s with stack })
  | .ret :: [] =>
    match s.stack.live with
    | [word] => some (.ret word)
    | _ => none
  | .ret :: _ :: _ => none

def Advances (width : ValType) (before after : State) : Prop := step width before = some (.next after)

inductive Observation (width : ValType) where
  | result (bits : BitVec (Operands.bits width))
  | trap (code : Code.trap.TrapCode)

def Finishes (width : ValType) (before : State) (outcome : Observation width) : Prop :=
  match outcome with
  | .result bits => ∃ word, bits = decodeWord width word ∧ step width before = some (.ret word)
  | .trap code => ∃ final, step width before = some (.trap code final)

def Related (width : ValType) (native : State) (model : VM.State σ) : Prop :=
  model.frame.code = native.code.flatMap (Instr.lower width) ∧
  model.frame.stack = native.stack.live.map (decodeValue width) ∧
  model.frame.result = some width ∧ model.frame.labels = [] ∧ model.callers = []

def Observes {width : ValType} : Observation width → VM.Result → VM.State σ → Prop
  | .result bits, result, _ => result = .ok (some (Operands.pack width bits))
  | .trap code, result, _ => ∃ trap, code = nativeTrap trap ∧ result = .error (.integer trap)

private theorem constantAdvance (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (model : VM.State σ) (value : Value) (rest : List SorobanLean.Wasm.Instr)
    (code : model.frame.code = .const value :: rest) :
    VM.step m host limits model = .next { model with frame := { model.frame with
      code := rest, stack := value :: model.frame.stack } } := by
  have changeCode : { model with frame := { model.frame with code := model.frame.code } } = model := by
    cases model with | mk frame _ _ _ => cases frame; rfl
  simpa [← code, changeCode] using VM.constant_step m host limits model value rest

private theorem binaryTransition (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (model : VM.State σ) (width : ValType) (op : Opcode) (lhs rhs : BitVec (Operands.bits width))
    (tail : List Value) (rest : List SorobanLean.Wasm.Instr)
    (code : model.frame.code = .numeric (.bin width op.wasm) :: rest)
    (stack : model.frame.stack = Operands.pack width rhs :: Operands.pack width lhs :: tail) :
    VM.step m host limits model =
      match Integer.evalBin op.wasm lhs rhs with
      | .ok value => .next { model with frame := { model.frame with
          code := rest, stack := Operands.pack width value :: tail } }
      | .error trap => .done (.error (.integer trap)) model := by
  have update : { model with frame := { model.frame with
      stack := model.frame.stack, code := model.frame.code } } = model := by
    cases model with | mk frame _ _ _ => cases frame; rfl
  have transition := VM.integer_binary_step m host limits model width op.wasm lhs rhs tail rest
  cases evaluated : Integer.evalBin op.wasm lhs rhs <;>
    simpa [← code, ← stack, update, evaluated] using transition

theorem forwardSimulation (width : ValType) (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig) :
    ForwardSimulation (Advances width) (Finishes width) (VM.step m host limits) (Related width) Observes where
  advance_matches := by
    rintro ⟨code, ip, ⟨live, spare⟩⟩ after model transition
      ⟨modelCode, modelStack, modelResult, labels, callers⟩
    cases code with
    | nil => simp [Advances, step] at transition
    | cons op rest =>
      cases op with
      | immediate32 bits =>
        cases spare with
        | nil => simp [Advances, step, Stack.push] at transition
        | cons slot spare =>
          simp [Advances, step, Stack.push] at transition
          subst after
          let next := { model with frame := { model.frame with
            code := rest.flatMap (Instr.lower width)
            stack := Operands.pack width (immediate width bits) :: model.frame.stack } }
          have advanced := constantAdvance m host limits model
            (Operands.pack width (immediate width bits)) _ modelCode
          refine ⟨next, .next advanced .refl, ?_⟩
          refine ⟨rfl, ?_, modelResult, labels, callers⟩
          simp [next, modelStack, decodeValue]
      | binary op =>
        cases live with
        | nil => simp [Advances, step, evalTop2, Stack.pop] at transition
        | cons rhs live =>
          cases live with
          | nil => simp [Advances, step, evalTop2, Stack.pop] at transition
          | cons lhs tail =>
            have modeled := binaryTransition m host limits model width op
              (decodeWord width lhs) (decodeWord width rhs) (tail.map (decodeValue width))
              _ modelCode modelStack
            cases result : Integer.evalBin op.wasm (decodeWord width lhs) (decodeWord width rhs) with
            | error trap =>
              simp [Advances, step, evalTop2, Stack.pop, kernel_eq, result, Except.map, Except.mapError] at transition
            | ok bits =>
              simp [Advances, step, evalTop2, Stack.pop, kernel_eq, result, Except.map, Except.mapError] at transition
              subst after
              let next := { model with frame := { model.frame with
                code := rest.flatMap (Instr.lower width)
                stack := Operands.pack width bits :: tail.map (decodeValue width) } }
              refine ⟨next, .next ?_ .refl, rfl, ?_, modelResult, labels, callers⟩
              · rw [result] at modeled
                exact modeled
              · simp [next, decodeValue]
      | ret =>
        cases rest with
        | cons => simp [Advances, step] at transition
        | nil =>
          cases live with
          | nil => simp [Advances, step] at transition
          | cons word tail => cases tail <;> simp [Advances, step] at transition
  finish_matches := by
    rintro ⟨code, ip, ⟨live, spare⟩⟩ outcome model transition
      ⟨modelCode, modelStack, modelResult, labels, callers⟩
    cases outcome with
    | result bits =>
      obtain ⟨word, rfl, transition⟩ := transition
      cases code with
      | nil => simp [step] at transition
      | cons op rest =>
        cases op with
        | immediate32 bits =>
          cases spare <;> simp [step, Stack.push] at transition
        | binary op =>
          cases live with
          | nil => simp [step, evalTop2, Stack.pop] at transition
          | cons rhs live => cases live with
            | nil => simp [step, evalTop2, Stack.pop] at transition
            | cons lhs tail =>
              cases result : Integer.evalBin op.wasm (decodeWord width lhs) (decodeWord width rhs) <;>
                simp [step, evalTop2, Stack.pop, kernel_eq, result, Except.map, Except.mapError] at transition
        | ret =>
          cases rest with
          | cons => simp [step] at transition
          | nil =>
            cases live with
            | nil => simp [step] at transition
            | cons actual tail =>
              cases tail with
              | cons => simp [step] at transition
              | nil =>
                simp [step] at transition
                subst word
                have update : { model with frame := { model.frame with code := [] } } = model := by
                  change model.frame.code = [] at modelCode
                  rw [← modelCode]
                refine ⟨1, .ok (some (decodeValue width actual)), model, .done ?_, rfl⟩
                have ended := VM.end_function_step m host limits model labels
                rw [← update]
                simpa [modelStack, modelResult, callers, decodeValue, Operands.pack_type] using ended
    | trap codeValue =>
      obtain ⟨after, transition⟩ := transition
      cases code with
      | nil => simp [step] at transition
      | cons op rest =>
        cases op with
        | immediate32 bits =>
          cases spare <;> simp [step, Stack.push] at transition
        | binary op =>
          cases live with
          | nil => simp [step, evalTop2, Stack.pop] at transition
          | cons rhs live => cases live with
            | nil => simp [step, evalTop2, Stack.pop] at transition
            | cons lhs tail =>
              cases result : Integer.evalBin op.wasm (decodeWord width lhs) (decodeWord width rhs) with
              | ok bits => simp [step, evalTop2, Stack.pop, kernel_eq, result, Except.map, Except.mapError] at transition
              | error trap =>
                simp [step, evalTop2, Stack.pop, kernel_eq, result, Except.map, Except.mapError] at transition
                refine ⟨1, .error (.integer trap), model, .done ?_, trap, transition.1.symm, rfl⟩
                simpa [result] using binaryTransition m host limits model width op
                  (decodeWord width lhs) (decodeWord width rhs) (tail.map (decodeValue width))
                  _ modelCode modelStack
        | ret =>
          cases rest with
          | cons => simp [step] at transition
          | nil =>
            cases live with
            | nil => simp [step] at transition
            | cons word tail => cases tail <;> simp [step] at transition

/-- Transfer a finite Wasm execution's observation to a related native
bytecode execution. This compares the integer return bits or integer trap. -/
theorem matches_completed_run {width : ValType} {outcome : Observation width}
    (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (initial : Related width native model)
    (execution : NativeTerminates (Advances width) (Finishes width) native outcome)
    (completed : VM.run m host limits fuel model = (result, final))
    (notLimit : result ≠ .error .outOfFuel) :
    Observes outcome result final :=
  (forwardSimulation width m host limits).matches_completed_run initial execution completed notLimit

private def sample (op : Opcode) (lhs rhs : BitVec 32) : State :=
  ⟨[.immediate32 lhs, .immediate32 rhs, .binary op, .ret], 0, ⟨[], [0, 0]⟩⟩

private def sampleModel (width : ValType) (op : Opcode) (lhs rhs : BitVec 32) : VM.State Unit :=
  ⟨{ result := some width, code := (sample op lhs rhs).code.flatMap (Instr.lower width) }, [], {}, ()⟩

private def noHost : VM.Host Unit :=
  fun _ _ memory _ => ⟨.error (.hostError 0 0), memory, ()⟩

/-- Subtraction exposes any reversal of the two native operand slots. -/
theorem subtraction_preserves_operand_order
    (execution : NativeTerminates (Advances .i32) (Finishes .i32) (sample .sub 11 4) outcome) :
    Observes outcome (.ok (some (.i32 7))) (sampleModel .i32 .sub 11 4) := by
  let final : VM.State Unit :=
    { sampleModel .i32 .sub 11 4 with frame :=
      { (sampleModel .i32 .sub 11 4).frame with code := [], stack := [.i32 7] } }
  have completed : VM.run {} noHost {} 4 (sampleModel .i32 .sub 11 4) = (.ok (some (.i32 7)), final) := rfl
  have observed := matches_completed_run {} noHost {} (model := sampleModel .i32 .sub 11 4)
    (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) execution completed (by intro impossible; cases impossible)
  cases outcome <;> exact observed

/-- The fallible visitor returns the same integer trap observed by Wasm. -/
theorem division_by_zero_preserves_trap
    (execution : NativeTerminates (Advances .i32) (Finishes .i32) (sample .divS 11 0) outcome) :
    Observes outcome (.error (.integer .integerDivisionByZero)) (sampleModel .i32 .divS 11 0) := by
  let final : VM.State Unit :=
    { sampleModel .i32 .divS 11 0 with frame :=
      { (sampleModel .i32 .divS 11 0).frame with
        code := [.numeric (.bin .i32 .divS)]
        stack := [.i32 0, .i32 11] } }
  have completed : VM.run {} noHost {} 3 (sampleModel .i32 .divS 11 0) =
      (.error (.integer .integerDivisionByZero), final) := rfl
  have observed := matches_completed_run {} noHost {} (model := sampleModel .i32 .divS 11 0)
    (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) execution completed (by intro impossible; cases impossible)
  cases outcome <;> exact observed

/-- Both transferred observations occur in the source-level cursor model. -/
theorem sample_runs :
    NativeTerminates (Advances .i32) (Finishes .i32) (sample .sub 11 4) (.result 7) ∧
    NativeTerminates (Advances .i32) (Finishes .i32) (sample .divS 11 0) (.trap .IntegerDivisionByZero) := by
  constructor
  · refine .next (middle := ⟨[.immediate32 4, .binary .sub, .ret], 1, ⟨[11], [0]⟩⟩) (by rfl) ?_
    refine .next (middle := ⟨[.binary .sub, .ret], 2, ⟨[4, 11], []⟩⟩) (by rfl) ?_
    refine .next (middle := ⟨[.ret], 3, ⟨[7], [4]⟩⟩) ?_ (.done ⟨7, rfl, rfl⟩)
    simp [Advances, step, evalTop2, Stack.pop, kernel, i32Kernel_eq, Opcode.wasm,
      Integer.evalBin, Except.map, Except.mapError]
  · refine .next (middle := ⟨[.immediate32 0, .binary .divS, .ret], 1, ⟨[11], [0]⟩⟩) (by rfl) ?_
    refine .next (middle := ⟨[.binary .divS, .ret], 2, ⟨[0, 11], []⟩⟩) (by rfl) ?_
    refine .done ⟨⟨[.binary .divS, .ret], 2, ⟨[11], [0]⟩⟩, ?_⟩
    simp [step, evalTop2, Stack.pop, kernel, i32Kernel_eq, Opcode.wasm,
      Integer.evalBin, Except.map, Except.mapError, nativeTrap]

private def overflowingDivision : State :=
  ⟨[.binary .divS, .ret], 0, ⟨[0xffffffffffffffff, 0x8000000000000000], []⟩⟩

private def overflowingDivisionModel : VM.State Unit :=
  ⟨{ result := some .i64, code := [.numeric (.bin .i64 .divS)],
      stack := [.i64 0xffffffffffffffff, .i64 0x8000000000000000] }, [], {}, ()⟩

/-- A negative immediate and a result wider than i32 exercise full-width
operand transport and native return. -/
theorem i64_subtraction_observation
    (execution : NativeTerminates (Advances .i64) (Finishes .i64)
      (sample .sub 0x80000000 0x7fffffff) outcome) :
    Observes outcome (.ok (some (.i64 0xffffffff00000001)))
      (sampleModel .i64 .sub 0x80000000 0x7fffffff) := by
  let model := sampleModel .i64 .sub 0x80000000 0x7fffffff
  let final := { model with frame := { model.frame with code := [], stack := [.i64 0xffffffff00000001] } }
  have completed : VM.run {} noHost {} 4 model =
      (.ok (some (.i64 0xffffffff00000001)), final) := rfl
  have observed := matches_completed_run {} noHost {} (model := model)
    (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) execution completed (by intro impossible; cases impossible)
  cases outcome <;> exact observed

/-- Signed division overflow terminates at the fallible visitor and preserves
the Wasm integer-overflow observation. -/
theorem i64_division_overflow_observation
    (execution : NativeTerminates (Advances .i64) (Finishes .i64) overflowingDivision outcome) :
    Observes outcome (.error (.integer .integerOverflow)) overflowingDivisionModel := by
  have completed : VM.run {} noHost {} 1 overflowingDivisionModel =
      (.error (.integer .integerOverflow), overflowingDivisionModel) := rfl
  exact matches_completed_run {} noHost {} (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    execution completed (by intro impossible; cases impossible)

theorem i64_samples :
    NativeTerminates (Advances .i64) (Finishes .i64) (sample .sub 0x80000000 0x7fffffff)
      (.result 0xffffffff00000001) ∧
    NativeTerminates (Advances .i64) (Finishes .i64) overflowingDivision
      (.trap .IntegerOverflow) := by
  constructor
  · refine .next (middle := ⟨[.immediate32 0x7fffffff, .binary .sub, .ret],
      1, ⟨[0xffffffff80000000], [0]⟩⟩) (by rfl) ?_
    refine .next (middle := ⟨[.binary .sub, .ret], 2,
      ⟨[0x7fffffff, 0xffffffff80000000], []⟩⟩) (by rfl) ?_
    refine .next (middle := ⟨[.ret], 3, ⟨[0xffffffff00000001], [0x7fffffff]⟩⟩)
      (by rfl) (.done ⟨0xffffffff00000001, rfl, rfl⟩)
  · refine .done ⟨⟨[.binary .divS, .ret], 0,
      ⟨[0x8000000000000000], [0xffffffffffffffff]⟩⟩, ?_⟩
    simp only [overflowingDivision, step, evalTop2, Stack.pop, kernel, i64Kernel_eq]
    rfl

end NativeWasmi.Dispatch
