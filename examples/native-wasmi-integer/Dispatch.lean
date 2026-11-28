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
  deriving DecidableEq

def Opcode.wasm : Opcode → Integer.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .divS => .divS
  | .divU => .divU
  | .remS => .remS
  | .remU => .remU

abbrev bits32 (word : BitVec 64) : BitVec 32 := word.truncate 32
abbrev word32 (bits : BitVec 32) : BitVec 64 := bits.zeroExtend 64

private def encodeArithmetic (extract : α → BitVec 32) :
    Aeneas.Std.Result α → Option (Except Code.trap.TrapCode (BitVec 64)) :=
  fun result => match result.match with
  | .ok value => some (.ok (word32 (extract value)))
  | _ => none

private def encodeFallible (extract : α → BitVec 32) :
    Aeneas.Std.Result (core.result.Result α Code.trap.TrapCode) →
      Option (Except Code.trap.TrapCode (BitVec 64)) :=
  fun result => match result.match with
  | .ok (.Ok value) => some (.ok (word32 (extract value)))
  | .ok (.Err trap) => some (.error trap)
  | _ => none

def i32Kernel (op : Opcode) (lhs rhs : BitVec 64) :
    Option (Except Code.trap.TrapCode (BitVec 64)) :=
  let l : I32 := ⟨bits32 lhs⟩
  let r : I32 := ⟨bits32 rhs⟩
  let lu : U32 := ⟨bits32 lhs⟩
  let ru : U32 := ⟨bits32 rhs⟩
  match op with
  | .add => encodeArithmetic (·.bv) (Code.I32.Insts.Wasmi_coreValueArithmeticOpsI32.add l r)
  | .sub => encodeArithmetic (·.bv) (Code.I32.Insts.Wasmi_coreValueArithmeticOpsI32.sub l r)
  | .mul => encodeArithmetic (·.bv) (Code.I32.Insts.Wasmi_coreValueArithmeticOpsI32.mul l r)
  | .divS => encodeFallible (·.bv) (Code.I32.Insts.Wasmi_coreValueIntegerI32.div l r)
  | .divU => encodeFallible (·.bv) (Code.U32.Insts.Wasmi_coreValueIntegerU32.div lu ru)
  | .remS => encodeFallible (·.bv) (Code.I32.Insts.Wasmi_coreValueIntegerI32.rem l r)
  | .remU => encodeFallible (·.bv) (Code.U32.Insts.Wasmi_coreValueIntegerU32.rem lu ru)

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

inductive Instr where
  | const32 (value : BitVec 32)
  | binary (op : Opcode)
  | ret

def Instr.lower : Instr → List SorobanLean.Wasm.Instr
  | .const32 value => [.const (.i32 value)]
  | .binary op => [.numeric (.bin .i32 op.wasm)]
  | .ret => []

structure State where
  code : List Instr
  ip : Nat
  stack : Stack

inductive Transition where
  | next (state : State)
  | ret (word : BitVec 64)
  | trap (code : Code.trap.TrapCode) (state : State)

def step (s : State) : Option Transition :=
  match s.code with
  | [] => none
  | .const32 value :: rest =>
    (s.stack.push (word32 value)).map fun stack =>
      .next ⟨rest, s.ip + 1, stack⟩
  | .binary op :: rest => do
    let result ← evalTop2 s.stack (i32Kernel op)
    match result with
    | .ok stack => some (.next ⟨rest, s.ip + 1, stack⟩)
    | .trap trap stack => some (.trap trap { s with stack })
  | .ret :: [] =>
    match s.stack.live with
    | [word] => some (.ret word)
    | _ => none
  | .ret :: _ :: _ => none

def Advances (before after : State) : Prop := step before = some (.next after)

inductive Observation where
  | result (bits : BitVec 32)
  | trap (code : Code.trap.TrapCode)

def Finishes (before : State) (outcome : Observation) : Prop :=
  match outcome with
  | .result bits => ∃ word, bits = bits32 word ∧ step before = some (.ret word)
  | .trap code => ∃ final, step before = some (.trap code final)

def Related (native : State) (model : VM.State σ) : Prop :=
  model.frame.code = native.code.flatMap Instr.lower ∧
  model.frame.stack = native.stack.live.map (fun word => .i32 (bits32 word)) ∧
  model.frame.result = some .i32 ∧ model.frame.labels = [] ∧ model.callers = []

def Observes : Observation → VM.Result → VM.State σ → Prop
  | .result bits, result, _ => result = .ok (some (.i32 bits))
  | .trap code, result, _ => ∃ trap, code = nativeTrap trap ∧ result = .error (.integer trap)

private theorem constantAdvance (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (model : VM.State σ) (bits : BitVec 32) (rest : List SorobanLean.Wasm.Instr)
    (code : model.frame.code = .const (.i32 bits) :: rest) :
    VM.step m host limits model = .next { model with frame := { model.frame with
      code := rest, stack := .i32 bits :: model.frame.stack } } := by
  have changeCode : { model with frame := { model.frame with code := model.frame.code } } = model := by
    cases model with | mk frame _ _ _ => cases frame; rfl
  simpa [← code, changeCode] using VM.constant_step m host limits model (.i32 bits) rest

private theorem binaryTransition (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (model : VM.State σ) (op : Opcode) (lhs rhs : BitVec 32)
    (tail : List Value) (rest : List SorobanLean.Wasm.Instr)
    (code : model.frame.code = .numeric (.bin .i32 op.wasm) :: rest)
    (stack : model.frame.stack = .i32 rhs :: .i32 lhs :: tail) :
    VM.step m host limits model =
      match Integer.evalBin op.wasm lhs rhs with
      | .ok value => .next { model with frame := { model.frame with code := rest, stack := .i32 value :: tail } }
      | .error trap => .done (.error (.integer trap)) model := by
  have update : { model with frame := { model.frame with
      stack := model.frame.stack, code := model.frame.code } } = model := by
    cases model with | mk frame _ _ _ => cases frame; rfl
  have transition := VM.i32_binary_step m host limits model op.wasm lhs rhs tail rest
  cases evaluated : Integer.evalBin op.wasm lhs rhs <;>
    simpa [← code, ← stack, update, evaluated] using transition

theorem forwardSimulation (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig) :
    ForwardSimulation Advances Finishes (VM.step m host limits) Related Observes where
  advance_matches := by
    rintro ⟨code, ip, ⟨live, spare⟩⟩ after model transition
      ⟨modelCode, modelStack, modelResult, labels, callers⟩
    cases code with
    | nil => simp [Advances, step] at transition
    | cons op rest =>
      cases op with
      | const32 bits =>
        cases spare with
        | nil => simp [Advances, step, Stack.push] at transition
        | cons slot spare =>
          simp [Advances, step, Stack.push] at transition
          subst after
          let next := { model with frame := { model.frame with
            code := rest.flatMap Instr.lower, stack := .i32 bits :: model.frame.stack } }
          refine ⟨next, .next (constantAdvance m host limits model bits _ modelCode) .refl, ?_⟩
          refine ⟨rfl, ?_, modelResult, labels, callers⟩
          simp [next, modelStack]
      | binary op =>
        cases live with
        | nil => simp [Advances, step, evalTop2, Stack.pop] at transition
        | cons rhs live =>
          cases live with
          | nil => simp [Advances, step, evalTop2, Stack.pop] at transition
          | cons lhs tail =>
            have modeled := binaryTransition m host limits model op (bits32 lhs) (bits32 rhs)
              (tail.map fun word => .i32 (bits32 word)) _ modelCode modelStack
            cases result : Integer.evalBin op.wasm (bits32 lhs) (bits32 rhs) with
            | error trap =>
              simp [Advances, step, evalTop2, Stack.pop, i32Kernel_eq, result, Except.map, Except.mapError] at transition
            | ok bits =>
              simp [Advances, step, evalTop2, Stack.pop, i32Kernel_eq, result, Except.map, Except.mapError] at transition
              subst after
              let next := { model with frame := { model.frame with
                code := rest.flatMap Instr.lower, stack := .i32 bits :: tail.map (fun word => .i32 (bits32 word)) } }
              refine ⟨next, .next ?_ .refl, rfl, ?_, modelResult, labels, callers⟩
              · rw [result] at modeled
                exact modeled
              · simp [next]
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
        | const32 bits =>
          cases spare <;> simp [step, Stack.push] at transition
        | binary op =>
          cases live with
          | nil => simp [step, evalTop2, Stack.pop] at transition
          | cons rhs live => cases live with
            | nil => simp [step, evalTop2, Stack.pop] at transition
            | cons lhs tail =>
              cases result : Integer.evalBin op.wasm (bits32 lhs) (bits32 rhs) <;>
                simp [step, evalTop2, Stack.pop, i32Kernel_eq, result, Except.map, Except.mapError] at transition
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
                refine ⟨1, .ok (some (.i32 (bits32 actual))), model, .done ?_, rfl⟩
                have ended := VM.end_function_step m host limits model labels
                rw [← update]
                simpa [modelStack, modelResult, callers, Value.type] using ended
    | trap codeValue =>
      obtain ⟨after, transition⟩ := transition
      cases code with
      | nil => simp [step] at transition
      | cons op rest =>
        cases op with
        | const32 bits =>
          cases spare <;> simp [step, Stack.push] at transition
        | binary op =>
          cases live with
          | nil => simp [step, evalTop2, Stack.pop] at transition
          | cons rhs live => cases live with
            | nil => simp [step, evalTop2, Stack.pop] at transition
            | cons lhs tail =>
              cases result : Integer.evalBin op.wasm (bits32 lhs) (bits32 rhs) with
              | ok bits => simp [step, evalTop2, Stack.pop, i32Kernel_eq, result, Except.map, Except.mapError] at transition
              | error trap =>
                simp [step, evalTop2, Stack.pop, i32Kernel_eq, result, Except.map, Except.mapError] at transition
                refine ⟨1, .error (.integer trap), model, .done ?_, trap, transition.1.symm, rfl⟩
                simpa [result] using binaryTransition m host limits model op (bits32 lhs) (bits32 rhs)
                  (tail.map fun word => .i32 (bits32 word)) _ modelCode modelStack
        | ret =>
          cases rest with
          | cons => simp [step] at transition
          | nil =>
            cases live with
            | nil => simp [step] at transition
            | cons word tail => cases tail <;> simp [step] at transition

/-- Transfer a finite Wasm execution's observation to a related native
bytecode execution. This compares the i32 return bits or integer trap. -/
theorem matches_completed_run (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (initial : Related native model) (execution : NativeTerminates Advances Finishes native outcome)
    (completed : VM.run m host limits fuel model = (result, final))
    (notLimit : result ≠ .error .outOfFuel) :
    Observes outcome result final :=
  (forwardSimulation m host limits).matches_completed_run initial execution completed notLimit

private def sample (op : Opcode) (lhs rhs : BitVec 32) : State :=
  ⟨[.const32 lhs, .const32 rhs, .binary op, .ret], 0, ⟨[], [0, 0]⟩⟩

private def sampleModel (op : Opcode) (lhs rhs : BitVec 32) : VM.State Unit :=
  ⟨{ result := some .i32, code := [ .const (.i32 lhs), .const (.i32 rhs),
    .numeric (.bin .i32 op.wasm)] }, [], {}, ()⟩

private def noHost : VM.Host Unit :=
  fun _ _ memory _ => ⟨.error (.hostError 0 0), memory, ()⟩

/-- Subtraction exposes any reversal of the two native operand slots. -/
theorem subtraction_preserves_operand_order
    (execution : NativeTerminates Advances Finishes (sample .sub 11 4) outcome) :
    Observes outcome (.ok (some (.i32 7))) (sampleModel .sub 11 4) := by
  let final : VM.State Unit :=
    { sampleModel .sub 11 4 with frame :=
      { (sampleModel .sub 11 4).frame with code := [], stack := [.i32 7] } }
  have completed : VM.run {} noHost {} 4 (sampleModel .sub 11 4) = (.ok (some (.i32 7)), final) := rfl
  have observed := matches_completed_run {} noHost {} (model := sampleModel .sub 11 4)
    (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) execution completed (by intro impossible; cases impossible)
  cases outcome <;> exact observed

/-- The fallible visitor returns the same integer trap observed by Wasm. -/
theorem division_by_zero_preserves_trap
    (execution : NativeTerminates Advances Finishes (sample .divS 11 0) outcome) :
    Observes outcome (.error (.integer .integerDivisionByZero)) (sampleModel .divS 11 0) := by
  let final : VM.State Unit :=
    { sampleModel .divS 11 0 with frame :=
      { (sampleModel .divS 11 0).frame with
        code := [.numeric (.bin .i32 .divS)]
        stack := [.i32 0, .i32 11] } }
  have completed : VM.run {} noHost {} 3 (sampleModel .divS 11 0) =
      (.error (.integer .integerDivisionByZero), final) := rfl
  have observed := matches_completed_run {} noHost {} (model := sampleModel .divS 11 0)
    (by exact ⟨rfl, rfl, rfl, rfl, rfl⟩) execution completed (by intro impossible; cases impossible)
  cases outcome <;> exact observed

/-- Both transferred observations occur in the source-level cursor model. -/
theorem sample_runs :
    NativeTerminates Advances Finishes (sample .sub 11 4) (.result 7) ∧
    NativeTerminates Advances Finishes (sample .divS 11 0) (.trap .IntegerDivisionByZero) := by
  constructor
  · refine .next (middle := ⟨[.const32 4, .binary .sub, .ret], 1, ⟨[11], [0]⟩⟩) (by rfl) ?_
    refine .next (middle := ⟨[.binary .sub, .ret], 2, ⟨[4, 11], []⟩⟩) (by rfl) ?_
    refine .next (middle := ⟨[.ret], 3, ⟨[7], [4]⟩⟩) ?_ (.done ⟨7, rfl, rfl⟩)
    simp [Advances, step, evalTop2, Stack.pop, i32Kernel_eq, Opcode.wasm,
      Integer.evalBin, Except.map, Except.mapError]
  · refine .next (middle := ⟨[.const32 0, .binary .divS, .ret], 1, ⟨[11], [0]⟩⟩) (by rfl) ?_
    refine .next (middle := ⟨[.binary .divS, .ret], 2, ⟨[0, 11], []⟩⟩) (by rfl) ?_
    refine .done ⟨⟨[.binary .divS, .ret], 2, ⟨[11], [0]⟩⟩, ?_⟩
    simp [step, evalTop2, Stack.pop, i32Kernel_eq, Opcode.wasm,
      Integer.evalBin, Except.map, Except.mapError, nativeTrap]

end NativeWasmi.Dispatch
