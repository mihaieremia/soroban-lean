import NativeWasmi.Dispatch

namespace NativeWasmi.Lowering

open SorobanLean.Wasm
open NativeWasmi.Dispatch (Related Observes)

private def opcode : Integer.BinOp → Option Dispatch.Opcode
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .divS => some .divS
  | .divU => some .divU
  | .remS => some .remS
  | .remU => some .remU
  | _ => none

private theorem opcode_roundtrip {op : Integer.BinOp} {native : Dispatch.Opcode}
    (translated : opcode op = some native) : native.wasm = op := by
  cases op <;> simp [opcode] at translated <;> (subst native; rfl)

/-- The successful branch of Rust's signed narrowing conversion. Values
requiring Wasmi's constant pool are outside this fragment. -/
def narrowI64 (bits : BitVec 64) : Option (BitVec 32) :=
  if -(2^31 : Int) ≤ bits.toInt ∧ bits.toInt < (2^31 : Int) then
    some (BitVec.ofInt 32 bits.toInt)
  else none

theorem narrowI64_sound {bits : BitVec 64} {immediate : BitVec 32}
    (translated : narrowI64 bits = some immediate) : immediate.signExtend 64 = bits := by
  unfold narrowI64 at translated
  split at translated
  next fits =>
    have payload := Option.some.inj translated
    subst immediate
    apply BitVec.toInt_inj.mp
    rw [BitVec.toInt_signExtend_of_le (by decide)]
    exact BitVec.toInt_ofInt_eq_self (by decide) fits.1 fits.2
  next => contradiction

/-- One reachable translator visit. The native instruction and height
update follow the checked Rust visitors after removing fuel accounting. -/
def visit (width : ValType) (height : Nat) : Instr → Option (Dispatch.Instr × Nat)
  | .const (.i32 bits) =>
    if width = .i32 then some (.immediate32 bits, height + 1) else none
  | .const (.i64 bits) => do
    if width ≠ .i64 then none else
      let immediate ← narrowI64 bits
      some (.immediate32 immediate, height + 1)
  | .numeric (.bin kind op) => do
    if kind ≠ width ∨ height < 2 then none else
      let op ← opcode op
      some (.binary op, height - 1)
  | _ => none

theorem visit_sound {width : ValType} {height nextHeight : Nat}
    {input : Instr} {output : Dispatch.Instr}
    (success : visit width height input = some (output, nextHeight)) :
    output.lower width = [input] := by
  cases input <;> try (solve | simp [visit] at success)
  case const value =>
    cases value
    case i32 bits =>
      cases width <;> simp [visit] at success
      obtain ⟨rfl, _⟩ := success
      rfl
    case i64 bits =>
      cases width
      · simp [visit] at success
      · cases narrowed : narrowI64 bits with
        | none => simp [visit, narrowed] at success
        | some immediate =>
          simp [visit, narrowed] at success
          obtain ⟨rfl, _⟩ := success
          simp [Dispatch.Instr.lower, Dispatch.immediate, Operands.pack, narrowI64_sound narrowed]
  case numeric numeric =>
    cases numeric <;> try (solve | simp [visit] at success)
    case bin kind op =>
      by_cases same : kind = width
      · subst kind
        by_cases shallow : height < 2
        · simp [visit, shallow] at success
        · cases encoded : opcode op with
          | none => simp [visit, shallow, encoded] at success
          | some native =>
            simp [visit, shallow, encoded] at success
            obtain ⟨rfl, _⟩ := success
            simp [Dispatch.Instr.lower, opcode_roundtrip encoded]
      · simp [visit, same] at success

/-- Code generation for a reachable straight-line body without parameters,
locals or nested control frames. A single live value at the end yields
Wasmi's root Return with zero dropped values and one kept value. -/
def compileBody (width : ValType) : Nat → List Instr → Option (List Dispatch.Instr)
  | height, [] => if height = 1 then some [.ret] else none
  | height, input :: rest => do
    let (output, nextHeight) ← visit width height input
    let code ← compileBody width nextHeight rest
    some (output :: code)

theorem compileBody_sound {width : ValType} {height : Nat}
    {body : List Instr} {code : List Dispatch.Instr}
    (compiled : compileBody width height body = some code) :
    code.flatMap (Dispatch.Instr.lower width) = body := by
  induction body generalizing height code with
  | nil =>
    by_cases done : height = 1 <;> simp [compileBody, done] at compiled
    subst code
    rfl
  | cons input rest ih =>
    cases visited : visit width height input with
    | none => simp [compileBody, visited] at compiled
    | some output =>
      obtain ⟨instruction, nextHeight⟩ := output
      cases tail : compileBody width nextHeight rest with
      | none => simp [compileBody, visited, tail] at compiled
      | some instructions =>
        simp [compileBody, visited, tail] at compiled
        subst code
        simp [visit_sound visited, ih tail]

/-- A successful compilation constructs the instruction relation from the
    initial model body. Pointer capacity remains an executor premise. -/
theorem compileBody_related {width : ValType} {code : List Dispatch.Instr}
    {model : VM.State σ} (spare : List (BitVec 64))
    (compiled : compileBody width 0 model.frame.code = some code)
    (stack : model.frame.stack = []) (result : model.frame.result = some width)
    (labels : model.frame.labels = []) (callers : model.callers = []) :
    Related width ⟨code, 0, ⟨[], spare⟩⟩ model :=
  ⟨(compileBody_sound compiled).symm, stack, result, labels, callers⟩

theorem compiled_matches_completed_run {width : ValType}
    {outcome : Dispatch.Observation width} {code : List Dispatch.Instr}
    (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (compiled : compileBody width 0 model.frame.code = some code)
    (stack : model.frame.stack = []) (resultWidth : model.frame.result = some width)
    (labels : model.frame.labels = []) (callers : model.callers = [])
    (execution : VM.NativeTerminates (Dispatch.Advances width) (Dispatch.Finishes width)
      ⟨code, 0, ⟨[], spare⟩⟩ outcome)
    (completed : VM.run m host limits fuel model = (result, final))
    (notLimit : result ≠ .error .outOfFuel) : Observes outcome result final :=
  Dispatch.matches_completed_run m host limits
    (compileBody_related spare compiled stack resultWidth labels callers)
    execution completed notLimit

/-- Check the signed-i32 boundaries, the visitor's operand depth guard,
    and the emitted root return using decoded instructions as inputs. -/
theorem lowering_samples :
    compileBody .i64 0 [.const (.i64 0xffffffff80000000), .const (.i64 0x7fffffff),
      .numeric (.bin .i64 .sub)] =
      some [.immediate32 0x80000000, .immediate32 0x7fffffff, .binary .sub, .ret] ∧
    compileBody .i64 0 [.const (.i64 0x80000000)] = none ∧
    compileBody .i64 0 [.const (.i64 0xffffffff7fffffff)] = none ∧
    compileBody .i32 0 [.numeric (.bin .i32 .sub)] = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end NativeWasmi.Lowering
