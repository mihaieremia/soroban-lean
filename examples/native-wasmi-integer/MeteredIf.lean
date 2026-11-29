import NativeWasmi.Branch
import NativeWasmi.Metered

namespace NativeWasmi.MeteredIf

open Aeneas.Std
open SorobanLean Host Budget Wasm
open NativeWasmiFuel.Code.store (Fuel)
open NativeWasmiFuel.Bridge (budgetCounters fromWord observeFuelCharge)
open NativeWasmi.Dispatch (word32)

def checkedCharge (n : Nat) : Option UInt32 :=
  if n < 2 ^ 32 then some (UInt32.ofNat n) else none

private theorem checkedCharge_exact {n : Nat} {charge : UInt32}
    (encoded : checkedCharge n = some charge) : charge.toNat = n := by
  unfold checkedCharge at encoded
  split at encoded
  next bound =>
    cases Option.some.inj encoded
    exact Nat.mod_eq_of_lt bound
  next => contradiction

structure Program (initial : ConstPool) (result : ValType) (yes no : List Instr) where
  rootFuel : UInt32
  thenBlock : Metered.Block initial result yes
  elseBlock : Metered.Block thenBlock.body.pool result no

/-- One final value-producing if/else after a constant i32 condition.
The then-to-end Br is charged in the parent, because visit_else pops
the if frame before it increments the parent ConsumeFuel instruction. -/
def lower (initial : ConstPool) (result : ValType) (base : UInt64) (yes no : List Instr) :
    Option (Program initial result yes no) := do
  let root ← checkedCharge (5 * base.toNat)
  let yesCode ← Mixed.compile result [] initial yes
  let noCode ← Mixed.compile result [] yesCode.pool no
  let y ← checkedCharge ((yesCode.body.wasm.length + 1) * base.toNat)
  let n ← checkedCharge ((noCode.body.wasm.length + 1) * base.toNat)
  some ⟨root, ⟨yesCode, y⟩, ⟨noCode, n⟩⟩

theorem lower_charges {initial : ConstPool} {result : ValType} {base : UInt64}
    {yes no : List Instr} {program : Program initial result yes no}
    (lowered : lower initial result base yes no = some program) :
    program.rootFuel.toNat = 5 * base.toNat ∧
      program.thenBlock.fuel.toNat = (yes.length + 1) * base.toNat ∧
      program.elseBlock.fuel.toNat = (no.length + 1) * base.toNat := by
  unfold lower at lowered
  cases hroot : checkedCharge (5 * base.toNat) with
  | none => simp [hroot] at lowered
  | some root =>
    cases hyes : Mixed.compile result [] initial yes with
    | none => simp [hroot, hyes] at lowered
    | some y =>
      cases hno : Mixed.compile result [] y.pool no with
      | none => simp [hroot, hyes, hno] at lowered
      | some n =>
        cases hyfuel : checkedCharge ((y.body.wasm.length + 1) * base.toNat) with
        | none => simp [hroot, hyes, hno, hyfuel] at lowered
        | some yFuel =>
          cases hnfuel : checkedCharge ((n.body.wasm.length + 1) * base.toNat) with
          | none => simp [hroot, hyes, hno, hyfuel, hnfuel] at lowered
          | some nFuel =>
            simp only [hroot, hyes, hno, hyfuel, hnfuel, Bind.bind, Option.bind,
              Option.some.injEq] at lowered
            cases lowered
            exact ⟨checkedCharge_exact hroot,
              by simpa only [y.lowered] using checkedCharge_exact hyfuel,
              by simpa only [n.lowered] using checkedCharge_exact hnfuel⟩

/-- BrIfEqz reads the full zero-extended word, pops the condition, and
selects the fall-through fuel prefix or the resolved else fuel prefix. -/
def selectArm (stack : Dispatch.Stack) (pc : Nat) (offset : BitVec 32) :
    Option (Nat × Dispatch.Stack) := do
  let (condition, popped) ← stack.pop
  if condition = 0 then some (((pc : Int) + offset.toInt).toNat, popped)
  else some (pc + 1, popped)

theorem branch_selects_prefix (condition : BitVec 32) (values spare : List (BitVec 64))
    (pc target offset : BitVec 32) (encoded : Branch.offsetFrom pc target = some offset) :
    selectArm ⟨word32 condition :: values, spare⟩ pc.toNat offset =
      some (if condition = 0 then target.toNat else pc.toNat + 1,
        ⟨values, word32 condition :: spare⟩) := by
  have targetEq := Branch.offset_destination pc target offset encoded
  simp only [selectArm, Dispatch.Stack.pop, Bind.bind, Option.bind]
  by_cases zero : condition = 0
  · have nativeZero := (Branch.word32_zero condition).2 zero
    rw [ite_eq_left nativeZero, ite_eq_left zero, targetEq]
    simp
  · have nonzero : word32 condition ≠ 0 := fun h => zero ((Branch.word32_zero condition).1 h)
    rw [ite_eq_right nonzero, ite_eq_right zero]

/-- The Then gate is word 3. The Else gate follows the Then body and
its closing Br. Offsets use the current branch word as their base. -/
def elseGate (thenSize : Nat) : Nat := thenSize + 5
def endWord (thenSize elseSize : Nat) : Nat := thenSize + elseSize + 6

theorem conditional_addresses (condition : BitVec 32) (spare : List (BitVec 64))
    (thenSize : Nat) (pc target offset : BitVec 32) (source : pc.toNat = 2)
    (dest : target.toNat = elseGate thenSize) (encoded : Branch.offsetFrom pc target = some offset) :
    selectArm ⟨[word32 condition], spare⟩ 2 offset =
      some (if condition = 0 then elseGate thenSize else 3, ⟨[], word32 condition :: spare⟩) := by
  simpa only [source, dest] using branch_selects_prefix condition [] spare pc target offset encoded

theorem closing_branch_address (thenSize elseSize : Nat) (pc target offset : BitVec 32)
    (source : pc.toNat = thenSize + 4) (dest : target.toNat = endWord thenSize elseSize)
    (encoded : Branch.offsetFrom pc target = some offset) :
    (((thenSize + 4 : Nat) : Int) + offset.toInt).toNat = endWord thenSize elseSize := by
  have exactOffset := Branch.offset_destination pc target offset encoded
  rw [source, dest] at exactOffset
  rw [exactOffset]
  simp

def invoke {initial : ConstPool} {result : ValType} {yes no : List Instr}
    (program : Program initial result yes no) (condition : BitVec 32)
    (spare : List (BitVec 64)) (counter : Fuel) : Result (Option (VM.Result × VmFuel)) := do
  let (status, afterRoot) ← Fuel.consume_fuel counter (fromWord (Metered.delta program.rootFuel))
  match status with
  | .Err _ => .ok (some (.error .outOfFuel, budgetCounters afterRoot))
  | .Ok _ =>
    let finalPool := program.elseBlock.body.pool
    if word32 condition = 0 then Metered.invoke program.elseBlock finalPool spare afterRoot
    else Metered.invoke program.thenBlock finalPool spare afterRoot

/-- Root fuel is charged before the condition is produced. The chosen
arm is charged against the same counter, and the other arm is skipped. -/
theorem invoke_projects {initial : ConstPool} {result : ValType} {yes no : List Instr}
    (program : Program initial result yes no) (condition : BitVec 32)
    (spare : List (BitVec 64)) (counter : Fuel) :
    invoke program condition spare counter =
      .ok (match consumeWasmiFuel (budgetCounters counter) (Metered.delta program.rootFuel) with
      | (.error (), afterRoot) => some (.error .outOfFuel, afterRoot)
      | (.ok (), afterRoot) =>
        let finalPool := program.elseBlock.body.pool
        let cost := if condition = 0 then program.elseBlock.fuel else program.thenBlock.fuel
        match consumeWasmiFuel afterRoot (Metered.delta cost) with
        | (.error (), afterArm) => some (.error .outOfFuel, afterArm)
        | (.ok (), afterArm) =>
          let body := if condition = 0
            then program.elseBlock.body.body.run finalPool .nil spare
            else program.thenBlock.body.body.run finalPool .nil spare
          body.map (fun reply => (Mixed.observe reply, afterArm))) := by
  let delta := fromWord (Metered.delta program.rootFuel)
  have projection := NativeWasmiFuel.Bridge.consume_fuel_projects counter delta
  change observeFuelCharge counter delta =
    .ok (consumeWasmiFuel (budgetCounters counter) (Metered.delta program.rootFuel)) at projection
  unfold observeFuelCharge at projection
  change Aeneas.Std.bind (Fuel.consume_fuel counter delta) _ = _ at projection
  have checked := NativeWasmiFuel.Bridge.consume_fuel_matches counter delta
  by_cases fits : delta.val ≤ counter.remaining.val
  · have admits : ∃ after, Fuel.consume_fuel counter delta = .ok (.Ok after.remaining, after) := by
      rw [checked, ite_eq_left fits]
      let remaining := fromWord (UInt64.ofBitVec counter.remaining.bv - UInt64.ofBitVec delta.bv)
      exact ⟨{ counter with remaining }, rfl⟩
    obtain ⟨after, charged⟩ := admits
    rw [charged, bind_ok] at projection
    rw [← Result.ok_injective projection]
    unfold invoke
    rw [show Fuel.consume_fuel counter (fromWord (Metered.delta program.rootFuel)) = _ from charged, bind_ok]
    by_cases zero : condition = 0
    · simp only [ite_eq_left zero, ite_eq_left ((Branch.word32_zero condition).2 zero)]
      exact Metered.invoke_projects program.elseBlock _ spare after
    · have different : word32 condition ≠ 0 := fun h => zero ((Branch.word32_zero condition).1 h)
      simp only [ite_eq_right zero, ite_eq_right different]
      exact Metered.invoke_projects program.thenBlock _ spare after
  · have rejected : Fuel.consume_fuel counter delta = .ok (.Err .OutOfFuel, counter) := by
      rw [checked, ite_eq_right fits]
    rw [rejected, bind_ok] at projection
    rw [← Result.ok_injective projection]
    simp only [invoke, show Fuel.consume_fuel counter (fromWord (Metered.delta program.rootFuel)) = _ from rejected, bind_ok]
    rfl

private def atFrame (state : VM.State σ) (code : List Instr) (stack : List Value) : VM.State σ :=
  { state with frame := { state.frame with code, stack } }

private theorem resolvesAfter (body : Mixed.Body inputs result) {pool final : ConstPool}
    (preserves : pool.Extends final) (resolved : body.Resolves pool) : body.Resolves final := by
  induction body with
  | ret => trivial
  | next op tail ih =>
    refine ⟨?_, ih resolved.2⟩
    cases op <;> first | exact preserves resolved.1 | trivial

/-- The same integer visitor proof applies with the if label still on
the VM frame. A successful arm stops before unwinding that label. -/
theorem arm_matches_vm (m : Module) (vmHost : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (body : Mixed.Body inputs result) (pool : ConstPool)
    (stack : Mixed.Stack inputs) (spare : List (BitVec 64))
    (resolved : body.Resolves pool) {reply : Except Integer.Trap Value}
    (executed : body.run pool stack spare = some reply) :
    match reply with
    | .ok value => value.type = result ∧
      VM.Advances (VM.step m vmHost limits)
        (atFrame state body.wasm stack.values) (atFrame state [] [value])
    | .error trap => ∃ steps final, VM.Terminates (VM.step m vmHost limits)
        (atFrame state body.wasm stack.values) steps (.error (.integer trap)) final := by
  induction body generalizing spare reply with
  | ret =>
    cases stack with
    | push word tail =>
      cases tail
      simp [Mixed.Body.run] at executed
      subst reply
      exact ⟨by simp [Dispatch.decodeValue, Operands.pack_type], .refl⟩
  | next op rest ih =>
    cases evaluated : op.run pool stack spare with
    | none => simp [Mixed.Body.run, evaluated] at executed
    | some status =>
      cases status with
      | error trap =>
        simp [Mixed.Body.run, evaluated] at executed
        subst reply
        refine ⟨1, atFrame state (op.wasm :: rest.wasm) stack.values, .done ?_⟩
        exact Mixed.Operation.run_sound m vmHost limits state op pool stack spare rest.wasm resolved.1 evaluated
      | ok args =>
        obtain ⟨updated, backing⟩ := args
        have tailRun : rest.run pool updated backing = some reply := by
          simpa [Mixed.Body.run, evaluated] using executed
        have stepped : VM.step m vmHost limits (atFrame state (op.wasm :: rest.wasm) stack.values) =
            .next (atFrame state rest.wasm updated.values) :=
          Mixed.Operation.run_sound m vmHost limits state op pool stack spare rest.wasm resolved.1 evaluated
        have tail := ih updated backing resolved.2 tailRun
        cases reply with
        | ok value => exact ⟨tail.1, .next stepped tail.2⟩
        | error trap =>
          obtain ⟨steps, final, ran⟩ := tail
          exact ⟨steps + 1, final, .next stepped ran⟩

private theorem finishArm (m : Module) (vmHost : VM.Host σ) (limits : VM.LimitsConfig)
    (root : VM.State σ) (result : ValType) (value : Value)
    (resultType : root.frame.result = some result) (valueType : value.type = result)
    (callers : root.callers = []) :
    let label : VM.Label := ⟨.block, some result, [], []⟩
    let armEnd := { root with frame := { root.frame with labels := [label], code := [], stack := [value] } }
    ∃ final, VM.Terminates (VM.step m vmHost limits) armEnd 2 (.ok (some value)) final := by
  let label : VM.Label := ⟨.block, some result, [], []⟩
  let rootEnd : VM.State σ := { root with frame := { root.frame with labels := [], code := [], stack := [value] } }
  let armEnd := { rootEnd with frame := { rootEnd.frame with labels := [label] } }
  change ∃ final, VM.Terminates (VM.step m vmHost limits) armEnd 2 (.ok (some value)) final
  have leave : VM.step m vmHost limits armEnd = .next rootEnd := by
    simpa [armEnd, rootEnd, label, valueType] using
      VM.end_label_step m vmHost limits armEnd label [] rfl
  have finished : VM.step m vmHost limits rootEnd = .done (.ok (some value)) rootEnd := by
    simpa [rootEnd, callers, resultType, valueType] using
      VM.end_function_step m vmHost limits rootEnd rfl
  exact ⟨rootEnd, .next leave (.done finished)⟩

/-- Once both gates admit, the selected native integer execution
corresponds to the whole Lean function, including if entry, label
unwinding and root return. Native and Lean report the same integer trap. -/
theorem admitted_matches_vm (m : Module) (vmHost : VM.Host σ) (limits : VM.LimitsConfig)
    (initialState : VM.State σ) (result : ValType) (condition : BitVec 32)
    {initial : ConstPool} {yes no : List Instr} (program : Program initial result yes no)
    (spare : List (BitVec 64)) (counter : Fuel) (afterRoot afterArm : VmFuel) (reply : VM.Result)
    (labels : initialState.frame.labels = [])
    (callers : initialState.callers = []) (resultType : initialState.frame.result = some result)
    (rootAdmission : consumeWasmiFuel (budgetCounters counter) (Metered.delta program.rootFuel) =
      (.ok (), afterRoot))
    (armAdmission : consumeWasmiFuel afterRoot
      (Metered.delta (if condition = 0 then program.elseBlock.fuel else program.thenBlock.fuel)) =
      (.ok (), afterArm))
    (executed : invoke program condition spare counter = .ok (some (reply, afterArm))) :
    let start := atFrame initialState [.const (.i32 condition), .ite (some result) yes no] []
    ∃ steps final, VM.Terminates (VM.step m vmHost limits) start steps reply final := by
  have observed := invoke_projects program condition spare counter
  rw [executed, rootAdmission] at observed
  change Result.ok (some (reply, afterArm)) = Result.ok (match
      consumeWasmiFuel afterRoot (Metered.delta (if condition = 0 then program.elseBlock.fuel else program.thenBlock.fuel)) with
    | (.error (), next) => some (.error .outOfFuel, next)
    | (.ok (), next) =>
      (if condition = 0 then program.elseBlock.body.body.run program.elseBlock.body.pool .nil spare
       else program.thenBlock.body.body.run program.elseBlock.body.pool .nil spare).map
        (fun value => (Mixed.observe value, next))) at observed
  rw [armAdmission] at observed
  let label : VM.Label := ⟨.block, some result, [], []⟩
  let arms := { initialState with frame := { initialState.frame with labels := [label] } }
  let start := atFrame initialState [.const (.i32 condition), .ite (some result) yes no] []
  let tested := atFrame initialState [.ite (some result) yes no] [.i32 condition]
  let choice := if condition = 0 then no else yes
  have pushed : VM.step m vmHost limits start = .next tested := rfl
  have entered : VM.step m vmHost limits tested = .next (atFrame arms choice []) := by
    simpa [tested, atFrame, arms, choice, label, labels] using
      VM.if_step m vmHost limits (atFrame initialState [] [.i32 condition]) (some result) yes no []
  have finish {branch : List Instr} (built : Mixed.Body [] result)
      (lowered : built.wasm = branch) (selected : choice = branch) (resolved : built.Resolves program.elseBlock.body.pool)
      (seen : some (reply, afterArm) = (built.run program.elseBlock.body.pool .nil spare).map
        (fun value => (Mixed.observe value, afterArm))) :
      ∃ steps final, VM.Terminates (VM.step m vmHost limits) start steps reply final := by
    cases ran : built.run program.elseBlock.body.pool .nil spare with
    | none => simp [ran] at seen
    | some value =>
      have payload : reply = Mixed.observe value := by simpa [ran] using congrArg (Option.map Prod.fst) seen
      have branchRun := arm_matches_vm m vmHost limits arms built program.elseBlock.body.pool .nil spare resolved ran
      have recurse : ∃ steps final,
          VM.Terminates (VM.step m vmHost limits) (atFrame arms choice []) steps (Mixed.observe value) final := by
        rw [selected, ← lowered]
        cases value with
        | error trap =>
          exact branchRun
        | ok value =>
          obtain ⟨final, returned⟩ := finishArm m vmHost limits initialState result value resultType
            branchRun.1 callers
          obtain ⟨steps, completed⟩ := branchRun.2.thenTerminates returned
          exact ⟨steps, final, completed⟩
      obtain ⟨steps, final, terminated⟩ := recurse
      rw [← payload] at terminated
      exact ⟨steps + 1 + 1, final, .next pushed (.next entered terminated)⟩
  by_cases zero : condition = 0
  · exact finish program.elseBlock.body.body program.elseBlock.body.lowered (ite_eq_left zero)
      program.elseBlock.body.resolved (by simpa only [ite_eq_left zero] using Result.ok_injective observed)
  · exact finish program.thenBlock.body.body program.thenBlock.body.lowered (ite_eq_right zero)
      (resolvesAfter _ program.elseBlock.body.preserves program.thenBlock.body.resolved)
      (by simpa only [ite_eq_right zero] using Result.ok_injective observed)

end NativeWasmi.MeteredIf

#audit_soroban_theorem NativeWasmi.MeteredIf.lower_charges
#audit_soroban_theorem NativeWasmi.MeteredIf.branch_selects_prefix
#audit_soroban_theorem NativeWasmi.MeteredIf.conditional_addresses
#audit_soroban_theorem NativeWasmi.MeteredIf.closing_branch_address
#audit_soroban_theorem NativeWasmi.MeteredIf.invoke_projects
#audit_soroban_theorem NativeWasmi.MeteredIf.arm_matches_vm
#audit_soroban_theorem NativeWasmi.MeteredIf.admitted_matches_vm
