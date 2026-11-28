import NativeWasmi.Mixed
import NativeWasmiFuel.Bridge
import SorobanLean.ProofAudit

namespace NativeWasmi.Metered

open Aeneas.Std
open SorobanLean Host Budget Wasm
open NativeWasmiFuel.Code.store (Fuel)
open NativeWasmiFuel.Bridge (budgetCounters fromWord observeFuelCharge)

/-- The root ConsumeFuel word is a u32, although individual instruction
costs are u64. Any addition exceeding the u32 bound prevents lowering. -/
def bump (spent base : Nat) : Option Nat :=
  if spent + base < 2 ^ 32 then some (spent + base) else none

/-- Each reachable instruction in this lowering costs one base unit.
The modeled root has no parameters, locals, or discarded return slots. -/
def bodyCharge : Mixed.Body types result → Nat → Nat → Option Nat
  | .ret, base, spent => bump spent base
  | .next _ tail, base, spent => do
      let next ← bump spent base
      bodyCharge tail base next

theorem bodyCharge_exact (body : Mixed.Body types result) (base spent : Nat) :
    bodyCharge body base spent =
      let charge := spent + (body.wasm.length + 1) * base
      if charge < 2 ^ 32 then some charge else none := by
  induction body generalizing spent with
  | ret => simp [bodyCharge, bump, Mixed.Body.wasm]
  | next op tail ih =>
    change (bump spent base >>= bodyCharge tail base) =
      if spent + (tail.wasm.length + 1 + 1) * base < 2 ^ 32 then
        some (spent + (tail.wasm.length + 1 + 1) * base) else none
    have total : spent + (tail.wasm.length + 1 + 1) * base =
        spent + base + (tail.wasm.length + 1) * base := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [total]
    by_cases fits : spent + base < 2 ^ 32
    · simp only [bump, ite_eq_left fits]
      exact ih (spent + base)
    · have tooLarge : ¬ spent + base + (tail.wasm.length + 1) * base < 2 ^ 32 := by omega
      simp only [bump, ite_eq_right fits, ite_eq_right tooLarge]
      rfl

def charge (body : Mixed.Body types result) (base : UInt64) : Option Nat := do
  let initial ← bump 0 base.toNat
  bodyCharge body base.toNat initial

/-- The prefix, every visitor and the implicit root return contribute
once. The entire charge is decided before any integer visitor runs. -/
theorem charge_exact (body : Mixed.Body types result) (base : UInt64) :
    charge body base =
      let total := (body.wasm.length + 2) * base.toNat
      if total < 2 ^ 32 then some total else none := by
  unfold charge bump
  simp only [Nat.zero_add]
  rw [show (body.wasm.length + 2) * base.toNat =
    base.toNat + (body.wasm.length + 1) * base.toNat from by
      rw [show body.wasm.length + 2 = body.wasm.length + 1 + 1 by omega,
        Nat.add_mul, Nat.one_mul, Nat.add_comm]]
  by_cases fits : base.toNat < 2 ^ 32
  · rw [ite_eq_left fits]
    exact bodyCharge_exact body base.toNat base.toNat
  · have tooLarge : ¬ base.toNat + (body.wasm.length + 1) * base.toNat < 2 ^ 32 := by omega
    simp only [ite_eq_right fits, ite_eq_right tooLarge]
    rfl

structure Block (initial : NativeWasmi.ConstPool) (result : ValType) (code : List Instr) where
  body : Mixed.Compiled initial [] result code
  fuel : UInt32

def compile (result : ValType) (initial : NativeWasmi.ConstPool) (base : UInt64)
    (code : List Instr) : Option (Block initial result code) := do
  let body ← Mixed.compile result [] initial code
  let cost ← charge body.body base
  some ⟨body, UInt32.ofNat cost⟩

theorem compile_charge {result : ValType} {initial : NativeWasmi.ConstPool}
    {code : List Instr} {base : UInt64} {block : Block initial result code}
    (compiled : compile result initial base code = some block) :
    block.fuel.toNat = (code.length + 2) * base.toNat := by
  cases h : Mixed.compile result [] initial code with
  | none => simp [compile, h] at compiled
  | some built =>
    have plans := charge_exact built.body base
    dsimp only at plans
    rw [built.lowered] at plans
    simp only [compile, h, Bind.bind, Option.bind, plans] at compiled
    by_cases fits : (code.length + 2) * base.toNat < 2 ^ 32
    · simp only [ite_eq_left fits, Option.some.injEq] at compiled
      cases compiled
      exact Nat.mod_eq_of_lt fits
    · simp only [ite_eq_right fits, reduceCtorEq] at compiled

def delta (charge : UInt32) : UInt64 :=
  UInt64.ofNat charge.toNat

/-- Execute the extracted Wasmi Fuel::consume_fuel and only then run the
previously checked integer body. VM step bounds are independent of fuel. -/
def invoke {initial : NativeWasmi.ConstPool} {result : ValType} {code : List Instr}
    (block : Block initial result code) (pool : NativeWasmi.ConstPool)
    (spare : List (BitVec 64)) (counter : Fuel) : Result (Option (VM.Result × VmFuel)) := do
  let (admission, next) ← Fuel.consume_fuel counter (fromWord (delta block.fuel))
  let observed := budgetCounters next
  match admission with
  | .Err _ => .ok (some (.error .outOfFuel, observed))
  | .Ok _ => .ok ((block.body.body.run pool .nil spare).map (fun reply => (Mixed.observe reply, observed)))

theorem invoke_projects {initial : NativeWasmi.ConstPool} {result : ValType} {code : List Instr}
    (block : Block initial result code) (pool : NativeWasmi.ConstPool)
    (spare : List (BitVec 64)) (counter : Fuel) :
    invoke block pool spare counter =
      .ok (match consumeWasmiFuel (budgetCounters counter) (delta block.fuel) with
      | (.error (), next) => some (.error .outOfFuel, next)
      | (.ok (), next) =>
        (block.body.body.run pool .nil spare).map (fun reply => (Mixed.observe reply, next))) := by
  let amount := fromWord (delta block.fuel)
  have projection := NativeWasmiFuel.Bridge.consume_fuel_projects counter amount
  change observeFuelCharge counter amount = .ok (consumeWasmiFuel (budgetCounters counter) (delta block.fuel)) at projection
  unfold observeFuelCharge at projection
  change Aeneas.Std.bind (Fuel.consume_fuel counter amount) _ = _ at projection
  have checked := NativeWasmiFuel.Bridge.consume_fuel_matches counter amount
  by_cases enough : amount.val ≤ counter.remaining.val
  · have succeeds : ∃ next, Fuel.consume_fuel counter amount = .ok (.Ok next.remaining, next) := by
      rw [checked, ite_eq_left enough]
      let remaining := fromWord
        (UInt64.ofBitVec counter.remaining.bv - UInt64.ofBitVec amount.bv)
      exact ⟨{ counter with remaining }, rfl⟩
    obtain ⟨next, admitted⟩ := succeeds
    rw [admitted, bind_ok] at projection
    rw [← Result.ok_injective projection]
    simp [invoke, show Fuel.consume_fuel counter (fromWord (delta block.fuel)) = _ from admitted, bind_ok]
  · have rejected : Fuel.consume_fuel counter amount = .ok (.Err .OutOfFuel, counter) := by
      rw [checked, ite_eq_right enough]
    rw [rejected, bind_ok] at projection
    rw [← Result.ok_injective projection]
    simp [invoke, show Fuel.consume_fuel counter (fromWord (delta block.fuel)) = _ from rejected, bind_ok]

def runModel (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (steps : Nat) (state : VM.State σ) (fuel : VmFuel) (amount : UInt64) :
    VM.Result × VM.State σ × VmFuel :=
  let (admission, next) := consumeWasmiFuel fuel amount
  match admission with
  | .error () => (.error .outOfFuel, state, next)
  | .ok () =>
    let (reply, final) := VM.run m host limits steps state
    (reply, final, next)

/-- An observed metered run of this lowered body has the same return or
trap as Lean, and the exact projected Wasmi fuel delta. Rejection uses no
Lean instruction and returns the original state. -/
theorem metered_matches_vm (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (result : ValType) (steps : Nat) {initial : NativeWasmi.ConstPool}
    (block : Block initial result state.frame.code) (pool : NativeWasmi.ConstPool)
    (spare : List (BitVec 64)) (counter : Fuel) (reply : VM.Result) (next : VmFuel)
    (preserves : block.body.pool.Extends pool) (bound : state.frame.code.length + 1 ≤ steps)
    (empty : state.frame.stack = []) (resultType : state.frame.result = some result)
    (labels : state.frame.labels = []) (callers : state.callers = [])
    (executed : invoke block pool spare counter = .ok (some (reply, next))) :
    ∃ final, runModel m host limits steps state (budgetCounters counter) (delta block.fuel) =
      (reply, final, next) := by
  let amount := delta block.fuel
  have projected : invoke block pool spare counter = Result.ok
      (match consumeWasmiFuel (budgetCounters counter) amount with
      | (.error (), fuel) => some (.error .outOfFuel, fuel)
      | (.ok (), fuel) =>
        (block.body.body.run pool .nil spare).map (fun answer => (Mixed.observe answer, fuel))) :=
    invoke_projects block pool spare counter
  rw [executed] at projected
  cases metered : consumeWasmiFuel (budgetCounters counter) amount with
  | mk admission meteredFuel =>
    rw [metered] at projected
    cases admission with
    | error error =>
      cases error
      have receipt : (reply, next) = (.error .outOfFuel, meteredFuel) :=
        Option.some.inj (Result.ok_injective projected)
      refine ⟨state, ?_⟩
      unfold runModel
      rw [show consumeWasmiFuel (budgetCounters counter) (delta block.fuel) = _ from metered]
      obtain ⟨resultEq, fuelEq⟩ := Prod.mk.inj receipt
      rw [resultEq, fuelEq]
    | ok admitted =>
      cases admitted
      cases body : block.body.body.run pool .nil spare with
      | none => simp [body] at projected
      | some outcome =>
        have receipt : (reply, next) = (Mixed.observe outcome, meteredFuel) :=
          Option.some.inj (by simpa [body] using Result.ok_injective projected)
        obtain ⟨final, run⟩ := Mixed.compiled_matches_run m host limits state result block.body spare
          preserves bound empty resultType labels callers body
        refine ⟨final, ?_⟩
        unfold runModel
        rw [show consumeWasmiFuel (budgetCounters counter) (delta block.fuel) = _ from metered]
        change (let (answer, last) := VM.run m host limits steps state; (answer, last, meteredFuel)) = _
        obtain ⟨resultEq, fuelEq⟩ := Prod.mk.inj receipt
        rw [run, resultEq, fuelEq]

/-- A successful metered lowering certifies both the encoded block
charge and the result of a related native execution. -/
theorem compiled_matches_vm (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (result : ValType) (steps : Nat) (base : UInt64)
    {initial : NativeWasmi.ConstPool} (block : Block initial result state.frame.code)
    (pool : NativeWasmi.ConstPool) (spare : List (BitVec 64)) (counter : Fuel)
    (reply : VM.Result) (next : VmFuel)
    (compiled : compile result initial base state.frame.code = some block)
    (preserves : block.body.pool.Extends pool) (bound : state.frame.code.length + 1 ≤ steps)
    (empty : state.frame.stack = []) (resultType : state.frame.result = some result)
    (labels : state.frame.labels = []) (callers : state.callers = [])
    (executed : invoke block pool spare counter = .ok (some (reply, next))) :
    block.fuel.toNat = (state.frame.code.length + 2) * base.toNat ∧
      ∃ final, runModel m host limits steps state (budgetCounters counter) (delta block.fuel) =
        (reply, final, next) :=
  ⟨compile_charge compiled,
    metered_matches_vm m host limits state result steps block pool spare counter reply next
      preserves bound empty resultType labels callers executed⟩

end NativeWasmi.Metered

#audit_soroban_theorem NativeWasmi.Metered.bodyCharge_exact
#audit_soroban_theorem NativeWasmi.Metered.charge_exact
#audit_soroban_theorem NativeWasmi.Metered.compile_charge
#audit_soroban_theorem NativeWasmi.Metered.invoke_projects
#audit_soroban_theorem NativeWasmi.Metered.metered_matches_vm
#audit_soroban_theorem NativeWasmi.Metered.compiled_matches_vm
