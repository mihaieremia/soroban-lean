import Dimension

/-! Composition in the order of BudgetImpl::charge in host 30.0.1.
The tracker and mutable borrow are assumed available. The caller supplies
the tracker's expected input shape. The model omits reporting counters. -/
namespace ChargeTrace
open Aeneas Aeneas.Std Result srbl_host30 HostCostProof HostBudgetProof
open SorobanLean.Host.Budget dimension stellar_xdr.generated.contract_cost_type

abbrev Pair := BudgetDimension × BudgetDimension
abbrev Status := Except SorobanLean.Host.HostError Unit

structure Instruction where
  ty : ContractCostType
  iterations : Std.U64
  input : Option Std.U64
  expects : Bool

def view (p : Pair) : State := ⟨project p.1, project p.2⟩

def request (p : Pair) (r : Instruction) : Request :=
  let c := component (p.1.cost_models.to_slice.val[(index r.ty).val]'(by
    have length : p.1.cost_models.to_slice.val.length = 95 := by simp
    rw [length]; exact index_lt _))
  let m := component (p.2.cost_models.to_slice.val[(index r.ty).val]'(by
    have length : p.2.cost_models.to_slice.val.length = 95 := by simp
    rw [length]; exact index_lt _))
  ⟨c, m, r.expects, host r.iterations, r.input.map host⟩

def step (p : Pair) (r : Instruction) : Result (Status × Pair)  :=
  if r.input.isSome ≠ r.expects then ok (.error (.hostError 7 7), p)
  else do
    let first ← debit p.1 r.ty r.iterations r.input true false
    let cpu := first.2
    match first.1 with
    | .Err _ => ok (.error .unsupportedValue, cpu, p.2)
    | .Ok _ =>
      let limit ← srbl_host30.check cpu false
      match limit with
      | .Err e => ok (.error (.hostError (UInt32.ofNat e.1) (UInt32.ofNat e.2)), cpu, p.2)
      | .Ok _ =>
        let second ← debit p.2 r.ty r.iterations r.input false false
        let mem := second.2
        match second.1 with
        | .Err _ => ok (.error .unsupportedValue, cpu, mem)
        | .Ok _ =>
          let limit ← srbl_host30.check mem false
          match limit with
          | .Err e => ok (.error (.hostError (UInt32.ofNat e.1) (UInt32.ofNat e.2)), cpu, mem)
          | .Ok _ => ok (.ok (), cpu, mem)

theorem one (p : Pair) (r : Instruction) :
    ∃ status next, step p r = ok (status, next) ∧
      charge (view p) (request p r) = (status, view next) ∧
      ∀ x, request next x = request p x := by
  obtain ⟨a, ha, ca⟩ := debit_refines p.1 r.ty r.iterations r.input true
  obtain ⟨b, hb, cb⟩ := debit_refines p.2 r.ty r.iterations r.input false
  have req : request p r = ⟨component a, component b, r.expects, host r.iterations,
      r.input.map host⟩ := by
    unfold request
    rw [(List.getElem?_eq_some_iff.mp ha).choose_spec, (List.getElem?_eq_some_iff.mp hb).choose_spec]
  rw [req]
  by_cases shape : r.input.isSome ≠ r.expects
  · simp only [step, SorobanLean.Host.Budget.charge, Option.isSome_map, ite_eq_left shape]
    exact ⟨_,_,rfl,rfl,fun _ => rfl⟩
  let cpu := (project p.1).add ((component a).evaluate (host r.iterations) (r.input.map host))
  let mem := (project p.2).add ((component b).evaluate (host r.iterations) (r.input.map host))
  by_cases hc : cpu.net > (project p.1).limit <;>
    by_cases hm : mem.net > (project p.2).limit <;>
    simp only [step, ca, cb, bind_ok, check_refines, SorobanLean.Host.Budget.charge,
      Option.isSome_map, shape, ↓reduceIte, Request.cpuAfter, Request.memoryAfter, view] <;>
    simp only [cpu, mem, project, Dimension.add, host, scalar] at hc hm ⊢ <;>
    simp only [hc, hm, ↓reduceIte] <;> exact ⟨_,_,rfl,rfl,fun _ => rfl⟩

def series (p : Pair) : List Instruction → Result (Status × Pair)
  | [] => ok (.ok (), p)
  | r :: rs => do
    let response ← step p r
    match response.1 with
    | .error _ => ok response
    | .ok _ => series response.2 rs

/-- All ordinary charge sequences, including a failure at any prefix.
Both the CPU and memory counts and their peaks survive the first error. -/
theorem many (p : Pair) (rs : List Instruction) :
    ∃ status next, series p rs = ok (status, next) ∧
      SorobanLean.Host.Budget.run (view p) (rs.map (request p)) = (status, view next) := by
  induction rs generalizing p with
  | nil => exact ⟨.ok (), p, rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨response, mid, step_ok, debit_ok, same⟩ := one p r
    rw [series, step_ok, List.map_cons, SorobanLean.Host.Budget.run, debit_ok]
    cases response with
    | error err => exact ⟨.error err, mid, by simp only [bind_ok], rfl⟩
    | ok u =>
      cases u
      obtain ⟨result, final, success, eq⟩ := ih mid
      rw [funext same] at eq
      exact ⟨result, final, by simp only [bind_ok, success], eq⟩

end ChargeTrace
#assert_module_standard_axioms
#emit_soroban_theorem_type ChargeTrace.one
#emit_soroban_theorem_type ChargeTrace.many
