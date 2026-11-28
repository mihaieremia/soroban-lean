import NativeDispatchX2.StoreBorrowSource
import SorobanLean.ProofAudit

namespace NativeDispatchX2.StoreBorrow

open StoreBorrowSource (unusedCounter acquiredCounter dropDelta)

structure Cell (Store : Type) where
  borrowCount : Int
  store : Store

abbrev Operation (Store Reply : Type) := Store → Reply × Store

inductive Stage where
  | refill
  | call
  | settle

inductive Rejection (HostError : Type) where
  | borrow (stage : Stage)
  | refill (error : HostError)
  | settle (error : HostError)

/-- A live RefMut retains exclusive access while the operation updates its Store.
The drop restores the borrow counter after the Store write, irrespective of the
operation's result. Contention leaves both the counter and Store intact. -/
def access (operation : Operation Store Reply) (cell : Cell Store) :
    Option Reply × Cell Store :=
  if cell.borrowCount = unusedCounter then
    let held := {cell with borrowCount := acquiredCounter}
    let (reply, store) := operation held.store
    let written := {held with store}
    (some reply, {written with borrowCount := written.borrowCount + dropDelta})
  else
    (none, cell)

theorem access_releases (operation : Operation Store Reply) (cell : Cell Store)
    (idle : cell.borrowCount = 0) :
    let (reply, next) := operation cell.store
    access operation cell = (some reply, ⟨0, next⟩) := by
  cases result : operation cell.store
  simp [access, idle, unusedCounter, acquiredCounter, dropDelta, result]

theorem access_contended (operation : Operation Store Reply) (cell : Cell Store)
    (busy : cell.borrowCount ≠ 0) :
    access operation cell = (none, cell) := by
  simp [access, busy, unusedCounter]

/-- The post-preflight part of metered_func_call up to inspecting the Wasmi
result. `call` returns a pending result including Wasmi traps. A returned trap
still reaches settlement, and a settlement error takes precedence. -/
def run (refill : Operation Store (Except HostError Unit))
    (call : Operation Store CallResult) (settle : Operation Store (Except HostError Unit))
    (cell : Cell Store) : Except (Rejection HostError) CallResult × Cell Store :=
  match access refill cell with
  | (none, next) => (.error (.borrow .refill), next)
  | (some (.error error), next) => (.error (.refill error), next)
  | (some (.ok ()), filled) =>
    match access call filled with
    | (none, next) => (.error (.borrow .call), next)
    | (some pending, called) =>
      match access settle called with
      | (none, next) => (.error (.borrow .settle), next)
      | (some (.error error), next) => (.error (.settle error), next)
      | (some (.ok ()), next) => (.ok pending, next)

theorem busy_refill (refill : Operation Store (Except HostError Unit))
    (call : Operation Store CallResult) (settle : Operation Store (Except HostError Unit))
    (cell : Cell Store) (busy : cell.borrowCount ≠ 0) :
    run refill call settle cell = (.error (.borrow .refill), cell) := by
  rw [run, access_contended refill cell busy]

theorem refill_error_releases (refill : Operation Store (Except HostError Unit))
    (call : Operation Store CallResult) (settle : Operation Store (Except HostError Unit))
    (cell : Cell Store) (error : HostError) (next : Store) (idle : cell.borrowCount = 0)
    (refilled : refill cell.store = (.error error, next)) :
    run refill call settle cell = (.error (.refill error), ⟨0, next⟩) := by
  have receipt := access_releases refill cell idle
  rw [refilled] at receipt
  rw [run, receipt]

/-- Both later borrows succeed once an idle Store proceeds past refill. The
final Store is idle whether settlement returns success or a HostError, and its
payload includes the effects of all three operations. -/
theorem call_settlement_releases (refill : Operation Store (Except HostError Unit))
    (call : Operation Store CallResult) (settle : Operation Store (Except HostError Unit))
    (cell : Cell Store) (fresh : Store) (idle : cell.borrowCount = 0)
    (refilled : refill cell.store = (.ok (), fresh)) :
    let (pending, called) := call fresh
    let (status, next) := settle called
    run refill call settle cell = ((status.mapError Rejection.settle).map (fun () => pending), ⟨0, next⟩) := by
  have refillReceipt := access_releases refill cell idle
  rw [refilled] at refillReceipt
  have callReceipt := access_releases call ⟨0, fresh⟩ rfl
  simp only [run, refillReceipt]
  rcases step : call fresh with ⟨pending, called⟩
  change access call ⟨0, fresh⟩ =
    (let (reply, next) := call fresh; (some reply, ⟨0, next⟩)) at callReceipt
  rw [step] at callReceipt
  simp only [callReceipt]
  have settleReceipt := access_releases settle ⟨0, called⟩ rfl
  change access settle ⟨0, called⟩ =
    (let (reply, next) := settle called; (some reply, ⟨0, next⟩)) at settleReceipt
  rcases done : settle called with ⟨status, next⟩
  rw [done] at settleReceipt
  simp only [settleReceipt]
  cases status <;> rfl

/-- A returned invocation owns no Store borrow. Any borrow that prevented
entry still belongs to the caller that already held it. -/
theorem run_preserves_borrow_counter (refill : Operation Store (Except HostError Unit))
    (call : Operation Store CallResult) (settle : Operation Store (Except HostError Unit))
    (cell : Cell Store) : (run refill call settle cell).2.borrowCount = cell.borrowCount := by
  by_cases idle : cell.borrowCount = 0
  · rcases refilled : refill cell.store with ⟨status, fresh⟩
    cases status with
    | error cause =>
      rw [refill_error_releases refill call settle cell cause fresh idle refilled]
      exact idle.symm
    | ok status =>
      cases status
      have completed := call_settlement_releases refill call settle cell fresh idle refilled
      rcases called : call fresh with ⟨pending, store⟩
      rcases settled : settle store with ⟨status, next⟩
      simp only [called, settled] at completed
      rw [completed]
      exact idle.symm
  · rw [busy_refill refill call settle cell idle]

end NativeDispatchX2.StoreBorrow

#audit_soroban_theorem NativeDispatchX2.StoreBorrow.access_releases
#audit_soroban_theorem NativeDispatchX2.StoreBorrow.access_contended
#audit_soroban_theorem NativeDispatchX2.StoreBorrow.busy_refill
#audit_soroban_theorem NativeDispatchX2.StoreBorrow.refill_error_releases
#audit_soroban_theorem NativeDispatchX2.StoreBorrow.call_settlement_releases
#audit_soroban_theorem NativeDispatchX2.StoreBorrow.run_preserves_borrow_counter
