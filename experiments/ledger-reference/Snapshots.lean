import Prepaid
namespace LedgerSnapshots
open SorobanLean.Host Budget

def snapshot (s : State) (fuel : UInt64) : List Nat :=
  [fuel.toNat, s.cpu.net.toNat, s.memory.net.toNat, s.memory.peak.toNat,
    s.cpu.remaining.toNat, s.memory.remaining.toNat]

def refill (s : State) := s.fuelRemaining (Meter.defaults .WasmInsnExec).1.constant

def debit (s : State) (r : Request) : Option State :=
  match charge s r with
  | (.ok (), next) => some next
  | _ => none

/-- Supplies precede each block. Fuel returns are sampled after the
WasmInsnExec debit, before any subsequent DispatchHostFunction debit. -/
def snapshots (s : State) : List UInt64 → Option (List (List Nat))
  | [] => some []
  | fuel :: rest => do
    if fuel > refill s then none else
    let returned ← debit s (Meter.request Meter.defaults .WasmInsnExec none fuel)
    let more ← if rest.isEmpty then some [] else do
      let dispatched ← debit returned (Meter.request Meter.defaults .DispatchHostFunction)
      snapshots dispatched rest
    some (snapshot s (refill s) :: snapshot returned fuel :: more)

def predicted (cpu net peak : UInt64) : Option (List (List Nat)) := do
  let prepay ← LedgerIntegration.blockCost
  let start : State := ⟨⟨Meter.initial.cpu.limit, cpu, cpu⟩,
    ⟨Meter.initial.memory.limit, net, peak⟩⟩
  snapshots start [UInt64.ofNat prepay, 0, 0]

end LedgerSnapshots
#assert_module_standard_axioms
