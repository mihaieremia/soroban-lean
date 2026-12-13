import Callback
import SorobanLean.ProofAudit

namespace DispatchOrder
open Callback Callback.Phase

theorem registration :
    Callback.registration =
      ("x", "3", 0, "soroban_env_host::vm::dispatch::get_ledger_sequence") := by rfl

/-- Syntactic paths include both sides of branches, even infeasible ones.
A trace hook can abort before the first refund or before augmentation. -/
def tail : List Phase → Bool
  | [check_env_arg] | [check_env_arg, marshal_relative_from_self]
  | [check_env_arg, marshal_relative_from_self, try_mut]
  | [check_env_arg, marshal_relative_from_self, try_mut, add_fuel_to_vm]
  | [error, try_mut] | [error, try_mut, add_fuel_to_vm] => true
  | _ => false

def bodyReturn : List Phase → Bool
  | [trace_env_ret] => true
  | trace_env_ret :: augment_err_result :: xs
  | augment_err_result :: xs => tail xs
  | _ => false

def entered : List Phase → Bool
  | [return_fuel_to_host] | [return_fuel_to_host, charge_budget] => true
  | return_fuel_to_host :: charge_budget :: get_ledger_sequence :: tracing_enabled :: xs =>
    bodyReturn xs
  | _ => false

def ordered : List Phase → Bool
  | [data, clone, tracing_enabled, trace_env_call] => true
  | data :: clone :: tracing_enabled :: trace_env_call :: xs => entered xs
  | data :: clone :: tracing_enabled :: xs => entered xs
  | _ => false

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem order : ∀ path ∈ Callback.paths, ordered path = true := by
  apply List.all_eq_true.mp
  rfl

end DispatchOrder
#assert_module_standard_axioms
#emit_soroban_theorem_type DispatchOrder.registration
#emit_soroban_theorem_type DispatchOrder.order
