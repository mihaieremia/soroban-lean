import Caller

namespace srbl_host30
open Aeneas Aeneas.Std

/-- Only Store errors are constructed by the four production closures. -/
inductive soroban_wasmi.error.Error where
  | Store : soroban_wasmi.store.FuelError → soroban_wasmi.error.Error

/-- The caller proof is parametric in the host's Wasmi error conversion. -/
class StoreProjection where
  convert : soroban_wasmi.store.FuelError → Result soroban_env_common.error.Error

def soroban_env_common.error.Error.Insts.CoreConvertFromError [p : StoreProjection] :
    core.convert.From soroban_env_common.error.Error soroban_wasmi.error.Error :=
  { «from» := fun | .Store fe => p.convert fe }

end srbl_host30
#assert_module_standard_axioms
