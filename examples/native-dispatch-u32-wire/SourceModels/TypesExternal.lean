module
public import Aeneas
@[expose] public section

namespace NativeDispatchU32.Code

/- These opaque types occur in the unused Env methods and in Wasmi variants
   outside the canonical U32 success branch. -/

abbrev soroban_env_common.bytes.BytesObject := Unit
abbrev soroban_env_common.error.Error := Unit
abbrev soroban_env_common.symbol.SymbolObject := Unit
abbrev soroban_env_common.symbol.Symbol := Unit
abbrev soroban_env_common.string.StringObject := Unit

abbrev wasmi_core.nan_preserving_float.F32 := Unit
abbrev wasmi_core.nan_preserving_float.F64 := Unit
abbrev soroban_wasmi.func.funcref.FuncRef := Unit
abbrev soroban_wasmi.externref.ExternRef := Unit
abbrev wasmi_core.trap.Trap := Unit

abbrev host.Host := Unit
abbrev host.error.HostError := Unit

end NativeDispatchU32.Code
