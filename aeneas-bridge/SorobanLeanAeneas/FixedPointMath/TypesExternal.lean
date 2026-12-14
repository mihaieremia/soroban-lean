module
public import Aeneas
public import SorobanLeanAeneas.SdkModels
@[expose] public section

/-! # External types for extracted `soroban-fixed-point-math` v1.3.0 -/

abbrev soroban_sdk_aeneas_shim.Env : Type := Unit
abbrev soroban_sdk_aeneas_shim.I256 : Type := SorobanLeanAeneas.SdkModels.I256.T
abbrev soroban_sdk_aeneas_shim.U256 : Type := SorobanLeanAeneas.SdkModels.U256.T
