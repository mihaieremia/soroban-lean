import SorobanLeanAeneas.HostBridge

-- The audit Env carries the host state. The fixed LIMIT symbol is both
-- the storage key and the announcement topic.
abbrev soroban_sdk_aeneas_shim.Env := SorobanLeanAeneas.EnvState
abbrev soroban_sdk_aeneas_shim.Symbol := Unit
abbrev soroban_sdk_aeneas_shim.Address := SorobanLeanAeneas.Address
