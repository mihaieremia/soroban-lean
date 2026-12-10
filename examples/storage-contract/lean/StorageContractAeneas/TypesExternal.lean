import SorobanLeanAeneas.HostBridge

-- The audit Env explicitly carries the host state. The only reachable Symbol
-- in this contract is the fixed LIMIT key.
abbrev soroban_sdk_aeneas_shim.Env := SorobanLeanAeneas.EnvState
abbrev soroban_sdk_aeneas_shim.Symbol := Unit
