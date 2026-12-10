-- The endpoint does not read or write `Env`, so its extracted environment
-- parameter can be interpreted as `Unit` without a host-effect assumption.
module
public import Aeneas
@[expose] public section

abbrev soroban_sdk_aeneas_shim.Env := Unit
