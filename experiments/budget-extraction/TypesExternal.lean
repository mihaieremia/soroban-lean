import Aeneas

/-- Only decoded XDR error pairs cross the modeled boundary. -/
abbrev soroban_env_common.error.Error := Nat × Nat
abbrev soroban_env_host.host.error.HostError := soroban_env_common.error.Error
