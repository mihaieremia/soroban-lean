module
public import Aeneas

@[expose] public section

namespace soroban_env_host

/-- The augmented result never inspects its borrowed receiver. -/
def host.Host := Unit

/-- An opaque identity for any preexisting metadata. -/
def host.error.DebugInfo := Nat

end soroban_env_host
