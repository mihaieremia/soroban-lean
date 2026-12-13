"""Turn the four opaque Aeneas constants into explicit parameters."""

def abstract(raw):
    if raw.count("axiom ") != 4 or "sorry" in raw:
        raise ValueError("unexpected external dependency")
    source = raw.replace("axiom soroban_wasmi.func.caller.Caller (T : Type _) : Type",
        """abbrev soroban_wasmi.func.caller.Caller (T : Type _) := C.value""")
    source = source.replace("namespace srbl_host30\n", """namespace srbl_host30

set_option linter.concreteInstances false
class CallerModel where
  value : Type

class GetterTypes where
  host : Type
  error : Type

variable [C : CallerModel] [G : GetterTypes]
""")
    source = source.replace("axiom soroban_env_host.host.error.HostError : Type",
        "abbrev soroban_env_host.host.error.HostError := G.error")
    source = source.replace("axiom soroban_env_host.host.Host : Type",
        "abbrev soroban_env_host.host.Host := G.host")
    i = source.index("/-- [soroban_env_host::host::{soroban_env_host::host::Host}::with_ledger_info]")
    source = source[:i] + """class LedgerAccess [types : GetterTypes] where
  run : {F T : Type} → core.ops.function.FnOnce F soroban_env_host.ledger_info.LedgerInfo
    (core.result.Result T types.error) → types.host → F →
    Result (core.result.Result T types.error)

variable [A : @LedgerAccess G]

""" + source[i:]
    source = source.replace("axiom soroban_env_host.host.Host.with_ledger_info",
                            "def soroban_env_host.host.Host.with_ledger_info")
    source = source.replace("soroban_env_host.host.Host → F → Result (core.result.Result T\n    soroban_env_host.host.error.HostError)",
        """soroban_env_host.host.Host → F → Result (core.result.Result T
    soroban_env_host.host.error.HostError) :=
  A.run coreopsfunctionFnOnceFTupleShared0LedgerInfoResultTHostErrorInst""")
    if "axiom " in source:
        raise ValueError("unknown opaque definition")
    return source.replace("import Aeneas\n", "import Aeneas\nimport SorobanLean.ProofAudit\n") + "\n#assert_module_standard_axioms\n"
