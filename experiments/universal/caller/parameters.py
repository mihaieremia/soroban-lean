"""Constrain the Aeneas slice to an uninterpreted caller token and error factory."""


def abstract_loan(raw):
    if raw.count("axiom ") != 3 or "sorry" in raw:
        raise ValueError("unexpected external dependencies")
    text = raw.replace("import Aeneas", "import GetterProof")
    text = text.replace("namespace srbl_host30", """namespace srbl_loan

set_option linter.concreteInstances false
class Errors where
  value : Type
variable [C : srbl_host30.CallerModel] [E : Errors]
""").replace("end srbl_host30", "end srbl_loan")
    text = text.replace("axiom soroban_env_common.error.Error : Type",
                        "abbrev soroban_env_common.error.Error := E.value")
    text = text.replace("axiom soroban_wasmi.func.caller.Caller (T : Type _) : Type",
                        "abbrev soroban_wasmi.func.caller.Caller (T : Type _) := C.value")
    start = text.index("/-- [soroban_env_common::error::{soroban_env_common::error::Error}::from_type_and_code]")
    text = text[:start] + """class Factory [et : Errors] where
  make : stellar_xdr.generated.sc_error_type.ScErrorType →
    stellar_xdr.generated.sc_error_code.ScErrorCode → Result et.value

variable [F : @Factory E]

""" + text[start:]
    text = text.replace("axiom soroban_env_common.error.Error.from_type_and_code",
                        "def soroban_env_common.error.Error.from_type_and_code")
    text = text.replace("    soroban_env_common.error.Error\n\n/-- [soroban_wasmi",
                        "    soroban_env_common.error.Error := F.make\n\n/-- [soroban_wasmi")
    if "axiom " in text or "F.make" not in text:
        raise ValueError("unresolved loan dependency")
    return text + "\n#assert_module_standard_axioms\n"
