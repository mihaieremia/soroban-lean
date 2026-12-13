"""Specialize the two extracted validation functions at the host default method."""
import re

HEADER = """import Check
import ObjectProof
namespace Validation
open Aeneas Aeneas.Std Result
open srbl_abi
structure Operations (H E : Type) where
  check_obj_integrity : H → U64 → Result (core.result.Result Unit E)
  error_from_error_val : H → U64 → Result E
  makeError : stellar_xdr.generated.sc_error_type.ScErrorType →
    stellar_xdr.generated.sc_error_code.ScErrorCode → Result U64

"""


def default_binding(data):
    functions = data["translated"]["fun_decls"]
    impl, = [f for f in functions if f and f["item_meta"]["name"][0]["Ident"][0] == "soroban_env_host"
             and f["item_meta"]["name"][-1].get("Ident", [""])[0] == "check_val_integrity"]
    default, = [f for f in functions if f and "TraitDefault" in f["src"] and
                f["item_meta"]["name"][-1].get("Ident", [""])[0] == "check_val_integrity"]
    src = impl["src"]["TraitImpl"]
    origin = default["src"]["TraitDefault"]
    if not (src["reuses_default"] and src["trait_ref"]["id"] == origin["trait_ref"]["id"]
            and src["item_id"] == origin["item_id"] and "Structured" in default["body"]):
        raise ValueError("Host no longer uses the extracted default method")


def specialize(raw):
    def function(name):
        definition, = re.findall(r"^def\s+" + re.escape(name) + r"\n(.*?)(?:\n\n|\Z)", raw, re.M | re.S)
        if "sorry" in definition:
            raise ValueError("incomplete extraction")
        return definition

    clone = "soroban_env_common.num.U32Val.Insts.CoreCloneClone.clone"
    convert = "soroban_env_common.val.Val.Insts.CoreConvertFromU32Val.from"
    integrity = function("soroban_env_common.env.EnvBase.check_val_integrity.default")
    argument = function("soroban_env_common.num.U32Val.Insts.Soroban_env_commonEnvCheckedEnvArg.check_env_arg")
    integrity = integrity.replace("soroban_env_common.env.EnvBase Self Clause0_Error",
                                  "Operations Self Clause0_Error").replace(
        "soroban_env_common.object.Object.", "srbl_object_codec.soroban_env_common.object.Object.").replace(
        "soroban_env_common.error.Error.from_type_and_code", "EnvBaseInst.makeError")
    argument = argument.replace("soroban_env_common.env.Env E Clause0_Clause0_Error",
                                "Operations E Clause0_Clause0_Error").replace(
        "EnvInst.EnvBaseInst.check_val_integrity", "integrity EnvInst").replace(
        clone, "copyVal").replace(convert, "toVal")
    defs = ("def copyVal\n" + function(clone) + "\n\ndef toVal\n" + function(convert) +
            "\n\ndef integrity\n" + integrity + "\n\ndef validate\n" + argument)
    return HEADER + defs.replace("soroban_env_common.num.U32Val", "U64") + (
        "\nend Validation\n#assert_module_standard_axioms\n")
