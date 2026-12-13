"""Turn the frozen Aeneas external signatures into explicit Lean parameters."""
import re
from lower import require


NAMES = {
    "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever.map_get": "mapGetRaw",
    "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever.map_has": "mapHas",
    "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever.has_contract_data": "hasData",
    "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever.get_contract_data": "getData",
    "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever.put_contract_data": "putData",
    "Bool.Insts.CoreConvertFromBool.from": "asBool",
    "soroban_env_common.val.MapObject.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error.try_from_val": "mapObject",
    "soroban_env_common.val.MapObject.to_val": "mapVal",
    "soroban_env_common.val.Val.is_void": "isVoid",
    "soroban_env_common.val.Val.VOID": "voidConstant",
    "soroban_env_common.val.Val.Insts.CoreConvertFromVoid.from": "fromVoid",
    "soroban_env_common.val.Void.to_val": "voidToVal",
    "soroban_env_common.val.MapObject.Insts.CoreConvertTryFromShared0ValConversionError.try_from": "asMap",
    "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvBaseNever.sparse_map_unpack_to_slice": "unpackSparse",
    "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvBaseNever.map_new_from_slices": "makeMap",
    "soroban_sdk.env.Env.Insts.CoreCloneClone.clone": "cloneEnv",
    "core.result.Result.Insts.Soroban_sdkUnwrapUnwrapOptimized.unwrap_optimized": "unwrapResult",
    "soroban_sdk.env.Env.Insts.CoreDefaultDefault.default": "currentEnv",
    "soroban_sdk.env.Env.storage": "storage",
    "soroban_sdk.symbol.Symbol.Insts.Soroban_env_commonConvertTryFromValEnvShared0StrConversionErrorNever.try_from_val": "makeSymbol",
    "soroban_sdk.symbol.Symbol.to_val": "symbolVal",
}


def parameterize(directory):
    types = (directory / "TypesExternal_Template.lean").read_text()
    types, count = re.subn(r"(?m)^axiom (.+?) : Type$", r"structure \1 where\n  reprWord : Std.U64", types)
    require(count == 32, "different external carriers")
    types = re.sub(r"@\[rust_type[^\]]*\]", "", types)
    (directory / "TypesExternal.lean").write_text(types)
    fun = (directory / "Funs.lean").read_text().replace("import Checked.FunsExternal", "")
    ext = (directory / "FunsExternal_Template.lean").read_text()
    entries = re.findall(r"^axiom\s+(\S+)(.*?)(?:\n\n|\Z)", ext, re.S | re.M)
    require(len(entries) == len(set(name for name, _ in entries)) == 279, "different external functions")
    require(NAMES.keys() <= {name for name, _ in entries}, "missing callback")
    names = {}
    fields = []
    for i, (name, ty) in enumerate(entries):
        key = NAMES.get(name, "external" + str(i))
        names[name] = "Calls." + key
        ty = ty.strip().replace("Type _", "Type")
        ty = ty[1:] if ty.startswith(":") else "∀ " + re.sub(r"([})])\s*:", r"\1,", ty, count=1)
        if i == 0:
            # The generated FnOnce type lacks parentheses around its function receiver.
            require(name == "P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once" and
                    ty.endswith("T → Result U → T → Result U"), "different FnOnce signature")
            ty = ty.replace("T → Result U → T → Result U", "(T → Result U) → T → Result U")
        fields.append("  " + key + " : " + ty.replace("\n", "\n    "))
    header = "open strict_registry\nclass Calls where\n" + "\n".join(fields)
    fun = fun.replace("namespace strict_registry", header + "\nvariable [api : Calls]\nnamespace strict_registry", 1)
    fun = re.sub(r"(?<![\w.])(" + "|".join(map(re.escape, names)) + r")(?![\w.])",
                 lambda m: names[m[1]], fun)
    old = "core.result.Result.Insts.CoreOpsTry.branch\n                  (core.result.Result.Err ())"
    require(fun.count(old) == 1, "different enum residual")
    fun = fun.replace(old, old[:-1] + " : core.result.Result DataKey soroban_env_common.val.ConversionError)")
    (directory / "Bound.lean").write_text(fun)
    return names
