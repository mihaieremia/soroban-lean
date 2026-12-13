"""Specialized recognition of the pinned x.3 linker and guest trampoline."""
import re
from project import TARGET, name, registration, require, walk


def signature(data):
    (module, field, arity, target), slot, count = registration(data)
    require((module, field, arity, target, slot, count) == ("x", "3", 0, TARGET, 4, 202),
            "registration mismatch")
    decl, = [f for f in data["fun_decls"] if f and name(f) == TARGET]
    sig = decl["signature"]
    require(not sig["is_unsafe"] and not sig["is_variadic"] and sig["abi"] == "Rust", "callback ABI")
    types = {}
    for value in walk(data, "Value"):
        if isinstance(value, list) and len(value) == 2:
            index, ty = value
            if isinstance(ty, dict) and ("Adt" in ty or "Scalar" in ty):
                require(index not in types or types[index] == ty, "ambiguous type")
                types[index] = ty

    def decode(ref):
        ty = types[ref["Deduplicated"]] if "Deduplicated" in ref else ref["Value"][1]
        if "Scalar" in ty:
            return ty["Scalar"]["Integer"]["Signed"].lower()
        adt = ty["Adt"]
        ident = adt["builtin"] or name(data["type_decls"][adt["id"]])
        return (ident, tuple(map(decode, adt["generics"]["types"])))

    caller, = map(decode, sig["inputs"])
    require(caller == ("soroban_wasmi::func::caller::Caller", (("soroban_env_host::host::Host", ()),)),
            "wrong caller")
    result, ((kind, values), trap) = decode(sig["output"])
    require(result == "core::result::Result" and kind == "Tuple" and
            trap == ("wasmi_core::trap::Trap", ()) and values == ("i64",), "wrong tuple or trap")
    return arity, values


# Each list is matched in order against one pinned file, whitespace and line
# comments removed. Full-file hashes also cover branches outside these slices.
SLICES = {
    "host/vm.rs": [
        "fn make_minimal_wasmi_linker_for_symbols", "for hf in HOST_FUNCTIONS",
        "if symbols.contains(&(hf.mod_str, hf.fn_str))", "(hf.wrap)(&mut linker)",
        "fn make_maximal_wasmi_linker", "for hf in HOST_FUNCTIONS", "(hf.wrap)(&mut linker)",
        "parsed_module.check_contract_imports_match_host_protocol(host)?",
        "wasmi_linker.instantiate(&mut store, &parsed_module.wasmi_module)"],
    "host/vm/parsed_module.rs": [
        "Host::make_minimal_wasmi_linker_for_symbols", "fn check_contract_imports_match_host_protocol",
        "let ledger_proto = host.with_ledger_info(|li| Ok(li.protocol_version))?",
        "for hf in HOST_FUNCTIONS", "if !module_symbols.contains(&(hf.mod_str, hf.fn_str)) { continue; }",
        "if let Some(min_proto) = hf.min_proto", "self.proto_version < min_proto || ledger_proto < min_proto",
        "ScErrorCode::InvalidAction", "if let Some(max_proto) = hf.max_proto",
        "self.proto_version > max_proto || ledger_proto > max_proto", "ScErrorCode::InvalidAction"],
    "wasmi/linker.rs": [
        "Definition::HostFunc(host_func) =>", ".alloc_trampoline(host_func.trampoline().clone())",
        "HostFuncEntity::new(*ty_dedup, trampoline)", ".alloc_func(FuncEntity::Host(entity))",
        "pub fn func_wrap", "HostFuncTrampolineEntity::wrap(&self.engine, func)",
        "let key = self.import_key(module, name)", "self.insert(key, Definition::HostFunc(func))?",
        "match self.definitions.entry(key)", "Entry::Occupied(_)", "LinkerError::DuplicateDefinition",
        "Entry::Vacant(v) => { v.insert(item); }", "fn process_import", "let module_name = import.module()",
        "let field_name = import.name()", ".get_definition(context.as_context(), module_name, field_name)",
        "LinkerError::missing_definition", "ExternType::Func(expected_type)", "if &found_type != expected_type",
        "LinkerError::func_type_mismatch", "resolved.as_func(&mut context)"],
    "wasmi/func/mod.rs": [
        "fn wrap<Params, Results>", "let (signature, trampoline) = func.into_func()",
        "let ty = engine.alloc_func_type(signature)", "Self { ty, trampoline }", "closure: Arc::new(trampoline)",
        "let caller = <Caller<T>>::new(&mut ctx, instance); (self.closure)(caller, params)"],
    "wasmi/func/caller.rs": ["ctx: ctx.as_context_mut(), instance: instance.copied()"],
    "wasmi/foreach_tuple.rs": ["$mac!( 0 );", "$mac!( 1 T1);"],
    "wasmi/func/into_func.rs": [
        "IntoFunc<T, (Caller<'_, T>, $($tuple),*), R> for F", "F: Fn(Caller<T>, $($tuple),*) -> R",
        "type Params = ($($tuple,)*);", "type Results = <R as WasmRet>::Ok;",
        "FuncType::new(<Self::Params as WasmTypeList>::types(),<Self::Results as WasmTypeList>::types(),)",
        "TrampolineEntity::new(", "move |caller: Caller<T>, params_results: FuncParams|",
        "params_results.decode_params();", "(self)(caller, $($tuple),*).into_fallible()?",
        "Ok(func_results.encode_results(results))", "for_each_tuple!(impl_into_func)",
        "WasmRet for Result<($($tuple,)*), Trap>", "type Ok = ($($tuple,)*);",
        "fn into_fallible(self) -> Result<<Self as WasmRet>::Ok, Trap> { self }",
        "for_each_tuple!(impl_wasm_return_type)", "type i64 = I64;",
        "[$(<$tuple as WasmType>::ty()),*]", "for_each_tuple!(impl_wasm_type_list)"],
    "wasmi/engine/func_args.rs": ["UntypedValue::encode_slice::<T>(self.results, values)",
        "assert_eq!(params_results.len(), cmp::max(len_params, len_results))",
        "&self.params_results[..self.len_params]", "UntypedValue::decode_slice::<T>(self.params())",
        "FuncResults::new(&mut self.params_results[..self.len_results])"],
    "core/untyped.rs": ["Self { bits: value as $base as _ }", "i64 as u64", "$mac!( 0 );", "$mac!( 1 T1);",
        "&[ $($tuple),* ] => Ok((", "for_each_tuple!(impl_decode_untyped_slice)",
        "*[< _results_ $tuple >] = <$tuple as Into<UntypedValue>>::into([< _self_ $tuple >]);",
        "for_each_tuple!(impl_encode_untyped_slice)"],
    "wasmi/store.rs": ["self.trampolines.alloc(func)", "Trampoline::from_inner(self.inner.wrap_stored(idx))",
        "fn resolve_trampoline", "self.inner.unwrap_stored(func.as_inner())", "self.trampolines.get(entity_index)"],
    "wasmi/engine/mod.rs": ["FuncEntity::Host(host_func) => *host_func", "self.stack.call_host_impl("],
    "wasmi/engine/stack/mod.rs": ["fn call_host_impl", "resolve_func_type(host_func.ty_dedup())",
        "let len_inputs = input_types.len()", "let len_outputs = output_types.len()",
        "let max_inout = len_inputs.max(len_outputs)", "self.values.reserve(max_inout)?",
        "if len_outputs > len_inputs", "let delta = len_outputs - len_inputs", "self.values.extend_zeros(delta)",
        "FuncParams::new(self.values.peek_as_slice_mut(max_inout), len_inputs, len_outputs,)",
        "resolve_trampoline(host_func.trampoline()).clone()", ".call(ctx, instance, params_results)",
        ".map_err(|error|", "if len_outputs < len_inputs", "self.values.drop(delta)", "Ok(())"],
    "wasmi/engine/stack/values/mod.rs": ["cells.fill(UntypedValue::default())", "self.stack_ptr += additional",
        "self.stack_ptr -= depth", ".checked_add(additional).filter(|&new_len| new_len <= self.maximum_len)",
        ".ok_or_else(err_stack_overflow)?", "let start = self.stack_ptr - depth", "&mut self.entries[start..end]"],
}


def compact(text):
    return re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", text))


def project(sources, arity, values):
    text = {key: compact(v) for key, v in sources.items()}
    for key, ordered in SLICES.items():
        offset = 0
        for piece in ordered:
            pos = text[key].find(compact(piece), offset)
            require(pos >= 0, f"{key} missing {piece}")
            offset = pos + len(compact(piece))
    guest, = re.findall(r"self.stack.call_host_impl\(ctx.as_context_mut\(\),host_func,(Some\(&instance\)|None),",
                        text["wasmi/engine/mod.rs"])
    cleanup, = re.findall(r"\.call\(ctx,instance,params_results\)\.map_err\(\|error\|\{(self.values.drop\(delta\);)?error\}\)\?;",
                          text["wasmi/engine/stack/mod.rs"])
    import json
    return f"""import SorobanLean.ProofAudit
namespace X3Trampoline
def guestArgs : Nat := {arity}
def resultTypes : List String := {json.dumps(values)}
def lower : Option Nat := none
def upper : Option Nat := none
def guestInstance := {str(guest != "None").lower()}
def dropOnTrap := {str(bool(cleanup)).lower()}
end X3Trampoline
#assert_module_standard_axioms
"""
