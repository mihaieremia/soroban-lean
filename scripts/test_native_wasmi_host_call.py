#!/usr/bin/env python3
"""Audit pinned Wasmi direct calls to a typed nullary i64 host function."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess

from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_integer import (
    ARCHIVE_SHA256, ENGINE_SHA256, ROOT, UNTYPED_SOURCE, VERSION, digest, verify_lock,
)


MODEL = ROOT / "examples/native-wasmi-host-call/Call.lean"
TRANSLATOR = "src/engine/func_builder/translator.rs"
MODULE = "src/module/builder.rs"
INDEX = "src/engine/bytecode/utils.rs"
EXECUTOR = "src/engine/executor.rs"
CACHE = "src/engine/cache.rs"
CURSOR = "src/engine/code_map.rs"
ENGINE = "src/engine/mod.rs"
STACK = "src/engine/stack/mod.rs"
VALUES = "src/engine/stack/values/mod.rs"
FRAME = "src/engine/stack/frames.rs"
FUNCTION = "src/func/mod.rs"
TYPED = "src/func/into_func.rs"
ARGS = "src/engine/func_args.rs"
CALLER = "src/func/caller.rs"
STORE = "src/store.rs"
LINKER = "src/linker.rs"
HOST_ENV = "soroban-env-common/env.json"
HOST_VM = "soroban-env-host/src/vm.rs"
HOST_INFO = "soroban-env-host/src/vm/func_info.rs"
HOST_DISPATCH = "soroban-env-host/src/vm/dispatch.rs"


def audit(args, inventory):
    engine = f"soroban-wasmi-{inventory['wasmi']}"
    files = {
        file: read_source(args.engine, engine, file, ENGINE_SHA256)
        for file in (TRANSLATOR, MODULE, INDEX, EXECUTOR, CACHE, CURSOR, ENGINE, STACK,
                     VALUES, FRAME, FUNCTION, TYPED, ARGS, CALLER, STORE, LINKER)
    }
    files[UNTYPED_SOURCE] = read_source(
        args.crate, f"wasmi_core-{VERSION}", UNTYPED_SOURCE, ARCHIVE_SHA256,
    )
    for path in (HOST_ENV, HOST_INFO, HOST_DISPATCH, HOST_VM):
        data = subprocess.check_output(
            ["git", "-C", str(args.host), "show", f"{inventory['host_revision']}:{path}"],
        )
        files[path] = (data.decode(), digest(data))

    context, = [module for module in json.loads(files[HOST_ENV][0])["modules"] if module["export"] == "x"]
    getter, = [item for item in context["functions"] if item["export"] == "2"]
    if (getter["name"], getter["args"], getter["return"]) != ("get_ledger_version", [], "U32Val"):
        raise ValueError("pinned x/2 host function signature changed")

    excerpts = []

    def at(path, *snippets):
        for snippet in snippets:
            require(files[path][0], path, snippet, excerpts)

    at(HOST_VM, "store.limiter(|host| host);")
    at(HOST_INFO, """
        HostFuncInfo {
            mod_str: $mod_str,
            fn_str: $fn_id,
            arity: fn_arity!($args),
            wrap: |linker| linker.func_wrap($mod_str, $fn_id, dispatch::$func_id),
            min_proto: None,
            max_proto: None,
        }
    """)
    at(HOST_DISPATCH, """
        pub(crate) fn $fn_id(mut caller: wasmi::Caller<Host>, $($arg:i64),*) ->
            Result<(i64,), Trap>
    """)
    at(LINKER, """
        let func = HostFuncTrampolineEntity::wrap(&self.engine, func);
        let key = self.import_key(module, name);
        self.insert(key, Definition::HostFunc(func))?;
        Ok(self)
    """)
    at(TRANSLATOR, """
        fn visit_call(&mut self, func_idx: u32) -> Result<(), TranslationError> {
            self.translate_if_reachable(|builder| {
                builder.bump_fuel_consumption(builder.fuel_costs().call)?;
                let func_idx = FuncIdx::from(func_idx);
                let func_type = builder.func_type_of(func_idx);
                builder.adjust_value_stack_for_call(&func_type);
                match builder.res.get_compiled_func(func_idx) {
                    Some(compiled_func) => {
                        builder.alloc.inst_builder.push_inst(Instruction::CallInternal(compiled_func));
                    }
                    None => {
                        let func_idx = bytecode::FuncIdx::from(func_idx.into_u32());
                        builder.alloc.inst_builder.push_inst(Instruction::Call(func_idx));
                    }
                }
                Ok(())
            })
        }
    """, """
        fn adjust_value_stack_for_call(&mut self, func_type: &FuncType) {
            let (params, results) = func_type.params_results();
            self.stack_height.pop_n(params.len() as u32);
            self.stack_height.push_n(results.len() as u32);
        }
    """, """
        fn bump_fuel_consumption(&mut self, delta: u64) -> Result<(), TranslationError> {
            if let Some(instr) = self.consume_fuel_instr() {
                self.alloc.inst_builder.bump_fuel_consumption(instr, delta)?;
            }
            Ok(())
        }
    """)
    at(TRANSLATOR, """
        fn func_type_of(&self, func_index: FuncIdx) -> FuncType {
            let dedup_func_type = self.res.get_type_of_func(func_index);
            self.res.engine().resolve_func_type(dedup_func_type, Clone::clone)
        }
    """)
    at(MODULE, """
        pub fn get_compiled_func(&self, func_idx: FuncIdx) -> Option<CompiledFunc> {
            let index = func_idx.into_u32() as usize;
            let len_imported = self.res.imports.len_funcs();
            let index = index.checked_sub(len_imported)?;
            Some(self.res.compiled_funcs[index])
        }
    """)
    at(INDEX, """
        pub struct FuncIdx(u32);
        impl From<u32> for FuncIdx {
            fn from(index: u32) -> Self { Self(index) }
        }
    """, """
        let new_amount = self.to_u64().checked_add(amount)
            .ok_or(TranslationErrorInner::BlockFuelOutOfBounds)
            .map_err(TranslationError::new)?;
        self.0 = u32::try_from(new_amount)
            .map_err(|_| TranslationErrorInner::BlockFuelOutOfBounds)
            .map_err(TranslationError::new)?;
    """)
    at(EXECUTOR,
       "Instr::Call(func) => forward_call!(self.visit_call(func)),",
       """
        if let CallOutcome::Call { host_func, instance, } = $expr? {
            return Ok(WasmOutcome::Call { host_func, instance, });
        }
       """, """
        fn visit_call(&mut self, func_index: FuncIdx) -> Result<CallOutcome, TrapCode> {
            let callee = self.cache.get_func(self.ctx, func_index);
            self.call_func(1, &callee, CallKind::Nested)
        }
       """, """
        let frame = call_stack.pop().expect("must have frame on the call stack");
        let sp = value_stack.stack_ptr();
        let ip = frame.ip();
       """, """
        self.next_instr_at(skip);
        self.sync_stack_ptr();
        if matches!(kind, CallKind::Nested) {
            self.call_stack.push(FuncFrame::new(self.ip, self.cache.instance()))?;
        }
        match self.ctx.resolve_func(func) {
       """, """
        FuncEntity::Host(_host_func) => {
            self.cache.reset();
            Ok(CallOutcome::Call { host_func: *func, instance: *self.cache.instance(), })
        }
       """,
       "fn next_instr_at(&mut self, skip: usize) { self.ip.add(skip) }",
       "fn sync_stack_ptr(&mut self) { self.value_stack.sync_stack_ptr(self.sp); }",
       """
        fn visit_consume_fuel(&mut self, block_fuel: BlockFuel) -> Result<(), TrapCode> {
            self.ctx.fuel_mut().consume_fuel(block_fuel.to_u64())?;
            self.try_next_instr()
        }
       """)
    at(CACHE, """
        pub fn get_func(&mut self, ctx: &StoreInner, func_idx: FuncIdx) -> Func {
            match self.last_func {
                Some((index, func)) if index == func_idx => func,
                _ => self.load_func_at(ctx, func_idx),
            }
        }
    """,
       "let func = ctx.resolve_instance(self.instance()).get_func(index.to_u32())",
       "fn instance(&self) -> &Instance { &self.instance }",
       "fn reset(&mut self) { self.reset_default_memory_bytes(); self.last_global = None; }",
       "fn reset_default_memory_bytes(&mut self) { self.default_memory_bytes = None; self.last_global = None; }")
    at(CURSOR, "self.ptr = unsafe { self.ptr.add(delta) };")
    at(FRAME, """
        pub fn new(ip: InstructionPtr, instance: &Instance) -> Self {
            Self { ip, instance: *instance, }
        }
    """, """
        pub fn push(&mut self, caller: FuncFrame) -> Result<(), TrapCode> {
            if self.len() == self.recursion_limit { return Err(err_stack_overflow()); }
            self.frames.push(caller);
            Ok(())
        }
    """)
    at(ENGINE, """
        let mut cache = self.stack.frames.peek().map(FuncFrame::instance).map(InstanceCache::from)
            .expect("must have frame on the call stack");
        loop { match self.execute_wasm(ctx.as_context_mut(), &mut cache)? {
    """, """
        let host_func = match ctx.as_context().store.inner.resolve_func(func) {
            FuncEntity::Wasm(_) => unreachable!("`func` must be a host function"),
            FuncEntity::Host(host_func) => *host_func,
        };
        let result = self.stack.call_host_impl(
            ctx.as_context_mut(), host_func, Some(&instance), &self.res.func_types,
        );
        if self.stack.frames.peek().is_some() {
            result.map_err(|trap| TaggedTrap::host(*func, trap))?;
        } else {
            result.map_err(TaggedTrap::Wasm)?;
        }
    """, """
        execute_wasm(
            store_inner, cache, value_stack, call_stack, code_map, const_pool, &mut resource_limiter,
        ).map_err(make_trap)
    """, """
        pub fn into_trap(self) -> Trap {
            match self {
                TaggedTrap::Wasm(trap) => trap,
                TaggedTrap::Host { host_trap, .. } => host_trap,
            }
        }
    """)
    at(STACK,
       "fn err_stack_overflow() -> TrapCode { TrapCode::StackOverflow }",
       """
        let (input_types, output_types) = func_types.resolve_func_type(host_func.ty_dedup()).params_results();
        let len_inputs = input_types.len();
        let len_outputs = output_types.len();
        let max_inout = len_inputs.max(len_outputs);
        self.values.reserve(max_inout)?;
        let delta = if len_outputs > len_inputs {
            let delta = len_outputs - len_inputs;
            self.values.extend_zeros(delta);
            delta
        } else { 0 };
        let params_results = FuncParams::new(
            self.values.peek_as_slice_mut(max_inout), len_inputs, len_outputs,
        );
       """, """
        let trampoline = ctx.as_context().store.resolve_trampoline(host_func.trampoline()).clone();
        trampoline.call(ctx, instance, params_results).map_err(|error| {
            self.values.drop(delta);
            error
        })?;
        if len_outputs < len_inputs {
            let delta = len_inputs - len_outputs;
            self.values.drop(delta);
        }
        Ok(())
       """)
    at(VALUES, """
        let new_len = self.len().checked_add(additional)
            .filter(|&new_len| new_len <= self.maximum_len)
            .ok_or_else(err_stack_overflow)?;
        if new_len > self.capacity() {
            self.entries.extend(iter::repeat(UntypedValue::default()).take(new_len));
        }
    """, """
        let cells = self.entries.get_mut(self.stack_ptr..)
            .and_then(|slice| slice.get_mut(..additional))
            .unwrap_or_else(|| panic!("did not reserve enough value stack space"));
        cells.fill(UntypedValue::default());
        self.stack_ptr += additional;
    """, """
        let start = self.stack_ptr - depth;
        let end = self.stack_ptr;
        &mut self.entries[start..end]
    """,
       "fn drop(&mut self, depth: usize) { self.stack_ptr -= depth; }",
       "let offset = new_sp.offset_from(self.base_ptr()); self.stack_ptr = offset as usize;")
    at(STORE, """
        let entity_index = self.inner.unwrap_stored(func.as_inner());
        self.trampolines.get(entity_index)
            .unwrap_or_else(|| panic!("failed to resolve stored host function: {entity_index:?}"))
    """, """
        self.remaining = self.remaining.checked_sub(delta).ok_or(TrapCode::OutOfFuel)?;
        Ok(self.remaining)
    """)
    at(FUNCTION,
       "let (signature, trampoline) = func.into_func(); let ty = engine.alloc_func_type(signature); Self { ty, trampoline }",
       "let caller = <Caller<T>>::new(&mut ctx, instance); (self.closure)(caller, params)",
       "closure: Arc<TrampolineFn<T>>,")
    at(CALLER, """
        Self { ctx: ctx.as_context_mut(), instance: instance.copied(), }
    """)
    at(TYPED, """
        let signature = FuncType::new(
            <Self::Params as WasmTypeList>::types(), <Self::Results as WasmTypeList>::types(),
        );
        let trampoline = TrampolineEntity::new(
            move |caller: Caller<T>, params_results: FuncParams| -> Result<FuncFinished, Trap> {
                let (($($tuple,)*), func_results): (Self::Params, FuncResults) = params_results.decode_params();
                let results: Self::Results = (self)(caller, $($tuple),*).into_fallible()?;
                Ok(func_results.encode_results(results))
            },
        );
        (signature, trampoline)
    """, """
        impl<$($tuple),*> WasmRet for Result<($($tuple,)*), Trap>
        where $( $tuple: WasmType ),*
        {
            type Ok = ($($tuple,)*);
            #[inline]
            fn into_fallible(self) -> Result<<Self as WasmRet>::Ok, Trap> { self }
        }
    """,
       "type i32 = I32; type i64 = I64;",
       """
        impl<$($tuple),*> WasmTypeList for ($($tuple,)*)
        where $( $tuple: WasmType ),*
        {
            const LEN: usize = $n;
            type Types = [ValueType; $n];
       """)
    at(ARGS,
       "&self.params_results[..self.len_params]",
       "FuncResults::new(&mut self.params_results[..self.len_results])",
       """
        let decoded = UntypedValue::decode_slice::<T>(self.params())
            .unwrap_or_else(|error| panic!("encountered unexpected invalid tuple length: {error}"));
        let results = self.into_func_results();
        (decoded, results)
       """, """
        UntypedValue::encode_slice::<T>(self.results, values)
            .unwrap_or_else(|error| panic!("encountered unexpected invalid tuple length: {error}"));
        FuncFinished {}
       """)
    at(UNTYPED_SOURCE,
       "#[derive(Debug, Copy, Clone, Default, PartialEq, Eq, PartialOrd, Ord)] "
       "#[repr(transparent)] pub struct UntypedValue { bits: u64, }",
       "i64 as u64,",
       "Self { bits: value as $base as _ }",
       "&[ $($tuple),* ] => Ok(( $( <$tuple as From<UntypedValue>>::from($tuple), )* )),",
       "*[< _results_ $tuple >] = <$tuple as Into<UntypedValue>>::into([< _self_ $tuple >]);")
    return {key: hash_value for key, (_, hash_value) in files.items()}, excerpts


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    lock = verify_lock(args.host, inventory)
    sources, excerpts = audit(args, inventory)

    proof = output / "proof"
    target = proof / "NativeWasmiHostCall/Call.lean"
    target.parent.mkdir(parents=True)
    shutil.copyfile(MODEL, target)
    subprocess.run(["lake", "build", "SorobanLean.ProofAudit", "SorobanLean.Wasm.VM"], cwd=ROOT, check=True)
    subprocess.run([
        "lake", "env", "lean", f"--root={proof}", "-o", str(target.with_suffix(".olean")), str(target),
    ], cwd=ROOT, check=True)
    checked = [line.removeprefix("#audit_soroban_theorem ")
               for line in target.read_text().splitlines() if line.startswith("#audit_soroban_theorem ")]
    report = {
        "scope": "pinned-Wasmi-direct-call-to-typed-nullary-i64-host-function",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": digest(lock),
        "engine_archive_sha256": ENGINE_SHA256,
        "core_archive_sha256": ARCHIVE_SHA256,
        "import": {"module": "x", "name": "2", "parameters": [], "result": "i64"},
        "upstream_sources_sha256": sources,
        "source_excerpts": excerpts,
        "model_sha256": digest(target.read_bytes()),
        "vm_model_sha256": digest((ROOT / "SorobanLean/Wasm/VM.lean").read_bytes()),
        "checked_theorems": checked,
        "source_model_boundary": (
            "Source-audited model of a reached direct imported call, its saved successor "
            "and caller instance, typed trampoline, singleton raw value-stack slot, and "
            "success and trap behavior. The proof models frame and value stack limit checks "
            "and the call charge in the preceding ConsumeFuel path. It assumes the linked "
            "handles and resolved typed callback, valid compiled address and continuation "
            "mapping, and a host-boundary witness for the callback result and same-store "
            "effects. Whole-function lowering, Rust pointer safety, allocator failure, "
            "trampoline Arc identity, resource-limiter callbacks, and the concrete ABI "
            "between Wasmi and the Soroban dispatcher are outside this proof."
        ),
    }
    path = output / "native-wasmi-host-call.json"
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--engine", type=Path, required=True, help="pinned soroban-wasmi .crate archive")
    parser.add_argument("--crate", type=Path, required=True, help="pinned wasmi_core .crate archive")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi host call audit failed: {error}\n")


if __name__ == "__main__":
    main()
