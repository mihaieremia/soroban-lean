// Read-only probe compiled into the pinned Wasmi linker module.
pub fn native_x2_address_probe(bytes: &[u8]) -> Vec<[usize; 8]> {
    use crate::{core::Trap, Caller, Config, Store};
    use wasmi_arena::ArenaIndex;

    let mut config = Config::default();
    config.consume_fuel(true);
    let engine = Engine::new(&config);
    let mut store = Store::new(&engine, None::<Func>);
    store.add_fuel(10_000).unwrap();
    let mut linker = Linker::new(&engine);
    linker
        .func_wrap("x", "2", |caller: Caller<'_, Option<Func>>| -> Result<(i64,), Trap> {
            let run = caller.get_export("run").unwrap().into_func().unwrap();
            assert_eq!(run.as_inner(), caller.data().as_ref().unwrap().as_inner());
            Ok((123_i64,))
        })
        .unwrap();
    let registered = match linker.get_definition(store.as_context(), "x", "2").unwrap() {
        Definition::HostFunc(definition) => definition,
        _ => panic!("x/2 did not resolve to the registered typed host function"),
    };
    let mut observed = Vec::new();
    for _ in 0..2 {
        let module = Module::new(&engine, bytes).unwrap();
        let instance = linker
            .instantiate(&mut store, &module)
            .unwrap()
            .ensure_no_start(&mut store)
            .unwrap();
        let linked = store.inner.resolve_instance(&instance);
        let import = linked.get_func(0).unwrap();
        let run = linked.get_func(1).unwrap();
        let exported = instance.get_func(&store, "run").unwrap();
        assert_eq!(run.as_inner(), exported.as_inner());

        let host = match store.inner.resolve_func(&import) {
            FuncEntity::Host(entity) => entity,
            _ => panic!("module slot 0 did not resolve to the host entity"),
        };
        let trampoline = store.resolve_trampoline(host.trampoline());
        assert!(registered.trampoline().native_x2_same_arc(trampoline));
        assert_eq!(host.ty_dedup(), registered.ty_dedup());

        let defined = match store.inner.resolve_func(&run) {
            FuncEntity::Wasm(entity) => entity,
            _ => panic!("module slot 1 did not resolve to the Wasm entity"),
        };
        assert_eq!(defined.instance().as_inner(), instance.as_inner());
        assert_eq!(defined.func_body(), module.internal_funcs().next().unwrap().1);
        let (compiled, entry) = engine.native_x2_body_start(defined.func_body());

        let owner = store.inner.native_x2_store_idx();
        observed.push([
            instance.as_inner().entity_index(owner).unwrap().into_usize(),
            import.as_inner().entity_index(owner).unwrap().into_usize(),
            run.as_inner().entity_index(owner).unwrap().into_usize(),
            host.trampoline().as_inner().entity_index(owner).unwrap().into_usize(),
            compiled,
            entry,
            entry + 1,
            entry + 2,
        ]);
        *store.data_mut() = Some(exported);
        let mut result = [Value::I64(0)];
        exported.call(&mut store, &[], &mut result).unwrap();
        assert_eq!(result[0].i64(), Some(123_i64));
    }
    observed
}
