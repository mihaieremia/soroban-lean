// Appended to the pinned vm.rs to inspect the private linker and dispatcher.
#[doc(hidden)]
pub fn native_x2_linker_probe(fixtures: &[Vec<u8>]) -> Result<(), Box<dyn std::error::Error>> {
    use wasmi::{core::ValueType, errors::LinkerError, IntoFunc};

    let host = Host::default();
    host.set_ledger_info(crate::LedgerInfo {
        protocol_version: 30,
        sequence_number: 123_456,
        ..Default::default()
    })?;
    let mut rows = HOST_FUNCTIONS
        .iter()
        .filter(|row| (row.mod_str, row.fn_str) == ("x", "2"));
    let row = rows.next().expect("missing x/2");
    assert!(rows.next().is_none());
    assert_eq!((row.arity, row.min_proto, row.max_proto), (0, None, None));
    let (signature, _) = IntoFunc::into_func(dispatch::get_ledger_version);
    assert!(signature.params().is_empty());
    assert_eq!(signature.results(), &[ValueType::I64]);
    let select = func_info::native_x2_link_projection;
    assert_eq!(select(b'x', b'2', 0, 1, true), 2);
    assert_eq!(select(b'x', b'2', 1, 1, true), 1);
    assert_eq!(select(b'x', b'2', 0, 1, false), 1);
    assert_eq!(select(b'X', b'2', 0, 1, true), 0);
    assert_eq!(select(b'x', b'W', 0, 1, true), 0);

    let engine = wasmi::Engine::default();
    let minimal =
        Host::make_minimal_wasmi_linker_for_symbols(&host, &engine, &BTreeSet::from([("x", "2")]))?;
    let maximal = Host::make_maximal_wasmi_linker(&host, &engine)?;
    let [valid, bad_arity, bad_result, bad_module, bad_field] = fixtures else {
        panic!("expected five Wasm modules");
    };
    for (label, linker) in [("minimal", &minimal), ("maximal", &maximal)] {
        let mut store = wasmi::Store::new(&engine, host.clone());
        let module = wasmi::Module::new(&engine, valid.as_slice())?;
        let instance = linker
            .instantiate(&mut store, &module)?
            .ensure_no_start(&mut store)?;
        instance.get_typed_func::<(), i64>(&store, "run")?;
        // The pinned Soroban dispatcher settles and refills Wasmi fuel.
        // Use the actual Soroban VM below to invoke the linked wrapper.
        println!("{label}: x/2 () -> i64");

        for (bad, mismatch) in [
            (bad_arity, true),
            (bad_result, true),
            (bad_module, false),
            (bad_field, false),
        ] {
            let module = wasmi::Module::new(&engine, bad.as_slice())?;
            match (linker.instantiate(&mut store, &module), mismatch) {
                (Err(wasmi::Error::Linker(LinkerError::FuncTypeMismatch { .. })), true)
                | (Err(wasmi::Error::Linker(LinkerError::MissingDefinition { .. })), false) => (),
                _ => panic!("unexpected x/2 linker decision"),
            }
        }
        println!("{label}: wrong arity, result, module, and field rejected");
    }

    let id = ContractId(crate::xdr::Hash([0; 32]));
    let vm = Vm::new(&host, id, valid)?;
    let symbol = Symbol::try_from_small_str("run").expect("fixed entry symbol");
    let word = vm.invoke_function_raw(&host, &symbol, &[], false)?;
    assert_eq!(word.get_payload(), Val::from_u32(30).to_val().get_payload());
    println!("parsed VM: x/2 returned protocol 30");
    Ok(())
}
