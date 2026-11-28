// Appended to pinned vm.rs to access the existing invocation path.
#[doc(hidden)]
pub fn native_wasmi_export_probe(fixtures: &[Vec<u8>]) -> Result<(), Box<dyn std::error::Error>> {
    use wasmi::{core::TrapCode, Value};

    let [explicit, implicit, invalid, unreachable, host_trap, no_result] = fixtures else {
        panic!("expected six export fixtures");
    };
    let word = 0x8000_0031_4159_2607_u64;
    let host = Host::default();
    host.set_ledger_info(crate::LedgerInfo {
        protocol_version: 30,
        ..Default::default()
    })?;
    let engine = wasmi::Engine::default();
    let linker = wasmi::Linker::new(&engine);
    let mut store = wasmi::Store::new(&engine, ());
    for (wasm, trapped) in [(explicit, false), (implicit, false), (unreachable, true)] {
        let module = wasmi::Module::new(&engine, wasm.as_slice())?;
        let instance = linker
            .instantiate(&mut store, &module)?
            .ensure_no_start(&mut store)?;
        let export = instance.get_func(&store, "run").expect("fixed export");
        let mut outputs = [Value::I32(-1)];
        match (trapped, export.call(&mut store, &[], &mut outputs)) {
            (false, Ok(())) => assert_eq!(outputs[0].i64(), Some(word as i64)),
            (true, Err(wasmi::Error::Trap(trap))) => {
                assert!(matches!(
                    trap.trap_code(),
                    Some(TrapCode::UnreachableCodeReached)
                ));
                assert_eq!(outputs[0].i64(), Some(0));
            }
            _ => panic!("unexpected Wasmi export completion"),
        }
    }
    println!("dynamic Wasmi: explicit and implicit returns preserve i64, trap skips writeback");

    let invoke = |wasm: &[u8]| -> Result<Val, HostError> {
        let contract = ContractId(crate::xdr::Hash([0; 32]));
        let vm = Vm::new(&host, contract, wasm)?;
        let symbol = Symbol::try_from_small_str("run").expect("fixed entry symbol");
        vm.invoke_function_raw(&host, &symbol, &[], false)
    };
    for wasm in [explicit, implicit] {
        assert_eq!(invoke(wasm)?.get_payload(), word);
    }
    for (wasm, error) in [
        (
            invalid,
            crate::Error::from_type_and_code(ScErrorType::Value, ScErrorCode::UnexpectedType),
        ),
        (
            unreachable,
            crate::Error::from_type_and_code(ScErrorType::WasmVm, ScErrorCode::InvalidAction),
        ),
        (host_trap, crate::Error::from_contract_error(42)),
        (
            no_result,
            crate::Error::from_type_and_code(ScErrorType::WasmVm, ScErrorCode::UnexpectedSize),
        ),
    ] {
        assert_eq!(
            invoke(wasm).expect_err("expected invocation failure").error,
            error
        );
    }
    println!("Soroban VM: preserves the good word, rejects invalid return and result count, propagates Wasm and host traps");
    Ok(())
}
