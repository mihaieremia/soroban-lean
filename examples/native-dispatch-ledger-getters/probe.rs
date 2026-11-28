// Appended to the pinned vm.rs to observe its actual linking and dispatch.
#[doc(hidden)]
pub fn native_ledger_getters_probe(
    sequence_wasm: &[u8],
    deadline_wasm: &[u8],
) -> Result<(), HostError> {
    let host = Host::default();
    let initial = crate::LedgerInfo {
        protocol_version: 30,
        sequence_number: 123_456,
        max_entry_ttl: 100,
        ..Default::default()
    };
    host.set_ledger_info(initial.clone())?;
    let sequence = Vm::new(&host, ContractId(crate::xdr::Hash([1; 32])), sequence_wasm)?;
    let deadline = Vm::new(&host, ContractId(crate::xdr::Hash([2; 32])), deadline_wasm)?;
    let symbol = Symbol::try_from_small_str("run").expect("fixed export");
    let expected_error =
        crate::Error::from_type_and_code(ScErrorType::Context, ScErrorCode::InternalError);
    let budget = host.budget_cloned();
    let calls = || {
        budget
            .get_tracker(ContractCostType::DispatchHostFunction)
            .map(|tracker| tracker.iterations)
    };
    let run = |label: &str, vm: &Rc<Vm>, expected: Option<u32>| -> Result<(), HostError> {
        let before = calls()?;
        let result = vm.invoke_function_raw(&host, &symbol, &[], false);
        assert_eq!(calls()?, before + 1);
        match expected {
            Some(bits) => {
                let value = result?.get_payload();
                assert_eq!(value, Val::from_u32(bits).to_val().get_payload());
                println!("{label}: U32 {bits} word=0x{value:016x} dispatch=1");
            }
            None => {
                let error = result.expect_err("getter must return a HostError");
                assert_eq!(error.error, expected_error);
                let word = error.error.to_val().get_payload();
                println!("{label}: Context/InternalError word=0x{word:016x} dispatch=1");
            }
        }
        Ok(())
    };

    run("x/3 sequence", &sequence, Some(123_456))?;
    run("x/8 deadline", &deadline, Some(123_555))?;
    host.with_ledger_info(|ledger| {
        assert_eq!(ledger, &initial);
        Ok(())
    })?;
    host.with_mut_ledger_info(|info| info.max_entry_ttl = 0)?;
    run("x/8 zero TTL", &deadline, Some(123_456))?;
    host.with_mut_ledger_info(|info| {
        info.sequence_number = u32::MAX;
        info.max_entry_ttl = 1;
    })?;
    run("x/3 U32 max", &sequence, Some(u32::MAX))?;
    run("x/8 deadline U32 max", &deadline, Some(u32::MAX))?;
    host.with_mut_ledger_info(|info| info.max_entry_ttl = 2)?;
    run("x/8 deadline overflow", &deadline, None)?;
    host.with_ledger_info(|ledger| {
        assert_eq!(
            (ledger.sequence_number, ledger.max_entry_ttl),
            (u32::MAX, 2)
        );
        Ok(())
    })?;

    let held = host.try_borrow_ledger_mut()?;
    run("x/3 contended ledger", &sequence, None)?;
    run("x/8 contended ledger", &deadline, None)?;
    drop(held);
    *host.try_borrow_ledger_mut()? = None;
    run("x/3 missing ledger", &sequence, None)?;
    run("x/8 missing ledger", &deadline, None)?;
    Ok(())
}
