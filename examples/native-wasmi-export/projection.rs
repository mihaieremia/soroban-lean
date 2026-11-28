// Appended to the pinned vm.rs to extract the return boundary in isolation.

#[allow(dead_code)]
pub(crate) fn proof_export_write_i64(word: u64) -> i64 {
    // The I64 arm of Wasmi's dynamic CallResults::call_results.
    wasmi::core::UntypedValue::from(word).into()
}

#[allow(dead_code)]
pub(crate) fn proof_export_marshal_i64(word: i64) -> Option<u64> {
    match Val::try_marshal_from_value(wasmi::Value::I64(word)) {
        Some(value) => Some(value.get_payload()),
        None => None,
    }
}

#[allow(dead_code)]
pub(crate) fn proof_export_trap_code(code: wasmi::core::TrapCode) -> u64 {
    let error: crate::Error = code.into();
    error.to_val().get_payload()
}

#[allow(dead_code)]
pub(crate) fn proof_export_conversion_error() -> u64 {
    let error: crate::Error = ConversionError.into();
    error.to_val().get_payload()
}

#[allow(dead_code)]
pub(crate) enum ExportFailure {
    Wasm(wasmi::core::TrapCode),
    Host(u64),
    Foreign,
    Other(u64),
}

#[allow(dead_code)]
pub(crate) fn proof_export_finish(
    settlement: Result<(), u64>,
    call: Result<i64, ExportFailure>,
) -> Result<u64, u64> {
    settlement?;
    match call {
        Ok(written) => proof_export_marshal_i64(written).ok_or_else(proof_export_conversion_error),
        Err(ExportFailure::Wasm(code)) => Err(proof_export_trap_code(code)),
        Err(ExportFailure::Host(word)) => Err(word),
        Err(ExportFailure::Foreign) => {
            let error =
                crate::Error::from_type_and_code(ScErrorType::WasmVm, ScErrorCode::InternalError);
            Err(error.to_val().get_payload())
        }
        Err(ExportFailure::Other(converted)) => Err(converted),
    }
}
