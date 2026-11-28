use soroban_env_host::{
    xdr::{ScErrorCode, ScErrorType},
    Error, HostError,
};
use wasmi::{errors::FuelError, Config, Engine, Store};

fn check(error: FuelError, kind: ScErrorType, code: ScErrorCode, word: u64) {
    let expected = Error::from_type_and_code(kind, code);
    let host = HostError::from(wasmi::Error::Store(error));
    assert_eq!(host.error, expected);
    assert_eq!(host.error.to_val().get_payload(), word);

    let trap = wasmi::core::Trap::from(host);
    assert!(trap.trap_code().is_none());
    let payload = trap.downcast::<HostError>().expect("host trap payload");
    assert_eq!(payload.error, expected);
    assert_eq!(payload.error.to_val().get_payload(), word);
    println!("{kind:?}/{code:?} 0x{word:016x}");
}

fn main() {
    let mut disabled = Store::new(&Engine::default(), ());
    let error = disabled.add_fuel(1).expect_err("disabled metering");
    assert!(matches!(error, FuelError::FuelMeteringDisabled));
    check(
        error,
        ScErrorType::WasmVm,
        ScErrorCode::InvalidAction,
        0x0000000600000103,
    );

    let mut config = Config::default();
    config.consume_fuel(true);
    let mut empty = Store::new(&Engine::new(&config), ());
    let error = empty.consume_fuel(1).expect_err("empty fuel allowance");
    assert!(matches!(error, FuelError::OutOfFuel));
    check(
        error,
        ScErrorType::Budget,
        ScErrorCode::ExceededLimit,
        0x0000000500000703,
    );
}
