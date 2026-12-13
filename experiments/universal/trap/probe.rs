use soroban_env_host::{Error, HostError, xdr::{ScErrorCode, ScErrorType}};
use soroban_wasmi::core::{Trap, TrapCode};
use srbl_trap::{inspect, into_vm, take, wrap};

#[derive(Debug)]
struct Other;
impl std::fmt::Display for Other {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("other") }
}
impl soroban_wasmi::core::HostError for Other {}

fn check(e: Error) {
    let trap = wrap(HostError::from(e));
    assert!(inspect(&trap).is_none());
    assert!(trap.downcast_ref::<Other>().is_none());
    assert_eq!(trap.downcast_ref::<HostError>().unwrap().error, e);
    let soroban_wasmi::Error::Trap(trap) = into_vm(trap) else { panic!("wrong VM error") };
    assert_eq!(take(trap).unwrap().error.to_val().get_payload(), e.to_val().get_payload());
}

fn main() {
    let mut count = 0;
    for kind in ScErrorType::VARIANTS {
        for code in ScErrorCode::VARIANTS {
            check(Error::from_type_and_code(kind, code));
            count += 1;
        }
    }
    for code in [0, 10, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
        check(Error::from_contract_error(code));
        count += 1;
    }
    assert!(take(Trap::from(Other)).is_none());
    assert!(take(Trap::i32_exit(2)).is_none());
    assert!(take(Trap::new("other")).is_none());
    let vm_trap = Trap::from(TrapCode::OutOfFuel);
    assert!(matches!(inspect(&vm_trap), Some(TrapCode::OutOfFuel)));
    assert!(take(vm_trap).is_none());
    println!("host payloads {count}, distinct non-host-error cases 4");
}
