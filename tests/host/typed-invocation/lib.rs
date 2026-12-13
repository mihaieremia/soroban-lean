#![no_std]
use soroban_sdk::{
    contract, contracterror, contractimpl, symbol_short, vec, Address, Env, Error, IntoVal,
    InvokeError,
};

#[contracterror]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum Known {
    Declined = 17,
}

#[contract]
pub struct Probe;

#[contractimpl]
impl Probe {
    pub fn child(env: Env, n: u32) -> Result<u32, Error> {
        env.storage().persistent().set(&7u32, &n);
        if n == 17 || n == 23 {
            return Err(Error::from_contract_error(n));
        }
        Ok(n)
    }

    pub fn classify(env: Env, target: Address, n: u32) -> (u32, u32) {
        let args = vec![&env, n.into_val(&env)];
        let output = env.try_invoke_contract::<u32, Known>(&target, &symbol_short!("child"), args);
        match output {
            Ok(Ok(value)) => (0, value),
            Ok(Err(_)) => (1, 0),
            Err(Ok(Known::Declined)) => (2, 17),
            Err(Err(InvokeError::Contract(code))) => (3, code),
            Err(Err(InvokeError::Abort)) => (4, 0),
        }
    }

    pub fn mismatch(env: Env, target: Address, n: u32) -> bool {
        let args = vec![&env, n.into_val(&env)];
        matches!(
            env.try_invoke_contract::<bool, Known>(&target, &symbol_short!("child"), args),
            Ok(Err(_))
        )
    }

    pub fn direct(env: Env, target: Address, n: u32) -> u32 {
        env.invoke_contract(
            &target,
            &symbol_short!("child"),
            vec![&env, n.into_val(&env)],
        )
    }

    pub fn strict(env: Env, target: Address, n: u32) -> bool {
        env.invoke_contract(
            &target,
            &symbol_short!("child"),
            vec![&env, n.into_val(&env)],
        )
    }
}

#[cfg(test)]
fn verify(env: &Env, caller: Address, callee: Address) {
    let client = ProbeClient::new(env, &caller);
    let read = || env.as_contract(&callee, || env.storage().persistent().get::<_, u32>(&7u32));
    assert_eq!(client.direct(&callee, &8), 8);
    assert_eq!(read(), Some(8));
    assert_eq!(client.classify(&callee, &10), (0, 10));
    assert_eq!(read(), Some(10));
    assert_eq!(client.classify(&callee, &17), (2, 17));
    assert_eq!(read(), Some(10));
    assert_eq!(client.classify(&callee, &23), (3, 23));
    assert_eq!(read(), Some(10));
    assert!(client.mismatch(&callee, &12));
    assert_eq!(read(), Some(12));
    assert!(client.try_strict(&callee, &15).is_err());
    assert_eq!(read(), Some(12));
    assert_eq!(client.classify(&caller, &1), (4, 0));
    assert_eq!(read(), Some(12));
}

#[cfg(test)]
#[test]
fn native_invocation() {
    let env = Env::default();
    verify(&env, env.register(Probe, ()), env.register(Probe, ()));
}

#[cfg(test)]
#[test]
fn guest_invocation() {
    let env = Env::default();
    let wasm: &[u8] = include_bytes!("../fixture.wasm");
    verify(&env, env.register(wasm, ()), env.register(wasm, ()));
}
