use soroban_env_host::xdr::{
    AccountId, HostFunction, InvokeContractArgs, PublicKey, ScError, ScVal, Uint256,
};
use soroban_env_host::{Host, TryFromVal, Val, VERSION};
use std::{env, error::Error, fs, process::ExitCode};

const USAGE: &str = "usage: soroban-host-oracle <wasm> <export> [<u64>...]";

fn report_error(error: ScError) {
    let kind = error.discriminant().name();
    let code = match error {
        ScError::Contract(code) => {
            println!(r#"{{"status":"error","kind":"{kind}","code":{code}}}"#);
            return;
        }
        ScError::WasmVm(code)
        | ScError::Context(code)
        | ScError::Storage(code)
        | ScError::Object(code)
        | ScError::Crypto(code)
        | ScError::Events(code)
        | ScError::Budget(code)
        | ScError::Value(code)
        | ScError::Auth(code) => code.name(),
    };
    println!(r#"{{"status":"error","kind":"{kind}","code":"{code}"}}"#);
}

fn run() -> Result<(), Box<dyn Error>> {
    let mut args = env::args_os().skip(1);
    let wasm_path = args.next().ok_or(USAGE)?;
    if wasm_path == "--version" && args.len() == 0 {
        let protocol = VERSION.interface.protocol;
        let revision = VERSION.rev;
        println!(r#"{{"protocol":{protocol},"host_revision":"{revision}"}}"#);
        return Ok(());
    }
    let export = args
        .next()
        .ok_or(USAGE)?
        .into_string()
        .map_err(|_| "export name must be UTF-8")?;
    let function_name = export
        .as_str()
        .try_into()
        .map_err(|_| "export name exceeds the ScSymbol length limit")?;
    let args = args
        .map(|arg| {
            arg.to_str()
                .and_then(|value| value.parse::<u64>().ok())
                .map(ScVal::U64)
                .ok_or_else(|| format!("expected a u64 argument, got {arg:?}"))
        })
        .collect::<Result<Vec<_>, _>>()?
        .try_into()?;
    let wasm = fs::read(wasm_path)?;

    let host = Host::test_host_with_recording_footprint();
    let deployer = AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([1; 32])));
    let address = host.register_test_contract_wasm_from_source_account(&wasm, deployer, [0; 32])?;
    let address = ScVal::try_from_val(&host, &Val::from(address))
        .map_err(|error| format!("could not read the registered contract address: {error:?}"))?;
    let ScVal::Address(contract_address) = address else {
        return Err("Wasm registration did not return a contract address".into());
    };
    let invocation = HostFunction::InvokeContract(InvokeContractArgs {
        contract_address,
        function_name,
        args,
    });
    match host.invoke_function(invocation) {
        Ok(ScVal::U64(value)) => println!(r#"{{"status":"ok","value":"{value}"}}"#),
        Ok(value) => return Err(format!("expected a u64 contract result, got {value:?}").into()),
        Err(error) => report_error(error.error.try_into()?),
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("soroban-host-oracle: {error}");
            ExitCode::FAILURE
        }
    }
}
