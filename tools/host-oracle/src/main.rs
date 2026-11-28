mod delegated_auth;

use serde_json::{json, Value as JsonValue};
use soroban_env_host::xdr::{
    AccountId, ContractDataDurability, ContractEventBody, ContractEventType, ContractExecutable,
    ContractId, ContractIdPreimage, ContractIdPreimageFromAddress, CreateContractArgs,
    CreateContractArgsV2, Duration, Hash, HostFunction, Int128Parts, Int256Parts,
    InvokeContractArgs, MuxedContract, MuxedEd25519Account, PublicKey, ScAddress, ScError,
    ScErrorCode, ScMap, ScMapEntry, ScString, ScSymbol, ScVal, ScVec, SorobanAuthorizationEntry,
    SorobanAuthorizedFunction, SorobanAuthorizedInvocation, SorobanCredentials, TimePoint,
    UInt128Parts, UInt256Parts, Uint256, VecM,
};
use soroban_env_host::{
    AddressObject, Env, EnvBase, Host, HostError, StorageType, Symbol, TryFromVal, Val, VERSION,
};
use std::{
    env,
    error::Error,
    ffi::{OsStr, OsString},
    fmt::Display,
    fs,
    process::ExitCode,
};

const USAGE: &str = "usage: soroban-host-oracle <wasm> <export> [<u64>...]\n\
                    or: soroban-host-oracle --events <wasm> <export>:<u64>,... ...\n\
                    or: soroban-host-oracle --linked <caller-wasm> <callee-wasm> [--dependency <wasm>] ... [--seed <hex>] <export>@[<grants>@]<args> ...\n\
                    or: soroban-host-oracle --linked-sac <caller-wasm> <native|credit|credit-admin|credit-trust> <export>@[<grants>@]<args> ...\n\
                    or: soroban-host-oracle --lifecycle <driver-wasm> <operation>@<args> ...\n\
                    or: soroban-host-oracle --sequence <wasm> <export>:<u64>,... ...\n\
                    or: soroban-host-oracle --auth <wasm> <export> <source|other> <grant|-> [<u64>...]\n\
                    or: soroban-host-oracle --int256 <wasm> <export> [<type>:<value>...]\n\
                    or: soroban-host-oracle --prng <seed-hex> <wasm> <export> [<type>:<value>...]\n\
                    or: soroban-host-oracle --ledger <wasm> <export>@<grants>@<args> ...\n\
                    or: soroban-host-oracle --ledger-context <sequence> <timestamp> <max-entry-ttl> <network-id-hex> <contract-id-hex> <wasm> <export>...\n\
                    or: soroban-host-oracle --contract-ttl <wasm> <@ttl|export@args> ...\n\
                    or: soroban-host-oracle --executables <wasm> <export>@<args> ...\n\
                    or: soroban-host-oracle --delegated-auth <root-wasm> <checker-wasm> <case> ...\n\
                    or: soroban-host-oracle --storage-context\n\
                    or: soroban-host-oracle --version";

enum Step {
    Call { name: ScSymbol, args: VecM<ScVal> },
    InspectTtl { durability: StorageType, key: u64 },
}

enum LedgerStep {
    Call {
        invocation: InvokeContractArgs,
        grants: Vec<SorobanAuthorizationEntry>,
    },
    InspectTtl {
        durability: StorageType,
        key: ScVal,
    },
}

fn report_ok(value: u64) -> String {
    format!(r#"{{"status":"ok","value":"{value}"}}"#)
}

fn report_error(error: ScError) -> String {
    let kind = error.discriminant().name();
    let code = match error {
        ScError::Contract(code) => {
            return format!(r#"{{"status":"error","kind":"{kind}","code":{code}}}"#);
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
    format!(r#"{{"status":"error","kind":"{kind}","code":"{code}"}}"#)
}

fn parse_u64(arg: &OsStr) -> Result<u64, String> {
    arg.to_str()
        .and_then(|value| value.parse().ok())
        .ok_or_else(|| format!("expected a u64 argument, got {arg:?}"))
}

fn decode_hex(encoded: &str) -> Result<Vec<u8>, &'static str> {
    let pairs = encoded.as_bytes().chunks_exact(2);
    if !pairs.remainder().is_empty() {
        return Err("hex values must contain an even number of digits");
    }
    pairs
        .map(|pair| {
            let hi = char::from(pair[0])
                .to_digit(16)
                .ok_or("invalid hex digit")?;
            let lo = char::from(pair[1])
                .to_digit(16)
                .ok_or("invalid hex digit")?;
            Ok(((hi << 4) | lo) as u8)
        })
        .collect()
}

fn parse_wide(encoded: &str) -> Result<[u64; 4], &'static str> {
    if encoded.len() != 64 {
        return Err("256-bit values must contain exactly 64 hex digits");
    }
    let bytes = decode_hex(encoded)?;
    let mut parts = [0; 4];
    for (part, bytes) in parts.iter_mut().zip(bytes.chunks_exact(8)) {
        let mut word = [0; 8];
        word.copy_from_slice(bytes);
        *part = u64::from_be_bytes(word);
    }
    Ok(parts)
}

fn parse_sc_error(value: &str) -> Result<ScError, Box<dyn Error>> {
    let (kind, code) = value.split_once('/').ok_or("expected error kind/code")?;
    let kind: i32 = kind.parse()?;
    if kind == 0 {
        return Ok(ScError::Contract(code.parse()?));
    }
    let code = ScErrorCode::try_from(code.parse::<i32>()?)?;
    Ok(match kind {
        1 => ScError::WasmVm(code),
        2 => ScError::Context(code),
        3 => ScError::Storage(code),
        4 => ScError::Object(code),
        5 => ScError::Crypto(code),
        6 => ScError::Events(code),
        7 => ScError::Budget(code),
        8 => ScError::Value(code),
        9 => ScError::Auth(code),
        _ => return Err("unknown ScError type".into()),
    })
}

fn error_value(error: ScError) -> String {
    let kind = error.discriminant() as i32;
    let code = match error {
        ScError::Contract(code) => code,
        ScError::WasmVm(code)
        | ScError::Context(code)
        | ScError::Storage(code)
        | ScError::Object(code)
        | ScError::Crypto(code)
        | ScError::Events(code)
        | ScError::Budget(code)
        | ScError::Value(code)
        | ScError::Auth(code) => code as u32,
    };
    format!("{kind}/{code}")
}

fn parse_typed_arg(arg: &OsStr) -> Result<ScVal, Box<dyn Error>> {
    let (kind, value) = arg
        .to_str()
        .and_then(|arg| arg.split_once(':'))
        .ok_or("expected a typed argument in the form <type>:<value>")?;
    Ok(match kind {
        "void" if value.is_empty() => ScVal::Void,
        "bool" => ScVal::Bool(value.parse()?),
        "vec" => {
            let items: Vec<String> = serde_json::from_str(value)?;
            let items = items
                .iter()
                .map(|item| parse_typed_arg(OsStr::new(item)))
                .collect::<Result<Vec<_>, _>>()?;
            ScVal::Vec(Some(ScVec(items.try_into()?)))
        }
        "map" => {
            let entries: Vec<[String; 2]> = serde_json::from_str(value)?;
            let entries = entries
                .iter()
                .map(|[key, val]| {
                    Ok(ScMapEntry {
                        key: parse_typed_arg(OsStr::new(key))?,
                        val: parse_typed_arg(OsStr::new(val))?,
                    })
                })
                .collect::<Result<Vec<_>, Box<dyn Error>>>()?;
            ScVal::Map(Some(ScMap(entries.try_into()?)))
        }
        "symbol" => {
            if !value
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
            {
                return Err("expected a symbol with ASCII letters, digits, or underscores".into());
            }
            ScVal::Symbol(
                value
                    .try_into()
                    .map_err(|_| "symbol exceeds the ScSymbol length limit")?,
            )
        }
        "u32" => ScVal::U32(value.parse()?),
        "i32" => ScVal::I32(value.parse()?),
        "error" => ScVal::Error(parse_sc_error(value)?),
        "u64" => ScVal::U64(value.parse()?),
        "i64" => ScVal::I64(value.parse()?),
        "u128" => {
            let value: u128 = value.parse()?;
            ScVal::U128(UInt128Parts {
                hi: (value >> 64) as u64,
                lo: value as u64,
            })
        }
        "i128" => {
            let value: i128 = value.parse()?;
            ScVal::I128(Int128Parts {
                hi: (value >> 64) as i64,
                lo: value as u64,
            })
        }
        "timepoint" => ScVal::Timepoint(TimePoint(value.parse()?)),
        "duration" => ScVal::Duration(Duration(value.parse()?)),
        "u256" => {
            let [hi_hi, hi_lo, lo_hi, lo_lo] = parse_wide(value)?;
            ScVal::U256(UInt256Parts {
                hi_hi,
                hi_lo,
                lo_hi,
                lo_lo,
            })
        }
        "i256" => {
            let [hi_hi, hi_lo, lo_hi, lo_lo] = parse_wide(value)?;
            ScVal::I256(Int256Parts {
                hi_hi: hi_hi as i64,
                hi_lo,
                lo_hi,
                lo_lo,
            })
        }
        "address" | "contract-address" => {
            let bytes = decode_hex(value)?
                .try_into()
                .map_err(|_| "expected a 32-byte address")?;
            ScVal::Address(if kind == "address" {
                ScAddress::Account(AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(bytes))))
            } else {
                ScAddress::Contract(ContractId(Hash(bytes)))
            })
        }
        "muxed-account" | "muxed-contract" => {
            let (address, id) = value.split_once(':').ok_or("expected <address hex>:<id>")?;
            let bytes = decode_hex(address)?
                .try_into()
                .map_err(|_| "expected a 32-byte address")?;
            let id = id.parse()?;
            ScVal::Address(if kind == "muxed-account" {
                ScAddress::MuxedAccount(MuxedEd25519Account {
                    id,
                    ed25519: Uint256(bytes),
                })
            } else {
                ScAddress::MuxedContract(MuxedContract {
                    id,
                    contract_id: ContractId(Hash(bytes)),
                })
            })
        }
        "bytes" => ScVal::Bytes(decode_hex(value)?.try_into()?),
        "string" => ScVal::String(ScString(decode_hex(value)?.try_into()?)),
        "executable-tag" => ScVal::ExecutableTag(decode_hex(value)?.try_into()?),
        _ => return Err(format!("unsupported argument type {kind:?}").into()),
    })
}

fn encode_hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut hex = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        hex.push(char::from(DIGITS[(byte >> 4) as usize]));
        hex.push(char::from(DIGITS[(byte & 0xf) as usize]));
    }
    hex
}

fn typed_scalar(kind: &str, value: impl Display) -> JsonValue {
    json!({"type": kind, "value": value.to_string()})
}

fn typed_value(value: ScVal) -> Result<JsonValue, Box<dyn Error>> {
    Ok(match value {
        ScVal::Void => typed_scalar("void", ""),
        ScVal::Bool(value) => typed_scalar("bool", value),
        ScVal::Vec(Some(ScVec(items))) => {
            let values = items
                .into_iter()
                .map(typed_value)
                .collect::<Result<Vec<_>, _>>()?;
            json!({"type": "vec", "value": values})
        }
        ScVal::Map(Some(ScMap(entries))) => {
            let values = entries
                .into_iter()
                .map(|entry| Ok([typed_value(entry.key)?, typed_value(entry.val)?]))
                .collect::<Result<Vec<_>, Box<dyn Error>>>()?;
            json!({"type": "map", "value": values})
        }
        ScVal::Symbol(symbol) => typed_scalar("symbol", std::str::from_utf8(symbol.as_slice())?),
        ScVal::U32(value) => typed_scalar("u32", value),
        ScVal::I32(value) => typed_scalar("i32", value),
        ScVal::Error(value) => typed_scalar("error", error_value(value)),
        ScVal::U64(value) => typed_scalar("u64", value),
        ScVal::I64(value) => typed_scalar("i64", value),
        ScVal::U128(UInt128Parts { hi, lo }) => {
            typed_scalar("u128", (u128::from(hi) << 64) | u128::from(lo))
        }
        ScVal::I128(Int128Parts { hi, lo }) => {
            typed_scalar("i128", (i128::from(hi) << 64) | i128::from(lo))
        }
        ScVal::Timepoint(TimePoint(value)) => typed_scalar("timepoint", value),
        ScVal::Duration(Duration(value)) => typed_scalar("duration", value),
        ScVal::U256(UInt256Parts {
            hi_hi,
            hi_lo,
            lo_hi,
            lo_lo,
        }) => typed_scalar(
            "u256",
            format_args!("{hi_hi:016x}{hi_lo:016x}{lo_hi:016x}{lo_lo:016x}"),
        ),
        ScVal::I256(Int256Parts {
            hi_hi,
            hi_lo,
            lo_hi,
            lo_lo,
        }) => typed_scalar(
            "i256",
            format_args!("{hi_hi:016x}{hi_lo:016x}{lo_hi:016x}{lo_lo:016x}"),
        ),
        ScVal::Address(ScAddress::Account(AccountId(PublicKey::PublicKeyTypeEd25519(
            Uint256(id),
        )))) => typed_scalar("address", encode_hex(&id)),
        ScVal::Address(ScAddress::Contract(ContractId(Hash(id)))) => {
            typed_scalar("contract-address", encode_hex(&id))
        }
        ScVal::Address(ScAddress::MuxedAccount(MuxedEd25519Account {
            id,
            ed25519: Uint256(bytes),
        })) => typed_scalar("muxed-account", format_args!("{}:{id}", encode_hex(&bytes))),
        ScVal::Address(ScAddress::MuxedContract(MuxedContract {
            id,
            contract_id: ContractId(Hash(bytes)),
        })) => typed_scalar(
            "muxed-contract",
            format_args!("{}:{id}", encode_hex(&bytes)),
        ),
        ScVal::Bytes(bytes) => typed_scalar("bytes", encode_hex(bytes.as_ref())),
        ScVal::String(string) => typed_scalar("string", encode_hex(string.as_slice())),
        ScVal::ExecutableTag(tag) => typed_scalar("executable-tag", encode_hex(tag.as_slice())),
        _ => return Err(format!("unsupported typed result {value:?}").into()),
    })
}

fn function_name(name: &str) -> Result<ScSymbol, Box<dyn Error>> {
    name.try_into()
        .map_err(|_| "export name exceeds the ScSymbol length limit".into())
}

fn contract_call(name: &str, args: Vec<ScVal>) -> Result<Step, Box<dyn Error>> {
    Ok(Step::Call {
        name: function_name(name)?,
        args: args.try_into()?,
    })
}

fn parse_step(step: &OsStr) -> Result<Step, Box<dyn Error>> {
    let raw = step.to_str().ok_or("sequence steps must be UTF-8")?;
    let (name, args) = raw.split_once(':').ok_or("expected <export>:<u64>,...")?;
    if name.is_empty() {
        return Err("sequence steps require an export or @ttl".into());
    }
    let args = if args.is_empty() {
        Vec::new()
    } else {
        args.split(',')
            .map(|value| parse_u64(OsStr::new(value)))
            .collect::<Result<Vec<_>, _>>()?
    };
    if name == "@ttl" {
        let [durability, key] = args.as_slice() else {
            return Err("expected @ttl:<durability>,<key>".into());
        };
        let durability = match durability {
            0 => StorageType::Temporary,
            1 => StorageType::Persistent,
            _ => return Err("@ttl durability must be 0 (temporary) or 1 (persistent)".into()),
        };
        return Ok(Step::InspectTtl {
            durability,
            key: *key,
        });
    }
    contract_call(name, args.into_iter().map(ScVal::U64).collect())
}

fn fixture_account(byte: u8) -> AccountId {
    AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([byte; 32])))
}

fn account_arg(name: &str) -> Result<ScVal, Box<dyn Error>> {
    let byte = match name {
        "source" => 1,
        "other" => 2,
        _ => return Err("account argument must be source or other".into()),
    };
    Ok(ScVal::Address(ScAddress::Account(fixture_account(byte))))
}

fn authorization_entries(
    address: &ScAddress,
    grants: &str,
) -> Result<Vec<SorobanAuthorizationEntry>, Box<dyn Error>> {
    if grants == "-" {
        return Ok(Vec::new());
    }
    grants
        .split('|')
        .map(|grant| authorization_entry(address, grant))
        .collect()
}

fn authorization_entry(
    address: &ScAddress,
    grant: &str,
) -> Result<SorobanAuthorizationEntry, Box<dyn Error>> {
    let (name, raw_args) = grant
        .split_once(':')
        .ok_or("grant must be - or <function>:<argument>,...")?;
    if name.is_empty() {
        return Err("grant requires an authorized function name".into());
    }
    let args = if raw_args.is_empty() {
        Vec::new()
    } else {
        raw_args
            .split(',')
            .map(|arg| match arg {
                "source" | "other" => account_arg(arg),
                _ => Ok(ScVal::U64(parse_u64(OsStr::new(arg))?)),
            })
            .collect::<Result<_, Box<dyn Error>>>()?
    };
    Ok(source_account_entry(
        address,
        function_name(name)?,
        args.try_into()?,
    ))
}

fn source_account_entry(
    address: &ScAddress,
    function_name: ScSymbol,
    args: VecM<ScVal>,
) -> SorobanAuthorizationEntry {
    SorobanAuthorizationEntry {
        credentials: SorobanCredentials::SourceAccount,
        root_invocation: SorobanAuthorizedInvocation {
            function: SorobanAuthorizedFunction::ContractFn(InvokeContractArgs {
                contract_address: address.clone(),
                function_name,
                args,
            }),
            sub_invocations: VecM::default(),
        },
    }
}

fn parse_ledger_arg(arg: &str) -> Result<ScVal, Box<dyn Error>> {
    match arg.strip_prefix("address:") {
        Some(account @ ("source" | "other")) => account_arg(account),
        _ => parse_typed_arg(OsStr::new(arg)),
    }
}

fn parse_ledger_args(args: &str) -> Result<VecM<ScVal>, Box<dyn Error>> {
    if args.is_empty() {
        return Ok(VecM::default());
    }
    let values = args
        .split(',')
        .map(parse_ledger_arg)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(values.try_into()?)
}

fn parse_ledger_step(address: &ScAddress, step: &OsStr) -> Result<LedgerStep, Box<dyn Error>> {
    let step = step.to_str().ok_or("ledger steps must be UTF-8")?;
    if let Some(probe) = step.strip_prefix("@ttl@") {
        let (durability, key) = probe
            .split_once('@')
            .ok_or("expected @ttl@<durability>@<key>")?;
        let durability = match durability {
            "temporary" => StorageType::Temporary,
            "persistent" => StorageType::Persistent,
            _ => return Err("TTL observations require temporary or persistent durability".into()),
        };
        return Ok(LedgerStep::InspectTtl {
            durability,
            key: parse_ledger_arg(key)?,
        });
    }
    let mut fields = step.split('@');
    let (Some(name), Some(grants), Some(args), None) =
        (fields.next(), fields.next(), fields.next(), fields.next())
    else {
        return Err("expected <export>@<grants>@<args>".into());
    };
    if name.is_empty() {
        return Err("ledger steps require an export name".into());
    }
    let invocation = InvokeContractArgs {
        contract_address: address.clone(),
        function_name: function_name(name)?,
        args: parse_ledger_args(args)?,
    };
    let grants = if grants == "-" {
        Vec::new()
    } else {
        grants
            .split('|')
            .map(|grant| {
                let (name, args) = grant
                    .split_once('=')
                    .ok_or("ledger grants require <function>=<args>")?;
                if name.is_empty() {
                    return Err("ledger grants require a function name".into());
                }
                Ok(source_account_entry(
                    address,
                    function_name(name)?,
                    parse_ledger_args(args)?,
                ))
            })
            .collect::<Result<_, Box<dyn Error>>>()?
    };
    Ok(LedgerStep::Call { invocation, grants })
}

fn register(host: &Host, wasm_path: &OsStr) -> Result<ScAddress, Box<dyn Error>> {
    register_with_salt(host, wasm_path, [0; 32])
}

fn register_with_salt(
    host: &Host,
    wasm_path: &OsStr,
    salt: [u8; 32],
) -> Result<ScAddress, Box<dyn Error>> {
    let wasm = fs::read(wasm_path)?;
    let deployer = fixture_account(1);
    let address = host.register_test_contract_wasm_from_source_account(&wasm, deployer, salt)?;
    let address = ScVal::try_from_val(host, &Val::from(address))
        .map_err(|error| format!("could not read the registered contract address: {error:?}"))?;
    let ScVal::Address(contract_address @ ScAddress::Contract(_)) = address else {
        return Err("Wasm registration did not return a contract address".into());
    };
    Ok(contract_address)
}

fn observe_live_until(
    host: &Host,
    address: &ScAddress,
    durability: StorageType,
    key: &ScVal,
) -> Result<Result<u32, HostError>, Box<dyn Error>> {
    let ScAddress::Contract(id) = address else {
        return Err("TTL observation requires a contract address".into());
    };
    let key = Val::try_from_val(host, key)
        .map_err(|error| format!("could not encode TTL key: {error:?}"))?;
    let name = Symbol::try_from_small_str("ttlprobe")
        .map_err(|error| format!("could not encode TTL probe name: {error:?}"))?;
    let mut ttl = 0;
    let result = host.with_test_contract_frame(id.clone(), name, || {
        ttl = host.get_contract_data_live_until_ledger(key, durability)?;
        Ok(Val::VOID.into())
    });
    Ok(result.map(|_| ttl))
}

fn execute_step(host: &Host, address: &ScAddress, step: Step) -> Result<String, Box<dyn Error>> {
    let result = match step {
        Step::Call { name, args } => {
            let invocation = HostFunction::InvokeContract(InvokeContractArgs {
                contract_address: address.clone(),
                function_name: name,
                args,
            });
            match host.invoke_function(invocation) {
                Ok(ScVal::U64(value)) => Ok(value),
                Ok(value) => {
                    return Err(format!("expected a u64 contract result, got {value:?}").into());
                }
                Err(error) => Err(error),
            }
        }
        Step::InspectTtl { durability, key } => {
            observe_live_until(host, address, durability, &ScVal::U64(key))?.map(u64::from)
        }
    };
    match result {
        Ok(value) => Ok(report_ok(value)),
        Err(error) => Ok(report_error(error.error.try_into()?)),
    }
}

fn report_storage_context(host: &Host) -> Result<(), Box<dyn Error>> {
    let ledger = host.with_ledger_info(|ledger| Ok(ledger.clone()))?;
    let sequence = ledger.sequence_number;
    let temp_min = ledger
        .min_live_until_ledger_checked(ContractDataDurability::Temporary)
        .ok_or("temporary live-until overflows")?;
    let persistent_min = ledger
        .min_live_until_ledger_checked(ContractDataDurability::Persistent)
        .ok_or("persistent live-until overflows")?;
    let max = ledger
        .max_live_until_ledger_checked()
        .ok_or("maximum live-until overflows")?;
    println!(
        concat!(
            r#"{{"ledger_sequence":{sequence},"temporary_min_live_until":{temp_min},"#,
            r#""persistent_min_live_until":{persistent_min},"max_live_until":{max}}}"#
        ),
        sequence = sequence,
        temp_min = temp_min,
        persistent_min = persistent_min,
        max = max,
    );
    Ok(())
}

fn run_auth(host: &Host, mut args: impl Iterator<Item = OsString>) -> Result<(), Box<dyn Error>> {
    let wasm_path = args.next().ok_or(USAGE)?;
    let export = args.next().ok_or(USAGE)?;
    let export = export.to_str().ok_or("export name must be UTF-8")?;
    let who = args.next().ok_or(USAGE)?;
    let who = account_arg(who.to_str().ok_or("account argument must be UTF-8")?)?;
    let grant = args.next().ok_or(USAGE)?;
    let grant = grant.to_str().ok_or("grant must be UTF-8")?;
    let mut params = vec![who];
    for arg in args {
        params.push(ScVal::U64(parse_u64(&arg)?));
    }
    let step = contract_call(export, params)?;
    let address = register(host, &wasm_path)?;
    host.set_source_account(fixture_account(1))?;
    host.set_authorization_entries(authorization_entries(&address, grant)?)?;
    println!("{}", execute_step(host, &address, step)?);
    Ok(())
}

fn run_int256(host: &Host, mut args: impl Iterator<Item = OsString>) -> Result<(), Box<dyn Error>> {
    let wasm_path = args.next().ok_or(USAGE)?;
    let export = args.next().ok_or(USAGE)?;
    let export = export.to_str().ok_or("export name must be UTF-8")?;
    let args = args
        .map(|arg| parse_typed_arg(&arg))
        .collect::<Result<Vec<_>, _>>()?;
    let function_name = function_name(export)?;
    let contract_address = register(host, &wasm_path)?;
    let report = invoke_typed(
        host,
        InvokeContractArgs {
            contract_address,
            function_name,
            args: args.try_into()?,
        },
    )?;
    println!("{report}");
    Ok(())
}

fn invoke_typed(host: &Host, invocation: InvokeContractArgs) -> Result<String, Box<dyn Error>> {
    invoke_host_function(host, HostFunction::InvokeContract(invocation))
}

fn invoke_host_function(host: &Host, invocation: HostFunction) -> Result<String, Box<dyn Error>> {
    match host.invoke_function(invocation) {
        Ok(value) => {
            let mut value = typed_value(value)?;
            value["status"] = JsonValue::from("ok");
            Ok(value.to_string())
        }
        Err(error) => Ok(report_error(error.error.try_into()?)),
    }
}

fn run_events(
    host: &Host,
    mut args: impl ExactSizeIterator<Item = OsString>,
) -> Result<(), Box<dyn Error>> {
    let wasm_path = args.next().ok_or(USAGE)?;
    if args.len() == 0 {
        return Err(USAGE.into());
    }
    let steps = args
        .map(|arg| parse_step(&arg))
        .collect::<Result<Vec<_>, _>>()?;
    host.enable_debug()?;
    let address = register(host, &wasm_path)?;
    print_event_results(
        host,
        address,
        steps.into_iter().map(|step| (step, None)),
        None,
    )
}

fn linked_address<'a>(addresses: &'a [(String, ScAddress)], target: &str) -> Option<&'a ScAddress> {
    addresses
        .iter()
        .find(|(alias, _)| alias == target)
        .map(|(_, address)| address)
}

fn parse_linked_arg(arg: &str, addresses: &[(String, ScAddress)]) -> Result<ScVal, Box<dyn Error>> {
    match linked_address(addresses, arg) {
        Some(address) => Ok(ScVal::Address(address.clone())),
        None => parse_ledger_arg(arg),
    }
}

fn parse_linked_grant(
    grant: &JsonValue,
    addresses: &[(String, ScAddress)],
    depth: usize,
) -> Result<SorobanAuthorizedInvocation, Box<dyn Error>> {
    if depth == 0 {
        return Err("grant tree exceeds 64 frames".into());
    }
    let address = grant["target"]
        .as_str()
        .and_then(|target| linked_address(addresses, target))
        .ok_or("unknown linked grant target")?;
    let name = grant["function"]
        .as_str()
        .filter(|name| !name.is_empty())
        .ok_or("grant function must be a nonempty string")?;
    let args = grant["args"]
        .as_array()
        .ok_or("grant args must be an array")?
        .iter()
        .map(|value| {
            let arg = value.as_str().ok_or("grant arguments must be strings")?;
            parse_linked_arg(arg, addresses)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let children = grant["children"]
        .as_array()
        .ok_or("grant children must be an array")?
        .iter()
        .map(|child| parse_linked_grant(child, addresses, depth - 1))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(SorobanAuthorizedInvocation {
        function: SorobanAuthorizedFunction::ContractFn(InvokeContractArgs {
            contract_address: address.clone(),
            function_name: function_name(name)?,
            args: args.try_into()?,
        }),
        sub_invocations: children.try_into()?,
    })
}

fn run_linked(
    host: &Host,
    mut args: impl ExactSizeIterator<Item = OsString>,
) -> Result<(), Box<dyn Error>> {
    let caller_wasm = args.next().ok_or(USAGE)?;
    let callee_wasm = args.next().ok_or(USAGE)?;
    if args.len() == 0 {
        return Err(USAGE.into());
    }
    host.enable_debug()?;
    let caller = register(host, &caller_wasm)?;
    let callee = register_with_salt(host, &callee_wasm, [1; 32])?;
    let mut args = args.peekable();
    let mut addresses = vec![("self".into(), caller.clone()), ("callee".into(), callee)];
    let mut seed = None;
    while let Some(option) = args.peek().and_then(|arg| arg.to_str()) {
        match option {
            "--dependency" => {
                args.next();
                let wasm = args.next().ok_or("dependency requires a Wasm file")?;
                let index =
                    u8::try_from(addresses.len()).map_err(|_| "too many linked dependencies")?;
                addresses.push((
                    format!("dep{index}"),
                    register_with_salt(host, &wasm, [index; 32])?,
                ));
            }
            "--seed" => {
                args.next();
                if seed.is_some() {
                    return Err("expected one --seed".into());
                }
                let value = args.next().ok_or("seed requires 32 bytes of hex")?;
                seed = Some(parse_hash(value.to_str().ok_or("seed must be UTF-8")?)?);
            }
            _ => break,
        }
    }
    run_linked_steps(host, caller, &addresses, args, seed, fixture_account(1))
}

fn run_linked_steps(
    host: &Host,
    caller: ScAddress,
    addresses: &[(String, ScAddress)],
    args: impl ExactSizeIterator<Item = OsString>,
    seed: Option<[u8; 32]>,
    source: AccountId,
) -> Result<(), Box<dyn Error>> {
    if args.len() == 0 {
        return Err(USAGE.into());
    }
    host.set_source_account(source)?;
    let steps = args
        .map(|step| {
            let step = step.to_str().ok_or("linked steps must be UTF-8")?;
            let mut fields = step.split('@');
            let export = fields.next().ok_or("missing export")?;
            let field = fields.next().ok_or("expected <export>@[<grants>@]<args>")?;
            let (grants, args) = match (fields.next(), fields.next()) {
                (None, None) => (Vec::new(), field),
                (Some(args), None) => {
                    let grants: Vec<JsonValue> = serde_json::from_str(field)?;
                    let entries = grants
                        .iter()
                        .map(|grant| {
                            Ok(SorobanAuthorizationEntry {
                                credentials: SorobanCredentials::SourceAccount,
                                root_invocation: parse_linked_grant(grant, addresses, 64)?,
                            })
                        })
                        .collect::<Result<Vec<_>, Box<dyn Error>>>()?;
                    (entries, args)
                }
                _ => return Err("expected <export>@[<grants>@]<args>".into()),
            };
            let values = if args.is_empty() {
                Vec::new()
            } else {
                args.split(',')
                    .map(|arg| parse_linked_arg(arg, addresses))
                    .collect::<Result<Vec<_>, _>>()?
            };
            Ok((contract_call(export, values)?, Some(grants)))
        })
        .collect::<Result<Vec<_>, Box<dyn Error>>>()?;
    print_event_results(host, caller, steps.into_iter(), seed)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SacFixture {
    Native,
    Credit,
    CreditAdmin,
    CreditTrust,
}

fn run_linked_sac(
    host: &Host,
    mut args: impl ExactSizeIterator<Item = OsString>,
) -> Result<(), Box<dyn Error>> {
    use soroban_env_host::xdr::{AlphaNum4, Asset, AssetCode4, WriteXdr};

    let caller_wasm = args.next().ok_or(USAGE)?;
    let asset_mode = args.next().ok_or(USAGE)?;
    let issuer = fixture_account(3);
    let fixture = match asset_mode.to_str() {
        Some("native") => SacFixture::Native,
        Some("credit") => SacFixture::Credit,
        Some("credit-admin") => SacFixture::CreditAdmin,
        Some("credit-trust") => SacFixture::CreditTrust,
        _ => {
            return Err(
                "expected native, credit, credit-admin, or credit-trust as asset mode".into(),
            )
        }
    };
    let asset = if fixture == SacFixture::Native {
        Asset::Native
    } else {
        Asset::CreditAlphanum4(AlphaNum4 {
            asset_code: AssetCode4(*b"DEMO"),
            issuer: issuer.clone(),
        })
    };
    let mut ledger = host.with_ledger_info(|info| Ok(info.clone()))?;
    ledger.base_reserve = 10;
    if fixture == SacFixture::CreditTrust {
        ledger.sequence_number = 10;
    }
    host.set_ledger_info(ledger)?;
    seed_sac_classic_ledger(host, &asset, fixture)?;

    host.enable_debug()?;
    let caller = register(host, &caller_wasm)?;
    let asset_was_created = host.create_asset_contract(
        host.bytes_new_from_slice(&asset.to_xdr(soroban_env_host::DEFAULT_XDR_RW_LIMITS)?)?,
    )?;
    let ScVal::Address(asset_address @ ScAddress::Contract(_)) =
        ScVal::try_from_val(host, &asset_was_created.to_val())
            .map_err(|_| "invalid fixture asset address")?
    else {
        return Err("expected a contract address for the fixture asset".into());
    };
    if fixture == SacFixture::CreditTrust {
        seed_sac_expired_allowance(host, &asset_address, &caller)?;
    }
    let mut addresses = vec![
        ("self".into(), caller.clone()),
        ("asset".into(), asset_address),
    ];
    if matches!(asset, Asset::CreditAlphanum4(_)) {
        addresses.push(("issuer".into(), ScAddress::Account(issuer)));
    }
    let source = fixture_account(if fixture == SacFixture::CreditAdmin {
        3
    } else {
        1
    });
    run_linked_steps(host, caller, &addresses, args, None, source)
}

fn seed_sac_classic_ledger(
    host: &Host,
    asset: &soroban_env_host::xdr::Asset,
    fixture: SacFixture,
) -> Result<(), HostError> {
    use soroban_env_host::xdr::{
        AccountEntry, AccountEntryExt, AccountFlags, Asset, LedgerEntry, LedgerEntryData,
        LedgerEntryExt, LedgerKey, LedgerKeyAccount, LedgerKeyTrustLine, SequenceNumber,
        Thresholds, TrustLineAsset, TrustLineEntry, TrustLineEntryExt, TrustLineFlags,
    };
    use std::rc::Rc;

    let add_entry = |key, data| {
        host.add_ledger_entry(
            &Rc::new(key),
            &Rc::new(LedgerEntry {
                last_modified_ledger_seq: 0,
                data,
                ext: LedgerEntryExt::V0,
            }),
            None,
        )
    };
    let credit = matches!(asset, Asset::CreditAlphanum4(_));
    for (id, balance) in [(1, 1000), (2, 200), (3, 1000), (4, 100)] {
        if !credit && id >= 3 {
            break;
        }
        let account_id = fixture_account(id);
        add_entry(
            LedgerKey::Account(LedgerKeyAccount {
                account_id: account_id.clone(),
            }),
            LedgerEntryData::Account(AccountEntry {
                account_id,
                balance,
                seq_num: SequenceNumber(0),
                num_sub_entries: 0,
                inflation_dest: None,
                flags: if fixture == SacFixture::CreditAdmin && id == 3 {
                    AccountFlags::RevocableFlag as u32 | AccountFlags::ClawbackEnabledFlag as u32
                } else {
                    0
                },
                home_domain: Default::default(),
                thresholds: Thresholds([1, 0, 0, 0]),
                signers: Default::default(),
                ext: AccountEntryExt::V0,
            }),
        )?;
    }
    if let Asset::CreditAlphanum4(credit) = asset {
        let asset = TrustLineAsset::CreditAlphanum4(credit.clone());
        for (id, balance, limit, flags) in [(1, 500, 1000, 1), (2, 200, 220, 1), (4, 5, 100, 0)] {
            if fixture == SacFixture::CreditTrust && id == 1 {
                continue;
            }
            let account_id = fixture_account(id);
            add_entry(
                LedgerKey::Trustline(LedgerKeyTrustLine {
                    account_id: account_id.clone(),
                    asset: asset.clone(),
                }),
                LedgerEntryData::Trustline(TrustLineEntry {
                    account_id,
                    asset: asset.clone(),
                    balance,
                    limit,
                    flags: if fixture == SacFixture::CreditAdmin {
                        flags | TrustLineFlags::TrustlineClawbackEnabledFlag as u32
                    } else {
                        flags
                    },
                    ext: TrustLineEntryExt::V0,
                }),
            )?;
        }
    }
    Ok(())
}

fn seed_sac_expired_allowance(
    host: &Host,
    asset: &ScAddress,
    spender: &ScAddress,
) -> Result<(), Box<dyn Error>> {
    use soroban_env_host::xdr::{
        ContractDataEntry, ExtensionPoint, LedgerEntry, LedgerEntryData, LedgerEntryExt, LedgerKey,
        LedgerKeyContractData,
    };
    use std::rc::Rc;

    let key = ScVal::Vec(Some(ScVec(
        vec![
            ScVal::Symbol(function_name("Allowance")?),
            ScVal::Map(Some(ScMap(
                vec![
                    ScMapEntry {
                        key: ScVal::Symbol(function_name("from")?),
                        val: ScVal::Address(ScAddress::Account(fixture_account(2))),
                    },
                    ScMapEntry {
                        key: ScVal::Symbol(function_name("spender")?),
                        val: ScVal::Address(spender.clone()),
                    },
                ]
                .try_into()?,
            ))),
        ]
        .try_into()?,
    )));
    let val = ScVal::Map(Some(ScMap(
        vec![
            ScMapEntry {
                key: ScVal::Symbol(function_name("amount")?),
                val: ScVal::I128(Int128Parts { hi: 0, lo: 15 }),
            },
            ScMapEntry {
                key: ScVal::Symbol(function_name("live_until_ledger")?),
                val: ScVal::U32(5),
            },
        ]
        .try_into()?,
    )));
    let durability = ContractDataDurability::Temporary;
    host.add_ledger_entry(
        &Rc::new(LedgerKey::ContractData(LedgerKeyContractData {
            contract: asset.clone(),
            key: key.clone(),
            durability,
        })),
        &Rc::new(LedgerEntry {
            last_modified_ledger_seq: 0,
            data: LedgerEntryData::ContractData(ContractDataEntry {
                ext: ExtensionPoint::V0,
                contract: asset.clone(),
                key,
                durability,
                val,
            }),
            ext: LedgerEntryExt::V0,
        }),
        Some(100),
    )?;
    Ok(())
}

fn print_event_results(
    host: &Host,
    address: ScAddress,
    steps: impl ExactSizeIterator<Item = (Step, Option<Vec<SorobanAuthorizationEntry>>)>,
    seed: Option<[u8; 32]>,
) -> Result<(), Box<dyn Error>> {
    let functions = steps.map(|(step, grants)| {
        let Step::Call { name, args } = step else {
            return Err("event steps must be contract calls".into());
        };
        Ok((
            HostFunction::InvokeContract(InvokeContractArgs {
                contract_address: address.clone(),
                function_name: name,
                args,
            }),
            grants,
        ))
    });
    print_host_function_results(host, functions, seed)
}

type AuthorizedHostFunction = (HostFunction, Option<Vec<SorobanAuthorizationEntry>>);

fn print_host_function_results(
    host: &Host,
    steps: impl ExactSizeIterator<Item = Result<AuthorizedHostFunction, Box<dyn Error>>>,
    seed: Option<[u8; 32]>,
) -> Result<(), Box<dyn Error>> {
    let mut first_event = host.get_events()?.0.len();
    let mut results = Vec::with_capacity(steps.len());
    for step in steps {
        let (invocation, grants) = step?;
        if let Some(grants) = grants {
            host.set_authorization_entries(grants)?;
        }
        if let Some(seed) = seed {
            host.set_base_prng_seed(seed)?;
        }
        let result: JsonValue = serde_json::from_str(&invoke_host_function(host, invocation)?)?;
        let recorded = host.get_events()?.0;
        let mut events = Vec::new();
        if result["status"] == "ok" {
            for record in &recorded[first_event..] {
                if record.failed_call {
                    continue;
                }
                let kind = match record.event.type_ {
                    ContractEventType::Contract => "contract",
                    ContractEventType::System => "system",
                    ContractEventType::Diagnostic => continue,
                };
                let contract_id = record
                    .event
                    .contract_id
                    .as_ref()
                    .map(|ContractId(Hash(id))| encode_hex(id));
                let ContractEventBody::V0(body) = &record.event.body;
                let topics = body
                    .topics
                    .iter()
                    .cloned()
                    .map(typed_value)
                    .collect::<Result<Vec<_>, _>>()?;
                let data = typed_value(body.data.clone())?;
                events.push(json!({
                    "type": kind,
                    "contract_id": contract_id,
                    "topics": topics,
                    "data": data,
                }));
            }
        }
        first_event = recorded.len();
        results.push(json!({ "result": result, "events": events }));
    }
    println!("{}", JsonValue::Array(results));
    Ok(())
}

fn parse_lifecycle_step(
    step: &OsStr,
    driver: &ScAddress,
    source: &AccountId,
) -> Result<AuthorizedHostFunction, Box<dyn Error>> {
    let (operation, args) = step
        .to_str()
        .ok_or("lifecycle steps must be UTF-8")?
        .split_once('@')
        .ok_or("expected <operation>@<args>")?;
    let addresses = [("self".into(), driver.clone())];
    let mut grants = Vec::new();
    let function = match operation {
        "upload" => HostFunction::UploadContractWasm(decode_hex(args)?.try_into()?),
        "create" | "create-v2" => {
            let fields = args.split(',').collect::<Vec<_>>();
            let [salt, hash, auth, constructor_args @ ..] = fields.as_slice() else {
                return Err("expected <salt>,<hash>,<auth|noauth>[,<constructor args>]".into());
            };
            let authorize = match *auth {
                "auth" => true,
                "noauth" => false,
                _ => return Err("expected auth or noauth for create".into()),
            };
            let contract_id_preimage = ContractIdPreimage::Address(ContractIdPreimageFromAddress {
                address: ScAddress::Account(source.clone()),
                salt: Uint256(parse_hash(salt)?),
            });
            let executable = ContractExecutable::Wasm(Hash(parse_hash(hash)?));
            let (function, authorized) = if operation == "create" {
                if !constructor_args.is_empty() {
                    return Err("CreateContract has no constructor argument field".into());
                }
                let args = CreateContractArgs {
                    contract_id_preimage,
                    executable,
                };
                (
                    HostFunction::CreateContract(args.clone()),
                    SorobanAuthorizedFunction::CreateContractHostFn(args),
                )
            } else {
                let constructor_args = constructor_args
                    .iter()
                    .map(|value| parse_linked_arg(value, &addresses))
                    .collect::<Result<Vec<_>, _>>()?;
                let args = CreateContractArgsV2 {
                    contract_id_preimage,
                    executable,
                    constructor_args: constructor_args.try_into()?,
                };
                (
                    HostFunction::CreateContractV2(args.clone()),
                    SorobanAuthorizedFunction::CreateContractV2HostFn(args),
                )
            };
            if authorize {
                grants.push(SorobanAuthorizationEntry {
                    credentials: SorobanCredentials::SourceAccount,
                    root_invocation: SorobanAuthorizedInvocation {
                        function: authorized,
                        sub_invocations: VecM::default(),
                    },
                });
            }
            function
        }
        "invoke" => {
            let fields = args.split(',').collect::<Vec<_>>();
            let [target, name, values @ ..] = fields.as_slice() else {
                return Err("expected <target>,<export>[,<args>]".into());
            };
            let ScVal::Address(contract_address) = parse_linked_arg(target, &addresses)? else {
                return Err("invoke target must be an address".into());
            };
            let args = values
                .iter()
                .map(|value| parse_linked_arg(value, &addresses))
                .collect::<Result<Vec<_>, _>>()?;
            HostFunction::InvokeContract(InvokeContractArgs {
                contract_address,
                function_name: function_name(name)?,
                args: args.try_into()?,
            })
        }
        _ => return Err("unknown lifecycle operation".into()),
    };
    Ok((function, Some(grants)))
}

fn run_lifecycle(
    host: &Host,
    mut args: impl ExactSizeIterator<Item = OsString>,
) -> Result<(), Box<dyn Error>> {
    let driver = args.next().ok_or(USAGE)?;
    if args.len() == 0 {
        return Err(USAGE.into());
    }
    host.enable_debug()?;
    let driver = register(host, &driver)?;
    let source = fixture_account(1);
    host.set_source_account(source.clone())?;
    print_host_function_results(
        host,
        args.map(|step| parse_lifecycle_step(&step, &driver, &source)),
        None,
    )
}

fn run_ledger(
    host: &Host,
    mut args: impl ExactSizeIterator<Item = OsString>,
) -> Result<(), Box<dyn Error>> {
    let wasm_path = args.next().ok_or(USAGE)?;
    if args.len() == 0 {
        return Err(USAGE.into());
    }
    let address = register(host, &wasm_path)?;
    let steps = args
        .map(|step| parse_ledger_step(&address, &step))
        .collect::<Result<Vec<_>, _>>()?;
    host.set_source_account(fixture_account(1))?;
    let mut results = Vec::with_capacity(steps.len());
    for step in steps {
        let result = match step {
            LedgerStep::Call { invocation, grants } => {
                host.set_authorization_entries(grants)?;
                invoke_typed(host, invocation)?
            }
            LedgerStep::InspectTtl { durability, key } => {
                match observe_live_until(host, &address, durability, &key)? {
                    Ok(value) => {
                        json!({ "status": "ok", "type": "u32", "value": value.to_string() })
                            .to_string()
                    }
                    Err(error) => report_error(error.error.try_into()?),
                }
            }
        };
        results.push(result);
    }
    println!("[{}]", results.join(","));
    Ok(())
}

fn run_contract_ttl(
    host: &Host,
    mut args: impl ExactSizeIterator<Item = OsString>,
) -> Result<(), Box<dyn Error>> {
    let wasm_path = args.next().ok_or(USAGE)?;
    if args.len() == 0 {
        return Err(USAGE.into());
    }
    let contract_address = register(host, &wasm_path)?;
    let address_val = Val::try_from_val(host, &ScVal::Address(contract_address.clone()))
        .map_err(|error| format!("could not encode contract address: {error:?}"))?;
    let address = AddressObject::try_from_val(host, &address_val)
        .map_err(|error| format!("could not decode contract address: {error:?}"))?;
    let mut results = Vec::with_capacity(args.len());
    for step in args {
        let step = step.to_str().ok_or("contract TTL steps must be UTF-8")?;
        if step == "@ttl" {
            let instance = host.get_contract_instance_live_until_ledger(address)?;
            let code = host.get_contract_code_live_until_ledger(address)?;
            results.push(json!({"status": "ok", "instance": instance, "code": code}).to_string());
        } else {
            let (name, params) = step.split_once('@').ok_or("expected <export>@<args>")?;
            results.push(invoke_typed(
                host,
                InvokeContractArgs {
                    contract_address: contract_address.clone(),
                    function_name: function_name(name)?,
                    args: parse_ledger_args(params)?,
                },
            )?);
        }
    }
    println!("[{}]", results.join(","));
    Ok(())
}

fn parse_hash(value: &str) -> Result<[u8; 32], Box<dyn Error>> {
    decode_hex(value)?
        .try_into()
        .map_err(|_| "expected exactly 32 hex-encoded bytes".into())
}

fn run_ledger_context(
    host: &Host,
    mut args: impl ExactSizeIterator<Item = OsString>,
) -> Result<(), Box<dyn Error>> {
    let mut next = || {
        args.next()
            .and_then(|arg| arg.into_string().ok())
            .ok_or(USAGE)
    };
    let sequence_number = next()?.parse()?;
    let timestamp = next()?.parse()?;
    let max_entry_ttl = next()?.parse()?;
    let network_id = parse_hash(&next()?)?;
    let expected_contract_id = parse_hash(&next()?)?;
    let wasm_path = args.next().ok_or(USAGE)?;
    if args.len() == 0 {
        return Err(USAGE.into());
    }

    let mut ledger = host.with_ledger_info(|info| Ok(info.clone()))?;
    ledger.sequence_number = sequence_number;
    ledger.timestamp = timestamp;
    ledger.network_id = network_id;

    // Make the fixture live at the test sequence even at u32::MAX. Install the
    // requested TTL after registration so its overflow can be tested in Wasm.
    ledger.min_temp_entry_ttl = 1;
    ledger.min_persistent_entry_ttl = 1;
    ledger.max_entry_ttl = 1;
    host.set_ledger_info(ledger.clone())?;
    let contract_address = register(host, &wasm_path)?;
    if contract_address != ScAddress::Contract(ContractId(Hash(expected_contract_id))) {
        return Err("registered contract ID differs from the supplied contract ID".into());
    }

    ledger.max_entry_ttl = max_entry_ttl;
    host.set_ledger_info(ledger)?;
    let mut results = Vec::with_capacity(args.len());
    for export in args {
        results.push(invoke_typed(
            host,
            InvokeContractArgs {
                contract_address: contract_address.clone(),
                function_name: function_name(export.to_str().ok_or("export name must be UTF-8")?)?,
                args: VecM::default(),
            },
        )?);
    }
    println!("[{}]", results.join(","));
    Ok(())
}

fn run_executables(
    host: &Host,
    mut args: impl ExactSizeIterator<Item = OsString>,
) -> Result<(), Box<dyn Error>> {
    use soroban_env_host::xdr::{
        AccountEntry, AccountEntryExt, Asset, LedgerEntry, LedgerEntryData, LedgerEntryExt,
        LedgerKey, LedgerKeyAccount, SequenceNumber, Thresholds, WriteXdr,
    };
    use std::rc::Rc;

    let wasm = fs::read(args.next().ok_or(USAGE)?)?;
    if args.len() == 0 {
        return Err(USAGE.into());
    }

    let account = fixture_account(1);
    host.add_ledger_entry(
        &Rc::new(LedgerKey::Account(LedgerKeyAccount {
            account_id: account.clone(),
        })),
        &Rc::new(LedgerEntry {
            last_modified_ledger_seq: 0,
            data: LedgerEntryData::Account(AccountEntry {
                account_id: account.clone(),
                balance: 0,
                seq_num: SequenceNumber(0),
                num_sub_entries: 0,
                inflation_dest: None,
                flags: 0,
                home_domain: Default::default(),
                thresholds: Thresholds([0; 4]),
                signers: Default::default(),
                ext: AccountEntryExt::V0,
            }),
            ext: LedgerEntryExt::V0,
        }),
        None,
    )?;
    let address =
        host.register_test_contract_wasm_from_source_account(&wasm, account.clone(), [0; 32])?;
    let ScVal::Address(contract_address) =
        ScVal::try_from_val(host, &address.to_val()).map_err(|_| "invalid fixture address")?
    else {
        return Err("expected fixture address".into());
    };
    let mut reference_wasm = wasm.clone();
    // A custom section named "x" gives the reference a distinct code hash.
    reference_wasm.extend_from_slice(&[0, 2, 1, b'x']);
    let reference_hash = host.upload_wasm(host.bytes_new_from_slice(&reference_wasm)?)?;
    let asset = host.create_asset_contract(
        host.bytes_new_from_slice(&Asset::Native.to_xdr(soroban_env_host::DEFAULT_XDR_RW_LIMITS)?)?,
    )?;
    let ScVal::Address(asset_address) =
        ScVal::try_from_val(host, &asset.to_val()).map_err(|_| "invalid fixture address")?
    else {
        return Err("expected fixture address".into());
    };
    let tag = host.create_executable_tag(host.string_new_from_slice(b"external")?)?;
    let ScAddress::Contract(owner) = contract_address.clone() else {
        return Err("expected fixture contract address".into());
    };
    host.with_test_contract_frame(
        owner.clone(),
        Symbol::try_from_small_str("set_ref").map_err(|_| "invalid fixture symbol")?,
        || {
            host.put_contract_data(
                tag.to_val(),
                reference_hash.to_val(),
                StorageType::Persistent,
            )
            .map(Into::into)
        },
    )?;
    let deployer_val =
        Val::try_from_val(host, &ScVal::Address(ScAddress::Account(account.clone())))
            .map_err(|_| "invalid fixture deployer")?;
    let deployer =
        AddressObject::try_from_val(host, &deployer_val).map_err(|_| "invalid fixture deployer")?;
    let prior_auth = host.snapshot_auth_manager()?;
    host.switch_to_recording_auth(true)?;
    let reference = host.create_external_ref_contract(
        deployer,
        address,
        tag,
        host.bytes_new_from_slice(&[1; 32])?,
        host.vec_new()?,
    )?;
    host.set_auth_manager(prior_auth)?;
    let ScVal::Address(reference_address) =
        ScVal::try_from_val(host, &reference.to_val()).map_err(|_| "invalid fixture address")?
    else {
        return Err("expected fixture address".into());
    };

    let mut results = Vec::with_capacity(args.len());
    for step in args {
        let step = step.to_str().ok_or("expected UTF-8 step")?;
        if step == "@addresses" {
            results.push(json!({
                "account": typed_value(ScVal::Address(ScAddress::Account(account.clone())))?,
                "current": typed_value(ScVal::Address(contract_address.clone()))?,
                "sac": typed_value(ScVal::Address(asset_address.clone()))?,
                "reference": typed_value(ScVal::Address(reference_address.clone()))?,
            }));
            continue;
        }
        let (name, encoded) = step.split_once('@').ok_or("expected <export>@<args>")?;
        let values = if encoded.is_empty() {
            Vec::new()
        } else {
            encoded
                .split(',')
                .map(|arg| match arg {
                    "account" => Ok(ScVal::Address(ScAddress::Account(account.clone()))),
                    "sac" => Ok(ScVal::Address(asset_address.clone())),
                    "reference" => Ok(ScVal::Address(reference_address.clone())),
                    "self" => Ok(ScVal::Address(contract_address.clone())),
                    _ => parse_typed_arg(OsStr::new(arg)),
                })
                .collect::<Result<Vec<_>, Box<dyn Error>>>()?
        };
        let result = invoke_typed(
            host,
            InvokeContractArgs {
                contract_address: contract_address.clone(),
                function_name: function_name(name)?,
                args: values.try_into()?,
            },
        )?;
        results.push(serde_json::from_str(&result)?);
    }
    println!("{}", json!(results));
    Ok(())
}

fn run() -> Result<(), Box<dyn Error>> {
    let mut args = env::args_os().skip(1);
    let first = args.next().ok_or(USAGE)?;
    if first == "--version" && args.len() == 0 {
        let protocol = VERSION.interface.protocol;
        let revision = VERSION.rev;
        println!(r#"{{"protocol":{protocol},"host_revision":"{revision}"}}"#);
        return Ok(());
    }

    let host = Host::test_host_with_recording_footprint();
    if first == "--storage-context" && args.len() == 0 {
        return report_storage_context(&host);
    }
    if first == "--delegated-auth" {
        return delegated_auth::run(&host, args);
    }
    if first == "--auth" {
        return run_auth(&host, args);
    }
    if first == "--int256" {
        return run_int256(&host, args);
    }
    if first == "--prng" {
        let seed = args.next().ok_or(USAGE)?;
        host.set_base_prng_seed(parse_hash(seed.to_str().ok_or("seed must be UTF-8")?)?)?;
        return run_int256(&host, args);
    }
    if first == "--executables" {
        return run_executables(&host, args);
    }
    if first == "--contract-ttl" {
        return run_contract_ttl(&host, args);
    }
    if first == "--ledger-context" {
        return run_ledger_context(&host, args);
    }
    if first == "--ledger" {
        return run_ledger(&host, args);
    }
    if first == "--linked" {
        return run_linked(&host, args);
    }
    if first == "--linked-sac" {
        return run_linked_sac(&host, args);
    }
    if first == "--lifecycle" {
        return run_lifecycle(&host, args);
    }
    if first == "--events" {
        return run_events(&host, args);
    }
    if first == "--sequence" {
        let wasm_path = args.next().ok_or(USAGE)?;
        if args.len() == 0 {
            return Err(USAGE.into());
        }
        let steps = args
            .map(|arg| parse_step(&arg))
            .collect::<Result<Vec<_>, _>>()?;
        let address = register(&host, &wasm_path)?;
        let results = steps
            .into_iter()
            .map(|step| execute_step(&host, &address, step))
            .collect::<Result<Vec<_>, _>>()?;
        println!("[{}]", results.join(","));
        return Ok(());
    }

    let export = args.next().ok_or(USAGE)?;
    let export = export.to_str().ok_or("export name must be UTF-8")?;
    let params = args
        .map(|arg| parse_u64(&arg).map(ScVal::U64))
        .collect::<Result<Vec<_>, _>>()?;
    let step = contract_call(export, params)?;
    let address = register(&host, &first)?;
    println!("{}", execute_step(&host, &address, step)?);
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
