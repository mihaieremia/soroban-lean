use super::*;
use ed25519_dalek::{Signer, SigningKey};
use soroban_env_host::xdr::{
    AccountEntry, AccountEntryExt, HashIdPreimage, HashIdPreimageSorobanAuthorizationWithAddress,
    LedgerEntry, LedgerEntryData, LedgerEntryExt, LedgerKey, LedgerKeyAccount, ScBytes,
    SequenceNumber, SorobanAddressCredentials, SorobanAddressCredentialsWithDelegates,
    SorobanDelegateSignature, Thresholds,
};
use std::rc::Rc;

fn signature(mode: u32, input: Option<ScVal>) -> ScVal {
    let mut args = vec![ScVal::U32(mode)];
    args.extend(input);
    vec_value(args)
}

fn vec_value(values: Vec<ScVal>) -> ScVal {
    ScVal::Vec(Some(ScVec(values.try_into().unwrap())))
}

fn symbol(value: &str) -> ScVal {
    ScVal::Symbol(function_name(value).unwrap())
}

fn map_value(entries: &[(&str, ScVal)]) -> ScVal {
    ScVal::Map(Some(ScMap(
        entries
            .iter()
            .map(|(name, val)| ScMapEntry {
                key: symbol(name),
                val: val.clone(),
            })
            .collect::<Vec<_>>()
            .try_into()
            .unwrap(),
    )))
}

fn bytes(value: &[u8]) -> ScVal {
    ScVal::Bytes(ScBytes(value.to_vec().try_into().unwrap()))
}

fn classic_signer(host: &Host) -> Result<(ScAddress, SigningKey), HostError> {
    // RFC 8032 section 7.1 test vector 1. This public test seed signs only fixture payloads.
    let seed = decode_hex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        .unwrap()
        .try_into()
        .unwrap();
    let signing_key = SigningKey::from_bytes(&seed);
    let account_id = AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(
        signing_key.verifying_key().to_bytes(),
    )));
    host.add_ledger_entry(
        &Rc::new(LedgerKey::Account(LedgerKeyAccount {
            account_id: account_id.clone(),
        })),
        &Rc::new(LedgerEntry {
            last_modified_ledger_seq: 0,
            data: LedgerEntryData::Account(AccountEntry {
                account_id: account_id.clone(),
                balance: 100_000_000,
                seq_num: SequenceNumber(0),
                num_sub_entries: 0,
                inflation_dest: None,
                flags: 0,
                home_domain: Default::default(),
                thresholds: Thresholds([1; 4]),
                signers: VecM::default(),
                ext: AccountEntryExt::V0,
            }),
            ext: LedgerEntryExt::V0,
        }),
        None,
    )?;
    Ok((ScAddress::Account(account_id), signing_key))
}

fn signer(
    address: &ScAddress,
    signature: ScVal,
    children: Vec<SorobanDelegateSignature>,
) -> SorobanDelegateSignature {
    SorobanDelegateSignature {
        address: address.clone(),
        signature,
        nested_delegates: children.try_into().unwrap(),
    }
}

fn call(
    host: &Host,
    address: &ScAddress,
    name: &str,
    args: Vec<ScVal>,
) -> Result<JsonValue, Box<dyn Error>> {
    let events_before = host.get_diagnostic_events()?.0.len();
    let result = host.invoke_function(HostFunction::InvokeContract(InvokeContractArgs {
        contract_address: address.clone(),
        function_name: function_name(name)?,
        args: args.try_into()?,
    }));
    match result {
        Ok(value) => {
            let mut report = typed_value(value)?;
            report["status"] = json!("ok");
            Ok(report)
        }
        Err(error) => {
            let mut report: JsonValue =
                serde_json::from_str(&report_error(error.error.try_into()?))?;
            for event in host
                .get_diagnostic_events()?
                .0
                .into_iter()
                .skip(events_before)
            {
                let ContractEventBody::V0(body) = event.event.body;
                if let ScVal::Vec(Some(data)) = body.data {
                    if let [ScVal::String(message), ScVal::Address(_), ScVal::Error(inner)] =
                        &data.0[..]
                    {
                        if message.0.as_slice() == b"failed account authentication with error" {
                            report["inner_error"] =
                                serde_json::from_str(&report_error(inner.clone()))?;
                        }
                    }
                }
            }
            Ok(report)
        }
    }
}

pub(super) fn run(
    host: &Host,
    mut args: impl Iterator<Item = OsString>,
) -> Result<(), Box<dyn Error>> {
    let root_wasm = args.next().ok_or(USAGE)?;
    let checker_wasm = args.next().ok_or(USAGE)?;
    let root = register_with_salt(host, &root_wasm, [1; 32])?;
    let checker = register_with_salt(host, &checker_wasm, [2; 32])?;
    let child = register_with_salt(host, &checker_wasm, [3; 32])?;
    let grandchild = register_with_salt(host, &checker_wasm, [4; 32])?;
    let (classic, signing_key) = classic_signer(host)?;
    let address = |value: &ScAddress| Some(ScVal::Address(value.clone()));
    let verify = |abort| {
        call(
            host,
            &root,
            "verify",
            vec![ScVal::Address(checker.clone()), ScVal::U32(abort)],
        )
    };

    host.enable_debug()?;
    let mut results = Vec::new();
    for (index, arg) in args.enumerate() {
        let name = arg.to_str().ok_or("case name must be UTF-8")?;
        let root_invocation = SorobanAuthorizedInvocation {
            function: SorobanAuthorizedFunction::ContractFn(InvokeContractArgs {
                contract_address: root.clone(),
                function_name: function_name("verify")?,
                args: VecM::default(),
            }),
            sub_invocations: VecM::default(),
        };
        let nonce = if matches!(name, "classic" | "classic_bad_signature") {
            i64::MAX
        } else {
            i64::try_from(index)? + 1
        };
        let signature_expiration_ledger = 1000;
        let leaf = |mode| signer(&child, signature(mode, None), vec![]);
        let (signature, delegates) = match name {
            "empty" => (signature(0, None), None),
            "empty_tree" => (signature(0, None), Some(vec![])),
            "leaf" | "retry" => (signature(1, address(&child)), Some(vec![leaf(0)])),
            "chain" | "classic" | "classic_bad_signature" => {
                let network_id = host.with_ledger_info(|info| Ok(Hash(info.network_id)))?;
                let preimage = HashIdPreimage::SorobanAuthorizationWithAddress(
                    HashIdPreimageSorobanAuthorizationWithAddress {
                        network_id,
                        invocation: root_invocation.clone(),
                        address: checker.clone(),
                        nonce,
                        signature_expiration_ledger,
                    },
                );
                let payload = host.metered_hash_xdr(&preimage)?;
                if name == "chain" {
                    let context = vec_value(vec![vec_value(vec![
                        symbol("Contract"),
                        map_value(&[
                            ("args", vec_value(vec![])),
                            ("contract", ScVal::Address(root.clone())),
                            ("fn_name", symbol("verify")),
                        ]),
                    ])]);
                    let grandchild_node = signer(
                        &grandchild,
                        vec_value(vec![ScVal::U32(5), bytes(&payload), context]),
                        vec![],
                    );
                    (
                        signature(1, address(&child)),
                        Some(vec![signer(
                            &child,
                            signature(1, address(&grandchild)),
                            vec![grandchild_node],
                        )]),
                    )
                } else {
                    let mut proof = signing_key.sign(&payload).to_bytes();
                    if name == "classic_bad_signature" {
                        proof[0] ^= 1;
                    }
                    let proof = vec_value(vec![map_value(&[
                        ("public_key", bytes(&signing_key.verifying_key().to_bytes())),
                        ("signature", bytes(&proof)),
                    ])]);
                    (
                        signature(1, address(&classic)),
                        Some(vec![signer(&classic, proof, vec![])]),
                    )
                }
            }
            "repeated" => (signature(2, address(&child)), Some(vec![leaf(0)])),
            "undisclosed" => (signature(3, address(&child)), Some(vec![])),
            "undisclosed_v2" => (signature(3, address(&child)), None),
            "child_fail" => (signature(1, address(&child)), Some(vec![leaf(4)])),
            "reentry" => (
                signature(1, address(&checker)),
                Some(vec![signer(&checker, signature(0, None), vec![])]),
            ),
            "visible_outside" | "delegate_outside" | "reserved" => {
                host.set_authorization_entries(vec![])?;
                let result = match name {
                    "visible_outside" => call(host, &checker, "visible", vec![])?,
                    "delegate_outside" => call(
                        host,
                        &checker,
                        "delegate",
                        vec![ScVal::Address(child.clone())],
                    )?,
                    _ => call(host, &checker, "__check_auth", vec![])?,
                };
                results.push(json!({"case":name,"result":result}));
                continue;
            }
            _ => return Err(format!("unknown delegated-auth case {name:?}").into()),
        };
        let credentials = SorobanAddressCredentials {
            address: checker.clone(),
            nonce,
            signature,
            signature_expiration_ledger,
        };
        let credentials = match delegates {
            None => SorobanCredentials::AddressV2(credentials),
            Some(delegates) => {
                SorobanCredentials::AddressWithDelegates(SorobanAddressCredentialsWithDelegates {
                    address_credentials: credentials,
                    delegates: delegates.try_into()?,
                })
            }
        };
        let entry = SorobanAuthorizationEntry {
            credentials,
            root_invocation,
        };
        host.set_authorization_entries(vec![entry.clone()])?;
        if name == "retry" {
            let failure = verify(1)?;
            host.set_authorization_entries(vec![entry.clone()])?;
            let retry = verify(0)?;
            host.set_authorization_entries(vec![entry])?;
            let replay = verify(0)?;
            results.push(json!({"case":name,"failure":failure,"result":retry,"replay":replay}));
        } else {
            results.push(json!({"case":name,"result":verify(0)?}));
        }
    }
    if results.is_empty() {
        return Err(USAGE.into());
    }
    println!("{}", json!(results));
    Ok(())
}
