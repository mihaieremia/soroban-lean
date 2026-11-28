use ed25519_dalek::{Signer, SigningKey};
use sha2::{Digest, Sha256};
use stellar_xdr::{
    AccountId, ContractExecutable, ContractExecutableExternalRef, ContractId, ContractIdPreimage,
    ContractIdPreimageFromAddress, CreateContractArgsV2, Hash, HashIdPreimage,
    HashIdPreimageSorobanAuthorization, HashIdPreimageSorobanAuthorizationWithAddress,
    InvokeContractArgs, Limits, PublicKey, ScAddress, ScString, ScVal, SorobanAuthorizedFunction,
    SorobanAuthorizedInvocation, Uint256, WriteXdr,
};

fn account(key: &SigningKey) -> ScAddress {
    ScAddress::Account(AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(
        key.verifying_key().to_bytes(),
    ))))
}

fn contract(last_byte: u8) -> ScAddress {
    let mut hash = [0; 32];
    hash[31] = last_byte;
    ScAddress::Contract(ContractId(Hash(hash)))
}

fn call(
    last_byte: u8,
    name: &str,
    args: Vec<ScVal>,
    children: Vec<SorobanAuthorizedInvocation>,
) -> SorobanAuthorizedInvocation {
    SorobanAuthorizedInvocation {
        function: SorobanAuthorizedFunction::ContractFn(InvokeContractArgs {
            contract_address: contract(last_byte),
            function_name: name.try_into().unwrap(),
            args: args.try_into().unwrap(),
        }),
        sub_invocations: children.try_into().unwrap(),
    }
}

fn invocation(deployer: ScAddress) -> SorobanAuthorizedInvocation {
    let mut salt = [0; 32];
    salt[31] = 0x7f;
    let create = SorobanAuthorizedInvocation {
        function: SorobanAuthorizedFunction::CreateContractV2HostFn(CreateContractArgsV2 {
            contract_id_preimage: ContractIdPreimage::Address(ContractIdPreimageFromAddress {
                address: deployer,
                salt: Uint256(salt),
            }),
            executable: ContractExecutable::ExternalRef(ContractExecutableExternalRef {
                executable_owner: contract(0x44),
                tag: ScString("ref-7".try_into().unwrap()),
            }),
            constructor_args: vec![
                ScVal::I64(-5),
                ScVal::Bytes(vec![0, 0xfe, 1].try_into().unwrap()),
            ]
            .try_into()
            .unwrap(),
        }),
        sub_invocations: Vec::new().try_into().unwrap(),
    };
    call(
        0x11,
        "transfer",
        vec![
            ScVal::U32(0x12345678),
            ScVal::Symbol("ready".try_into().unwrap()),
        ],
        vec![
            call(0x22, "relay", vec![ScVal::Bool(true)], vec![create]),
            call(0x33, "finish", vec![], vec![]),
        ],
    )
}

fn print_payload(preimage: HashIdPreimage) -> [u8; 32] {
    let bytes = preimage.to_xdr(Limits::none()).unwrap();
    let digest: [u8; 32] = Sha256::digest(&bytes).into();
    println!("{}", hex::encode(bytes));
    println!("{}", hex::encode(digest));
    digest
}

fn main() {
    // RFC 8032 section 7.1 TEST 1, TEST 2, and TEST 3 seeds.
    let seeds = [
        "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
        "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
    ];
    let keys =
        seeds.map(|seed| SigningKey::from_bytes(&hex::decode(seed).unwrap().try_into().unwrap()));
    let signer = account(&keys[0]);
    let tree = invocation(signer.clone());
    let network_id = Hash(std::array::from_fn(|index| index as u8));
    let nonce = -0x0102_0304_0506_0708;
    let signature_expiration_ledger = 0x0102_0304;

    print_payload(HashIdPreimage::SorobanAuthorization(
        HashIdPreimageSorobanAuthorization {
            network_id: network_id.clone(),
            nonce,
            signature_expiration_ledger,
            invocation: tree.clone(),
        },
    ));
    let digest = print_payload(HashIdPreimage::SorobanAuthorizationWithAddress(
        HashIdPreimageSorobanAuthorizationWithAddress {
            network_id,
            nonce,
            signature_expiration_ledger,
            address: signer,
            invocation: tree,
        },
    ));

    for key in keys {
        println!("{}", hex::encode(key.verifying_key().to_bytes()));
        println!("{}", hex::encode(key.sign(&digest).to_bytes()));
    }
}
