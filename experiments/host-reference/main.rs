// One independent invocation for each generated row, using production Env methods.
use soroban_env_host::{
    xdr::{ScErrorCode, ScErrorType},
    BytesObject, Env, EnvBase, Host, HostError, U32Val, VERSION,
};
use std::io::{self, BufRead};

fn bytes(s: &str) -> Vec<u8> {
    if s == "-" {
        return vec![];
    }
    s.split(',').map(|b| b.parse().unwrap()).collect()
}

fn read(host: &Host, obj: BytesObject) -> Vec<u8> {
    let n: u32 = host.bytes_len(obj).unwrap().into();
    let mut result = vec![0; n as usize];
    host.bytes_copy_to_slice(obj, 0u32.into(), &mut result)
        .unwrap();
    result
}

fn observe(line: &str) -> Result<String, HostError> {
    let host = Host::default();
    let fields = line.split_whitespace().collect::<Vec<_>>();
    let [op, buf, i, j, other] = fields.as_slice() else {
        panic!("expected five columns")
    };
    let input = bytes(buf);
    let b = host.bytes_new_from_slice(&input).unwrap();
    let u32val = |s: &str| U32Val::from(s.parse::<u32>().unwrap());
    let (i, j) = (u32val(i), u32val(j));
    let scalar = |v: U32Val| u32::from(v).to_string();
    let array = |v| format!("{:?}", read(&host, v));
    let result = match *op {
        "new" => host.bytes_new().map(array),
        "len" => host.bytes_len(b).map(scalar),
        "get" => host.bytes_get(b, i).map(scalar),
        "front" => host.bytes_front(b).map(scalar),
        "back" => host.bytes_back(b).map(scalar),
        "put" => host.bytes_put(b, i, j).map(array),
        "del" => host.bytes_del(b, i).map(array),
        "push" => host.bytes_push(b, i).map(array),
        "pop" => host.bytes_pop(b).map(array),
        "insert" => host.bytes_insert(b, i, j).map(array),
        "slice" => host.bytes_slice(b, i, j).map(array),
        "append" => {
            let right = host.bytes_new_from_slice(&bytes(other)).unwrap();
            host.bytes_append(b, right).map(array)
        }
        _ => panic!("unexpected operation"),
    };
    assert_eq!(read(&host, b), input, "source object changed");
    result
}

fn main() {
    assert_eq!(VERSION.pkg, "30.0.1");
    assert_eq!(
        (VERSION.interface.protocol, VERSION.interface.pre_release),
        (30, 0)
    );
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        match observe(&line) {
            Ok(value) => println!("{value}"),
            Err(e) => {
                let error = [
                    (ScErrorType::Object, ScErrorCode::IndexBounds),
                    (ScErrorType::Object, ScErrorCode::InvalidInput),
                    (ScErrorType::Value, ScErrorCode::ArithDomain),
                ]
                .into_iter()
                .find(|(t, c)| e.error.is_type(*t) && e.error.is_code(*c))
                .unwrap_or_else(|| panic!("unexpected error for {line}: {e:?}"));
                println!("\"{:?}.{:?}\"", error.0, error.1);
            }
        }
    }
}
