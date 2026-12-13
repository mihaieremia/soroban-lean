// Fresh production host invocation with valid vectors of U32 values.
use soroban_env_host::{
    xdr::{ScErrorCode, ScErrorType},
    Env, EnvBase, Host, HostError, Val, VecObject, VERSION,
};
use std::io::{self, BufRead};

fn values(s: &str) -> Vec<u32> {
    if s == "-" {
        return vec![];
    }
    s.split(',').map(|b| b.parse().unwrap()).collect()
}

fn input(host: &Host, data: &[u32]) -> VecObject {
    let vals: Vec<Val> = data.iter().map(Val::from).collect();
    host.vec_new_from_slice(&vals).unwrap()
}

fn read(host: &Host, obj: VecObject) -> Vec<u32> {
    let n: u32 = host.vec_len(obj).unwrap().into();
    let mut result = vec![Val::VOID.into(); n as usize];
    host.vec_unpack_to_slice(obj, &mut result).unwrap();
    result
        .into_iter()
        .map(|v| u32::try_from(v).unwrap())
        .collect()
}

fn value(v: Val) -> String {
    if v.is_void() {
        "null".to_owned()
    } else {
        u32::try_from(v).unwrap().to_string()
    }
}

fn observe(line: &str) -> Result<String, HostError> {
    let host = Host::default();
    let fields = line.split_whitespace().collect::<Vec<_>>();
    let [op, buf, i, j, other] = fields.as_slice() else {
        panic!("expected five columns")
    };
    let data = values(buf);
    let v = input(&host, &data);
    let (i, j) = (i.parse::<u32>().unwrap(), j.parse::<u32>().unwrap());
    let vector = |obj| format!("{:?}", read(&host, obj));
    let result = match *op {
        "new" => host.vec_new().map(vector),
        "len" => host.vec_len(v).map(|n| u32::from(n).to_string()),
        "get" => host.vec_get(v, i.into()).map(value),
        "front" => host.vec_front(v).map(value),
        "back" => host.vec_back(v).map(value),
        "put" => host.vec_put(v, i.into(), j.into()).map(vector),
        "del" => host.vec_del(v, i.into()).map(vector),
        "push_front" => host.vec_push_front(v, i.into()).map(vector),
        "push_back" => host.vec_push_back(v, i.into()).map(vector),
        "pop_front" => host.vec_pop_front(v).map(vector),
        "pop_back" => host.vec_pop_back(v).map(vector),
        "insert" => host.vec_insert(v, i.into(), j.into()).map(vector),
        "slice" => host.vec_slice(v, i.into(), j.into()).map(vector),
        "first_index_of" => host.vec_first_index_of(v, i.into()).map(value),
        "last_index_of" => host.vec_last_index_of(v, i.into()).map(value),
        "binary_search" => host.vec_binary_search(v, i.into()).map(|x| x.to_string()),
        "append" => {
            let other = values(other);
            let right = input(&host, &other);
            let output = host.vec_append(v, right).map(vector);
            assert_eq!(read(&host, right), other);
            output
        }
        _ => panic!("unexpected operation"),
    };
    assert_eq!(read(&host, v), data, "source object changed");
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
                let code = [ScErrorCode::IndexBounds, ScErrorCode::InvalidInput]
                    .into_iter()
                    .find(|c| e.error.is_type(ScErrorType::Object) && e.error.is_code(*c))
                    .unwrap_or_else(|| panic!("unexpected error for {line}: {e:?}"));
                println!("\"Object.{code:?}\"");
            }
        }
    }
}
