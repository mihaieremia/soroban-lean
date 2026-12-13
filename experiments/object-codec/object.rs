use soroban_env_common::{Object, Val};

pub fn handle(word: u64) -> Option<u32> {
    match Object::try_from(Val::from_payload(word)) {
        Ok(obj) => Some(obj.get_handle()),
        Err(_) => None,
    }
}
