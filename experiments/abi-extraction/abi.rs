use soroban_env_common::{ConversionError, Val};

pub fn pack_u32(x: u32) -> u64 {
    Val::from_u32(x).to_val().get_payload()
}

pub fn pack_i32(x: i32) -> u64 {
    Val::from_i32(x).to_val().get_payload()
}

pub fn unpack_u32(word: u64) -> Result<u32, ConversionError> {
    u32::try_from(Val::from_payload(word))
}

pub fn unpack_i32(word: u64) -> Result<i32, ConversionError> {
    i32::try_from(Val::from_payload(word))
}

pub fn pack_bool(x: bool) -> u64 {
    Val::from_bool(x).to_val().get_payload()
}

pub fn unpack_bool(word: u64) -> Result<bool, ConversionError> {
    bool::try_from(Val::from_payload(word))
}

pub fn pack_void() -> u64 {
    Val::from_void().to_val().get_payload()
}

pub fn is_void(word: u64) -> bool {
    Val::from_payload(word).is_void()
}
