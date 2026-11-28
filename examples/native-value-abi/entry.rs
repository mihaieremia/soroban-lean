pub fn abi_u32(value: u32) -> u64 {
    Val::from_u32(value).to_val().get_payload()
}

pub fn abi_i32(value: i32) -> u64 {
    Val::from_i32(value).to_val().get_payload()
}

pub fn abi_bool(value: bool) -> u64 {
    Val::from_bool(value).to_val().get_payload()
}

pub fn abi_void() -> u64 {
    Val::from_void().to_val().get_payload()
}

pub fn abi_major(value: u64) -> u32 {
    Val::from_payload(value).get_major()
}

pub fn abi_minor(value: u64) -> u32 {
    Val::from_payload(value).get_minor()
}

pub fn abi_body(value: u64) -> u64 {
    Val::from_payload(value).get_body()
}

pub fn abi_is_object(value: u64) -> bool {
    Val::from_payload(value).is_object()
}

pub fn abi_is_true(value: u64) -> bool {
    Val::from_payload(value).is_true()
}

pub fn abi_is_false(value: u64) -> bool {
    Val::from_payload(value).is_false()
}

pub fn abi_is_void(value: u64) -> bool {
    Val::from_payload(value).is_void()
}

pub fn abi_has_u32_tag(value: u64) -> bool {
    Val::from_payload(value).has_tag(Tag::U32Val)
}

pub fn abi_has_i32_tag(value: u64) -> bool {
    Val::from_payload(value).has_tag(Tag::I32Val)
}

pub fn abi_signed_body(value: u64) -> i64 {
    Val::from_payload(value).get_signed_body()
}

pub fn abi_good(value: u64) -> bool {
    Val::from_payload(value).is_good()
}
