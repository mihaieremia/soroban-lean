#![no_std]

pub fn add(total: u32, delta: u32) -> Option<u32> {
    total.checked_add(delta)
}

pub fn accept(pending: u32, cap: u32) -> Option<u32> {
    if pending > cap { None } else { Some(pending) }
}

pub fn initial() -> (u32, u32) {
    (0, 0)
}

// Source model of the nested call and atomic commit, separate from the SDK.
pub fn transaction(left: u32, right: u32, delta: u32, cap: u32) -> (Option<u32>, u32, u32) {
    if let Some(pending) = add(left, delta) {
        if let Some(value) = accept(pending, cap) {
            return (Some(value), pending, value);
        }
    }
    (None, left, right)
}
