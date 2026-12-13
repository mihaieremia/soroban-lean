use soroban_env_host::{U32Val, WasmiMarshal};

pub fn sequence_word(sequence: u32) -> soroban_wasmi::Value {
    let v: U32Val = sequence.into();
    v.marshal_from_self()
}
