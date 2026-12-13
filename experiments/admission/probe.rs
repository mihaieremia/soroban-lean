use soroban_env_common::{Tag, Val};

fn main() {
    for byte in u8::MIN..=u8::MAX {
        let tag = Tag::from_u8(byte);
        assert_eq!(tag, Val::from_payload(u64::from(byte)).get_tag());
        println!("{byte} {tag:?}");
    }
}
