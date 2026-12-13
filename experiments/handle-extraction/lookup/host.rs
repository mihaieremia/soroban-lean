use soroban_env_host::{EnvBase, Host, HostError, Object};

pub fn check(host: &Host, obj: Object) -> Result<(), HostError> {
    host.check_obj_integrity(obj)
}
