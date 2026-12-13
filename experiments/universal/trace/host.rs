use soroban_env_host::{EnvBase, Host};

pub fn enabled(host: &Host) -> bool {
    host.tracing_enabled()
}
