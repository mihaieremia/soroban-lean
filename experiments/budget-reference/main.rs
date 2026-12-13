pub use soroban_env_host::{xdr, HostError};
pub mod model;
use model::{HostCostModel, MeteredCostComponent, ScaledU64};
pub fn charge(c: u64, linear: u64, iter: u64, input: Option<u64>) -> Result<u64, HostError> {
    MeteredCostComponent {
        const_term: c,
        lin_term: ScaledU64(linear),
    }
    .evaluate(iter, input)
}
fn main() {}
