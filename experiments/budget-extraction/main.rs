pub use soroban_env_host::{xdr, Error, HostError};
mod dimension;
mod model;
use dimension::{BudgetDimension, IsCpu, IsShadowMode};
use xdr::ContractCostType;

fn debit(
    d: &mut BudgetDimension,
    ty: ContractCostType,
    n: u64,
    x: Option<u64>,
    cpu: bool,
    shadow: bool,
) -> Result<u64, HostError> {
    d.charge(ty, n, x, IsCpu(cpu), IsShadowMode(shadow))
}
fn remaining(d: &BudgetDimension) -> u64 {
    d.get_remaining()
}
fn refund(d: &mut BudgetDimension, amount: u64) {
    d.refund(amount);
}
fn check(d: &BudgetDimension, shadow: bool) -> Result<(), HostError> {
    d.check_budget_limit(IsShadowMode(shadow))
}
fn main() {}
use model::{HostCostModel, MeteredCostComponent, ScaledU64};
pub fn charge(c: u64, linear: u64, iter: u64, input: Option<u64>) -> Result<u64, HostError> {
    MeteredCostComponent {
        const_term: c,
        lin_term: ScaledU64(linear),
    }
    .evaluate(iter, input)
}
