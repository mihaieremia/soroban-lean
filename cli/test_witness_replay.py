"""Native reachability replay for unchecked map-draft counterexamples."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from srbl_core import witness_replay


CARGO = """[package]
name = "neutral-ledger"
version = "0.1.0"
edition = "2021"

[lib]
crate-type = ["cdylib", "rlib"]

[dependencies]
soroban-sdk = "=30.0.0"

[profile.release]
overflow-checks = true
"""

SOURCE = """#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, token, Address, Env, Map};

#[contracttype]
#[derive(Clone)]
pub struct BalanceRecord {
    pub balance: i128,
    pub marker: i128,
}

#[contracttype]
pub enum DataKey {
    Balances,
}

fn pull(env: &Env, asset: &Address, owner: &Address, amount: i128) {
    token::Client::new(env, asset).transfer(owner, &env.current_contract_address(), &amount);
}

fn push(env: &Env, asset: &Address, owner: &Address, amount: i128) {
    token::Client::new(env, asset).transfer(&env.current_contract_address(), owner, &amount);
}

#[contract]
pub struct LedgerContract;

#[contractimpl]
impl LedgerContract {
    pub fn settle(
        env: Env,
        asset_in: Address,
        amount_in: i128,
        asset_out: Address,
        amount_out: i128,
        owner: Address,
    ) -> i128 {
        assert!(amount_in > 0);
        let mut balances: Map<Address, BalanceRecord> =
            env.storage().persistent().get(&DataKey::Balances).unwrap();
        let mut incoming = balances.get(asset_in.clone()).unwrap();
        let mut outgoing = balances.get(asset_out.clone()).unwrap();
        incoming.balance += amount_in;
        outgoing.balance -= amount_out;
        pull(&env, &asset_in, &owner, amount_in);
        push(&env, &asset_out, &owner, amount_out);
        balances.set(asset_in, incoming);
        balances.set(asset_out, outgoing);
        env.storage().persistent().set(&DataKey::Balances, &balances);
        amount_out
    }
}
"""

NEGATIVE = SOURCE.replace("assert!(amount_in > 0);", "assert_ne!(asset_in, asset_out);")

ABI = dict(name="settle", outputs=["i128"], inputs=[
    dict(name="asset_in", type="address"), dict(name="amount_in", type="i128"),
    dict(name="asset_out", type="address"), dict(name="amount_out", type="i128"),
    dict(name="owner", type="address"),
])

METHOD = dict(
    env="env",
    inputs={"asset_in": "Address", "amount_in": "i128", "asset_out": "Address",
            "amount_out": "i128", "owner": "Address"},
    local_types={"balances": "Map<Address,BalanceRecord>", "incoming": "BalanceRecord",
                 "outgoing": "BalanceRecord"},
    output="i128",
    record_members={"BalanceRecord.balance": "i128"},
    effects=[
        dict(op="opaque", kind="guard", text="assert!(amount_in>0)"),
        dict(op="get", field="balances", bind="balances"),
        dict(op="opaque", kind="external_call", text="pull(&env,&asset_in,&owner,amount_in)",
             helpers="neutral_ledger::pull"),
        dict(op="opaque", kind="external_call", text="push(&env,&asset_out,&owner,amount_out)",
             helpers="neutral_ledger::push"),
        dict(op="set", field="balances", value="balances"),
    ],
)

FIELDS = {"balances": dict(key="DataKey::Balances", storage="persistent",
                           type="Map<Address,BalanceRecord>")}

WITNESS = dict(
    arguments={"asset_in": 1, "amount_in": 3, "asset_out": 1, "amount_out": 5, "owner": 2},
    pre={1: (101, 1007), 2: (201, 2007)}, key=1, post=(96, 1007),
    aliases=[["asset_in", "asset_out"]], opaque=[],
)

CLOSURE = dict(status="complete", helpers=[
    dict(path="neutral_ledger::pull",
         source="fn pull(env: &Env, asset: &Address, owner: &Address, amount: i128) { "
                "token::Client::new(env, asset).transfer(owner, owner, &amount); }"),
    dict(path="neutral_ledger::push",
         source="fn push(env: &Env, asset: &Address, owner: &Address, amount: i128) { "
                "token::Client::new(env, asset).transfer(owner, owner, &amount); }"),
])


def workspace(root, source=SOURCE):
    (root / "src").mkdir()
    (root / "Cargo.toml").write_text(CARGO)
    (root / "src/lib.rs").write_text(source)
    return dict(workspace=str(root), packages={"neutral-ledger": dict(
        status="discovered", project=dict(contract="Cargo.toml", source="src/lib.rs", sdk=["30.0.0"]),
        endpoints=[dict(name="settle", abi=ABI)])})


class Generation(unittest.TestCase):
    def test_aliases_tokens_and_record_seed_are_deterministic(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            scan = workspace(root)
            first, metadata = witness_replay.generate(
                scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", WITNESS, CLOSURE)
            second, _ = witness_replay.generate(
                scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", WITNESS, CLOSURE)
        self.assertEqual(sha256(first.encode()).hexdigest(), sha256(second.encode()).hexdigest())
        self.assertEqual(metadata["sdk_version"], "30.0.0")
        self.assertIn("register_stellar_asset_contract_v2", first)
        self.assertIn("BalanceRecord { balance: 101i128, marker: 0i128 }", first)
        self.assertIn("try_settle(&srbl_address_0, &3i128, &srbl_address_0", first)
        self.assertIn("srbl_entry.balance", first)
        self.assertIn("env.as_contract", first)

    def test_unbuildable_record_member_fails_closed(self):
        changed = SOURCE.replace("pub marker: i128", "pub marker: soroban_sdk::Bytes")
        with tempfile.TemporaryDirectory() as temp:
            scan = workspace(Path(temp), changed)
            with self.assertRaisesRegex(Exception, "cannot construct record member marker"):
                witness_replay.generate(
                    scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", WITNESS, CLOSURE)


@unittest.skipUnless(os.environ.get("SRBL_REPLAY_E2E") == "1", "native replay is opt-in")
class NativeReplay(unittest.TestCase):
    def _run(self, source):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            scan = workspace(root, source)
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True,
                           capture_output=True, text=True)
            original = sha256((root / "src/lib.rs").read_bytes()).hexdigest()
            result = witness_replay.replay(
                scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", WITNESS, CLOSURE,
                root / "replay-cache")
            self.assertEqual(sha256((root / "src/lib.rs").read_bytes()).hexdigest(), original)
            self.assertEqual(result, witness_replay.replay(
                scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", WITNESS, CLOSURE,
                root / "replay-cache"))
            return result

    def test_guarded_alias_is_confirmed_and_inequality_is_not_reached(self):
        confirmed = self._run(SOURCE)
        self.assertEqual(confirmed["status"], "confirmed", confirmed.get("reason"))
        self.assertEqual(confirmed["reachability"], "replayed")
        self.assertEqual(confirmed["observed"], dict(post_state="96", return_value="5"))

        rejected = self._run(NEGATIVE)
        self.assertEqual(rejected["status"], "not_reached", rejected.get("reason"))
        self.assertIn("invocation", rejected["reason"])


if __name__ == "__main__":
    unittest.main()
