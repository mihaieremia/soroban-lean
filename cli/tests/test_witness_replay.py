"""Native reachability replay for unchecked map-draft counterexamples."""
from hashlib import sha256
import json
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

    def test_contract_address_alias_binds_to_the_registered_contract(self):
        # The custody search names the contract @pool; here the owner aliases it.
        witness = dict(WITNESS, arguments=dict(WITNESS["arguments"], **{"@pool": 2}))
        with tempfile.TemporaryDirectory() as temp:
            scan = workspace(Path(temp))
            test, metadata = witness_replay.generate(
                scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", witness, CLOSURE)
            plain, _ = witness_replay.generate(
                scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", WITNESS, CLOSURE)
            apart, _ = witness_replay.generate(
                scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances",
                dict(WITNESS, arguments=dict(WITNESS["arguments"], **{"@pool": 9})), CLOSURE)
        self.assertEqual(metadata["contract_alias"], "srbl_address_1")
        self.assertIn("let srbl_address_1 = srbl_contract_id.clone();", test)
        self.assertNotIn("let srbl_address_1 = Address::generate(&env);", test)
        self.assertLess(test.index("let srbl_contract_id = "), test.index("let srbl_address_1 = srbl_contract_id"))
        self.assertIn("try_settle(&srbl_address_0, &3i128, &srbl_address_0, &5i128, &srbl_address_1)", test)
        # The contract is funded once as itself, never again through its alias.
        self.assertIn(".mint(&srbl_contract_id, ", test)
        self.assertNotIn(".mint(&srbl_address_1, ", test)
        self.assertIn(".mint(&srbl_address_1, ", plain)
        # A contract address that no witness key uses changes nothing.
        self.assertEqual(apart, plain)

    def test_typed_token_calls_register_their_token(self):
        method = dict(env="e", inputs={"from": "Address", "asset": "Address", "amount": "i128"},
                      effects=[dict(op="token_call", token="asset", method="transfer", args="from,@pool,amount"),
                               dict(op="token_call", token="other", method="balance", args="@pool", bind="b")])
        abi = dict(name="deposit", inputs=[dict(name="from", type="address"), dict(name="asset", type="address"),
                                           dict(name="amount", type="i128")])
        self.assertEqual(witness_replay._token_arguments(abi, method, {}), {"asset"})

    def test_contract_address_as_a_token_fails_closed(self):
        witness = dict(WITNESS, arguments=dict(WITNESS["arguments"], **{"@pool": 1}))
        with tempfile.TemporaryDirectory() as temp:
            scan = workspace(Path(temp))
            with self.assertRaisesRegex(Exception, "its own token"):
                witness_replay.generate(scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", witness, CLOSURE)
            with self.assertRaisesRegex(Exception, "invalid contract-address witness key"):
                witness_replay.generate(scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances",
                                        dict(WITNESS, arguments=dict(WITNESS["arguments"], **{"@pool": "2"})),
                                        CLOSURE)

    def test_setup_can_transfer_into_the_contract(self):
        package = dict(endpoints=[dict(name="init", abi=INIT_ABI), dict(name="swap", abi=MULTI_ABI)])
        setup = dict(SETUP, transfer=[dict(token="base", **{"from": {"account": "admin"}}, to={"contract": True},
                                           amount="500")])
        _, lines, _ = witness_replay.setup_plan(setup, package, "swap")
        self.assertEqual(lines[-1], "        soroban_sdk::token::Client::new(&env, &srbl_setup_token_base)"
                                    ".transfer(&srbl_setup_account_admin.clone(), &srbl_contract_id.clone(), &500i128);")
        for bad in (dict(token="other", **{"from": {"account": "admin"}}, to={"contract": True}, amount="1"),
                    dict(token="base", to={"contract": True}, amount="1")):
            with self.assertRaisesRegex(Exception, "invalid transfer"):
                witness_replay.setup_plan(dict(SETUP, transfer=[bad]), package, "swap")

    def test_unbuildable_record_member_fails_closed(self):
        changed = SOURCE.replace("pub marker: i128", "pub marker: soroban_sdk::Bytes")
        with tempfile.TemporaryDirectory() as temp:
            scan = workspace(Path(temp), changed)
            with self.assertRaisesRegex(Exception, "cannot construct record member marker"):
                witness_replay.generate(
                    scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", WITNESS, CLOSURE)


# A neutral multi-module exchange: the contract, its record type and its storage
# key live in separate modules, and the initializer sets nonzero weights that the
# swap divides by. Zero-default seeding therefore panics; a drafted setup does not.
MULTI = {
    "src/lib.rs": "#![no_std]\nmod contract;\nmod storage;\npub mod types;\n",
    "src/types.rs": """use soroban_sdk::contracttype;

#[contracttype]
#[derive(Clone)]
pub struct Slot {
    pub balance: i128,
    pub weight: i128,
}
""",
    "src/storage.rs": """use soroban_sdk::contracttype;

#[contracttype]
pub enum DataKey {
    Slots,
}
""",
    "src/contract.rs": """use soroban_sdk::{contract, contractimpl, token, Address, Env, Map, Vec};

use crate::storage::DataKey;
use crate::types::Slot;

fn pull(env: &Env, asset: &Address, owner: &Address, amount: i128) {
    token::Client::new(env, asset).transfer(owner, &env.current_contract_address(), &amount);
}

fn push(env: &Env, asset: &Address, owner: &Address, amount: i128) {
    token::Client::new(env, asset).transfer(&env.current_contract_address(), owner, &amount);
}

#[contract]
pub struct Exchange;

#[contractimpl]
impl Exchange {
    pub fn init(env: Env, admin: Address, tokens: Vec<Address>, weights: Vec<i128>, seed: i128) {
        admin.require_auth();
        assert!(tokens.len() == weights.len() && tokens.len() >= 2);
        let mut slots: Map<Address, Slot> = Map::new(&env);
        for (token, weight) in tokens.iter().zip(weights.iter()) {
            assert!(weight > 0);
            pull(&env, &token, &admin, seed);
            slots.set(token, Slot { balance: seed, weight });
        }
        env.storage().persistent().set(&DataKey::Slots, &slots);
    }

    pub fn swap(
        env: Env,
        asset_in: Address,
        amount_in: i128,
        asset_out: Address,
        amount_out: i128,
        owner: Address,
    ) -> (i128, i128) {
        let mut slots: Map<Address, Slot> = env.storage().persistent().get(&DataKey::Slots).unwrap();
        let mut incoming = slots.get(asset_in.clone()).unwrap();
        let mut outgoing = slots.get(asset_out.clone()).unwrap();
        let ratio = incoming.weight / outgoing.weight;
        incoming.balance += amount_in;
        outgoing.balance -= amount_out;
        pull(&env, &asset_in, &owner, amount_in);
        push(&env, &asset_out, &owner, amount_out);
        slots.set(asset_in, incoming);
        slots.set(asset_out, outgoing);
        env.storage().persistent().set(&DataKey::Slots, &slots);
        (amount_out, ratio)
    }
}
""",
}

MULTI_ABI = dict(name="swap", outputs=[{"tuple": {"value_types": ["i128", "i128"]}}], inputs=ABI["inputs"])
INIT_ABI = dict(name="init", outputs=[], inputs=[
    dict(name="admin", type="address"), dict(name="tokens", type={"vec": {"element_type": "address"}}),
    dict(name="weights", type={"vec": {"element_type": "i128"}}), dict(name="seed", type="i128")])
MULTI_METHOD = dict(METHOD, local_types={"slots": "Map<Address,Slot>", "incoming": "Slot", "outgoing": "Slot"},
                    output="(i128,i128)", record_members={"Slot.balance": "i128"},
                    inputs={"asset_in": "Address", "amount_in": "i128", "asset_out": "Address",
                            "amount_out": "i128", "owner": "Address"},
                    effects=[dict(op="get", field="slots", bind="slots"),
                             dict(op="opaque", kind="external_call", text="pull(&env,&asset_in,&owner,amount_in)",
                                  helpers="neutral_exchange::pull"),
                             dict(op="opaque", kind="external_call", text="push(&env,&asset_out,&owner,amount_out)",
                                  helpers="neutral_exchange::push"),
                             dict(op="set", field="slots", value="slots")])
MULTI_FIELDS = {"slots": dict(key="DataKey::Slots", storage="persistent", type="Map<Address,Slot>")}
MULTI_CLOSURE = dict(status="complete", helpers=[dict(h, path=h["path"].replace("neutral_ledger", "neutral_exchange"))
                                                 for h in CLOSURE["helpers"]])
SETUP = dict(accounts=["admin"], tokens=["base", "quote"],
             mint=[dict(token="base", to={"account": "admin"}, amount="1000000"),
                   dict(token="quote", to={"account": "admin"}, amount="1000000")],
             calls=[dict(endpoint="init", args=[{"account": "admin"}, [{"token": "base"}, {"token": "quote"}],
                                                [{"int": "5"}, {"int": "5"}], {"int": "1000"}])])


def multi_workspace(root, files=MULTI):
    for name, text in files.items():
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        (root / name).write_text(text)
    (root / "Cargo.toml").write_text(CARGO.replace("neutral-ledger", "neutral-exchange"))
    return dict(workspace=str(root), packages={"neutral-exchange": dict(
        status="discovered", project=dict(contract="Cargo.toml", source="src/lib.rs", sdk=["30.0.0"]),
        endpoints=[dict(name="init", abi=INIT_ABI), dict(name="swap", abi=MULTI_ABI)])})


class MultiModule(unittest.TestCase):
    def test_items_resolve_by_module_path_and_setup_overwrites_only_the_member(self):
        with tempfile.TemporaryDirectory() as temp:
            scan = multi_workspace(Path(temp))
            test, metadata = witness_replay.generate(scan, "neutral-exchange", MULTI_ABI, MULTI_METHOD, MULTI_FIELDS,
                                                     "slots", WITNESS, MULTI_CLOSURE, SETUP)
        self.assertEqual(metadata["imports"], ["    use crate::contract::{Exchange, ExchangeClient};",
                                               "    use crate::types::Slot;", "    use crate::storage::DataKey;"])
        self.assertIn("try_init(&srbl_setup_account_admin.clone(), &soroban_sdk::vec![&env, "
                      "srbl_setup_token_base.clone(), srbl_setup_token_quote.clone()]", test)
        self.assertIn("let srbl_address_0 = srbl_setup_token_base.clone();", test)
        self.assertIn("srbl_seed.balance = 101i128", test)
        self.assertNotIn("Slot {", test)  # No record is fabricated from defaults.
        self.assertIn("{:?}", test)

    def test_unreachable_items_and_invalid_setups_fail_closed(self):
        hidden = dict(MULTI, **{"src/lib.rs": "#![no_std]\nmod contract;\nmod inner;\npub mod types;\n",
                                "src/inner.rs": "mod storage;\n", "src/inner/storage.rs": MULTI["src/storage.rs"]})
        hidden["src/contract.rs"] = hidden["src/contract.rs"].replace("crate::storage::", "crate::inner::storage::")
        with tempfile.TemporaryDirectory() as temp:
            scan = multi_workspace(Path(temp), hidden)
            with self.assertRaisesRegex(Exception, "not visible from the crate root"):
                witness_replay.generate(scan, "neutral-exchange", MULTI_ABI, MULTI_METHOD, MULTI_FIELDS,
                                        "slots", WITNESS, MULTI_CLOSURE, SETUP)
        with tempfile.TemporaryDirectory() as temp:
            scan = multi_workspace(Path(temp))
            for bad, message in ((dict(SETUP, calls=[dict(endpoint="swap", args=[])]), "unknown endpoint or the target"),
                                 (dict(SETUP, calls=[dict(SETUP["calls"][0], args=[{"account": "admin"}])]), "arguments"),
                                 (dict(SETUP, tokens=["base"], mint=[]), "unknown token"),
                                 (dict(SETUP, extra=1), "unexpected"),
                                 (dict(SETUP, calls=[dict(SETUP["calls"][0], args=[
                                     {"account": "admin"}, [], [], {"int": "1e9"}])]), "decimal integer")):
                with self.assertRaisesRegex(Exception, message):
                    witness_replay.generate(scan, "neutral-exchange", MULTI_ABI, MULTI_METHOD, MULTI_FIELDS,
                                            "slots", WITNESS, MULTI_CLOSURE, bad)

    def test_setup_is_journaled_and_unavailable_setup_is_not_reached(self):
        from srbl_core.routing import Router
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            scan = multi_workspace(root / "ws")
            router = Router(root / "queue", provider="recorded", responses=[{"_error": "refused"}])
            result = witness_replay.replay(scan, "neutral-exchange", MULTI_ABI, MULTI_METHOD, MULTI_FIELDS, "slots",
                                           WITNESS, MULTI_CLOSURE, root / "cache", router=router)
        self.assertEqual(result["status"], "not_reached")
        self.assertIn("replay setup unavailable", result["reason"])
        self.assertEqual(result["setup"]["stage"], "replay_setup")

    def test_contract_type_multi_param_traits_and_comments_with_braces(self):
        src = '''
#[contract]
pub struct OtherVault;
#[contract]
pub struct OzVault;

#[contractimpl]
impl OtherVault {
    pub fn withdraw(_env: Env) {}
}

#[contractimpl]
impl VaultTrait<Address, u32> for OzVault {
    pub fn deposit(_env: Env) {
        let _s = "}";
        // closing brace in comment: }
        /* block brace { } */
        let _ok = 1;
    }
    pub fn redeem_after_comments(_env: Env) {}
}
'''
        self.assertEqual(witness_replay._contract_type(src, "deposit"), "OzVault")
        self.assertEqual(witness_replay._contract_type(src, "redeem_after_comments"), "OzVault")
        self.assertEqual(witness_replay._contract_type(src, "withdraw"), "OtherVault")

    def test_replay_toolchain_sdk20_and_e0512_fallback_retry(self):
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            (ws / "src").mkdir(parents=True)
            (ws / "Cargo.toml").write_text(
                '[package]\nname = "sample-vault"\nversion = "0.1.0"\nedition = "2021"\n'
                '[dependencies]\nsoroban-sdk = "=20.5.0"\n'
            )
            (ws / "Cargo.lock").write_text(
                'version = 3\n'
                '[[package]]\nname = "sample-vault"\nversion = "0.1.0"\ndependencies = ["soroban-sdk"]\n'
                '[[package]]\nname = "soroban-sdk"\nversion = "20.5.0"\n'
            )
            (ws / "src" / "lib.rs").write_text("pub fn ping() {}\n")

            installed = {
                "1.86.0-x86_64-unknown-linux-gnu": "1.86.0",
                "1.100.1-x86_64-unknown-linux-gnu": "1.100.1",
            }
            with patch.object(witness_replay, "_installed_toolchains", return_value=installed):
                tc = witness_replay._replay_toolchain(ws, package="sample-vault", sdk_version="20.5.0")
            self.assertEqual(tc, "1.86.0-x86_64-unknown-linux-gnu")

            seen_envs = []

            def fake_subproc(cmd, *, cwd=None, text=None, capture_output=None, timeout=None, env=None):
                used = (env or {}).get("RUSTUP_TOOLCHAIN")
                seen_envs.append(used)
                if len(seen_envs) == 1:
                    return subprocess.CompletedProcess(
                        cmd, 101, stdout="",
                        stderr="error[E0512]: cannot transmute between types of different sizes in ethnum",
                    )
                return subprocess.CompletedProcess(cmd, 0, stdout="test result: ok.\n", stderr="")

            with patch.object(witness_replay, "_installed_toolchains", return_value=installed), \
                 patch.object(witness_replay.subprocess, "run", side_effect=fake_subproc):
                res = witness_replay.replay_snippet(
                    ws, "sample-vault", "srbl_test_e0512", "#[test]\nfn srbl_test_e0512() {}\n",
                    sdk_version="20.5.0", cache=Path(tmp) / "cache", toolchain="1.100.1-x86_64-unknown-linux-gnu",
                )
            self.assertEqual(res["status"], "confirmed")
            self.assertEqual(seen_envs, ["1.100.1-x86_64-unknown-linux-gnu", "1.86.0-x86_64-unknown-linux-gnu"])


class DraftedValues(unittest.TestCase):
    def test_drafted_values_give_a_rechecked_model_counterexample(self):
        from srbl_core import map_drafts
        prog = map_drafts.program(METHOD, FIELDS, "balances", "balance")
        predicate = dict(operation="storage_reconciliation", collection=dict(kind="map"),
                         observations=[dict(key="asset_in", amount="amount_in", sign=1),
                                       dict(key="asset_out", amount="amount_out", sign=-1)])
        witness = map_drafts.counterexample(prog, predicate)
        drafted = map_drafts.reconcrete(prog, predicate, witness, {"amount_in": 10_000_000}, 10**12)
        self.assertEqual(drafted["arguments"]["amount_in"], 10_000_000)
        self.assertEqual(drafted["pre"][witness["key"]], (10**12, witness["pre"][witness["key"]][1]))
        self.assertEqual({k: drafted["arguments"][k] for k in ("asset_in", "asset_out", "owner")},
                         {k: witness["arguments"][k] for k in ("asset_in", "asset_out", "owner")})
        with self.assertRaises(Exception):
            map_drafts.reconcrete(prog, predicate, witness, {"owner": 5})

    def test_setup_target_values_are_typed_against_the_target(self):
        with tempfile.TemporaryDirectory() as temp:
            scan = multi_workspace(Path(temp))
            pkg = scan["packages"]["neutral-exchange"]
            ok = dict(SETUP, target=dict(arguments={"amount_in": "1000"}, tracked="5000"))
            witness_replay.setup_plan(ok, pkg, "swap")
            for bad in (dict(SETUP, target=dict(arguments={"owner": "1"})),
                        dict(SETUP, target=dict(arguments={"amount_in": "x"})),
                        dict(SETUP, target=dict(extra=1))):
                with self.assertRaises(Exception):
                    witness_replay.setup_plan(bad, pkg, "swap")


class Refinement(unittest.TestCase):
    def _setup(self):
        from srbl_core import map_drafts
        prog = map_drafts.program(METHOD, FIELDS, "balances", "balance")
        predicate = dict(operation="storage_reconciliation", collection=dict(kind="map"),
                         observations=[dict(key="asset_in", amount="amount_in", sign=1),
                                       dict(key="asset_out", amount="amount_out", sign=-1)])
        row = dict(predicate=predicate)
        return map_drafts, prog, row, map_drafts.counterexample(prog, predicate)

    def test_drafted_targets_failing_an_encoded_guard_are_rejected(self):
        map_drafts, prog, row, witness = self._setup()
        self.assertTrue(prog.get("guards"), "the fixture's assert!(amount_in>0) is an encoded guard")
        bad = dict(SETUP, target=dict(arguments={"amount_in": "-5"}))
        kept, reason = map_drafts._drafted_witness(row, prog, witness, {}, bad)
        self.assertIs(kept, witness)
        self.assertIn("encoded guard", reason)
        good = dict(SETUP, target=dict(arguments={"amount_in": "7"}))
        used, reason = map_drafts._drafted_witness(row, prog, witness, {}, good)
        self.assertIsNone(reason)
        self.assertEqual(used["arguments"]["amount_in"], 7)

    def test_drafted_arguments_rechoose_computed_values_for_the_guards(self):
        map_drafts, prog, row, witness = self._setup()
        prog = dict(prog, opaque=["paid_out"],
                    guards=[(("var", "paid_out"), ">=", ("var", "amount_out"))])
        witness = dict(witness, opaque=["paid_out"], opaque_values={"paid_out": 11})
        drafted = map_drafts.reconcrete(prog, row["predicate"], witness, {"amount_out": 7_500}, 10**12)
        self.assertGreaterEqual(drafted["opaque_values"]["paid_out"], 7_500)  # Not the stale 11.
        self.assertTrue(map_drafts.guards_hold(prog["guards"], dict(drafted["arguments"], **drafted["opaque_values"])))
        impossible = dict(prog, guards=prog["guards"] + [(("var", "paid_out"), "<", ("lit", 0))])
        self.assertIsNone(map_drafts.reconcrete(impossible, row["predicate"], witness, {"amount_out": 7_500}))

    def test_one_journaled_refinement_after_a_failed_replay(self):
        from unittest.mock import patch
        from srbl_core.routing import Router
        map_drafts, prog, row, witness = self._setup()
        first = dict(SETUP, target=dict(arguments={"amount_in": "7"}))
        second = dict(SETUP, target=dict(arguments={"amount_in": "9"}))
        verdicts = [dict(status="not_reached", reason="call aborted: x"), dict(status="confirmed")]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "ws").mkdir()
            scan = workspace(root / "ws")
            scan["packages"]["neutral-ledger"]["endpoints"].append(dict(name="init", abi=INIT_ABI))
            router = Router(root / "queue", provider="recorded", responses=[first, second])
            with patch.object(witness_replay, "replay", side_effect=lambda *a, **k: dict(verdicts.pop(0))):
                used, evidence = map_drafts._replay_with_refinement(
                    row, prog, witness, CLOSURE, scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", {},
                    root, router)
            events = router.summary()["events"]
            journal = json.loads((root / "queue/router.json").read_text())
        self.assertEqual(evidence["status"], "confirmed")
        self.assertTrue(evidence["refined"])
        self.assertEqual(evidence["refinement"]["failure"], "call aborted: x")
        self.assertNotEqual(evidence["refinement"]["first_response_sha256"],
                            evidence["refinement"]["revised_response_sha256"])
        self.assertEqual(used["arguments"]["amount_in"], 9)
        self.assertEqual([e["stage"] for e in events], ["replay_setup", "replay_setup"])
        self.assertEqual(len(journal["events"]), 2)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "ws").mkdir()
            scan = workspace(root / "ws")
            scan["packages"]["neutral-ledger"]["endpoints"].append(dict(name="init", abi=INIT_ABI))
            router = Router(root / "queue", provider="recorded", responses=[first, second])
            verdicts = [dict(status="not_reached", reason="a"), dict(status="not_reached", reason="b")]
            with patch.object(witness_replay, "replay", side_effect=lambda *a, **k: dict(verdicts.pop(0))):
                _, evidence = map_drafts._replay_with_refinement(
                    row, prog, witness, CLOSURE, scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", {},
                    root, router)
            self.assertEqual(evidence["status"], "not_reached")
            self.assertEqual(router.summary()["requests"], 2)  # Capped at one refinement.


class JournalReplay(unittest.TestCase):
    def test_recorded_journal_replays_offline_by_digest(self):
        from argparse import Namespace
        from srbl_core import hybrid
        from srbl_core.routing import Router
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            live = Router(root / "live", provider="recorded", responses=[SETUP, dict(SETUP, accounts=["other"])])
            live.request("replay_setup", dict(target="a"))
            live.request("replay_setup", dict(target="b"))
            args = Namespace(replay_journal=root / "live/router.json", mode="offline", provider="offline")
            (root / "out").mkdir()
            router = hybrid._router(args, root / "out")
            # Reverse order: answers follow the request digest, not the attempt order.
            self.assertEqual(router.request("replay_setup", dict(target="b"))["accounts"], ["other"])
            self.assertEqual(router.request("replay_setup", dict(target="a")), SETUP)
            with self.assertRaises(Exception):
                router.request("replay_setup", dict(target="c"))
            with self.assertRaisesRegex(Exception, "replays offline"):
                hybrid._router(Namespace(replay_journal=args.replay_journal, mode="hybrid", provider="codex"),
                               root / "other")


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


    def test_contract_address_alias_is_confirmed_natively(self):
        witness = dict(WITNESS, arguments=dict(WITNESS["arguments"], **{"@pool": 2}))
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            scan = workspace(root)
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True,
                           capture_output=True, text=True)
            result = witness_replay.replay(scan, "neutral-ledger", ABI, METHOD, FIELDS, "balances", witness,
                                           CLOSURE, root / "replay-cache")
        # The owner is the contract: both transfers are self-moves the host accepts.
        self.assertEqual(result["status"], "confirmed", result.get("reason"))
        self.assertEqual(result["observed"], dict(post_state="96", return_value="5"))

    def test_multi_module_setup_is_confirmed_where_zero_defaults_panic(self):
        from srbl_core.routing import Router
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            scan = multi_workspace(root / "ws")
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root / "ws", check=True,
                           capture_output=True, text=True)
            args = (scan, "neutral-exchange", MULTI_ABI, MULTI_METHOD, MULTI_FIELDS, "slots", WITNESS, MULTI_CLOSURE)
            bare = witness_replay.replay(*args, root / "bare")
            self.assertNotEqual(bare["status"], "confirmed", bare.get("reason"))
            router = Router(root / "queue", provider="recorded", responses=[SETUP])
            drafted = witness_replay.replay(*args, root / "drafted", router=router)
            self.assertEqual(drafted["status"], "confirmed", drafted.get("reason"))
            self.assertEqual(drafted["reachability"], "replayed")
            self.assertEqual(drafted["setup"]["status"], "drafted")
            self.assertEqual(drafted["observed"]["return_value"], "(5, 1)")
            # Offline replay reads the journaled setup and the cached verdict.
            again = witness_replay.replay(*args, root / "drafted", router=Router(root / "queue"))
            self.assertEqual(again, drafted)


if __name__ == "__main__":
    unittest.main()
