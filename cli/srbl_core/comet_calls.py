"""Comet conditional wrapper equations over universally quantified helper interfaces.

Keep the generated endpoint and TTL arithmetic unchanged. Quantify over all
external calls, including local helpers marked opaque by the boundary pass.
"""
from pathlib import Path
import re

from . import diverging_calls
from .blend_proofs import _FILES, _HASHES, _hash, _interface
from .evidence import fingerprint
from .execution import digest, require
from .pipeline import read


# These four exact files supply the only Lean text accepted by this generator.
_PINS = (
    "a08a116e928b87a403e90bcd3e0a2b07ecf66b2c962d704694bdaeaeea88507e",
    "682538371d0322262801c73de9897e7dd5b5570cd431f7ed1e23d97bc6a75964",
    "e2cf804af6d6a5b49928832e9b88e366f3231cebb54b6b52025f4f9a63b8b1b6",
    "fea912c08e636400f5c5209d8f665109e274e78f5b6416bb07b7341f3b842fe7",
)
_POOL = {
    "dep_lp_tokn_amt_out_get_tokn_in": "e token_in pool_amount_out max_amount_in user",
    "dep_tokn_amt_in_get_lp_tokns_out": "e token_in token_amount_in min_pool_amount_out user",
    "wdr_tokn_amt_in_get_lp_tokns_out": "e token_out pool_amount_in min_amount_out user",
    "wdr_tokn_amt_out_get_lp_tokns_in": "e token_out token_amount_out max_pool_amount_in user",
    "swap_exact_amount_in": "e token_in token_amount_in token_out min_amount_out max_price user",
    "join_pool": "e pool_amount_out max_amounts_in user",
    "init": "e controller tokens weights balances swap_fee",
}
_TOKEN = {"burn_from": "e spender src amount", "transfer_from": "e spender src dst amount"}
_BASE = "c_pool.comet.CometPoolContract."
_TRAIT = "Insts.Soroban_sdkTokenTokenInterface."
_ADDR = "soroban_sdk.address.Address"
_TYPES = {
    "e": "soroban_sdk.env.Env",
    "tokens": "soroban_sdk.vec.Vec " + _ADDR,
    "s": "soroban_sdk.storage.Storage",
    "i": "soroban_sdk.storage.Instance",
    "tu": "soroban_token_sdk.TokenUtils",
    "ev": "soroban_token_sdk.event.Events",
    **dict.fromkeys(("max_amounts_in", "weights", "balances"), "soroban_sdk.vec.Vec Std.I128"),
    **dict.fromkeys(("token_in", "token_out", "user", "controller", "spender", "src", "dst"), _ADDR),
}
_TTL = """
def CometCalls.threshold : Std.U32 := 518400#u32
def CometCalls.bump : Std.U32 := 535680#u32
theorem CometCalls.calc :
    c_pool.storage_types.SHARED_BUMP_AMOUNT = ok CometCalls.bump ∧
    c_pool.storage_types.SHARED_LIFETIME_THRESHOLD = ok CometCalls.threshold := by
  have hb : c_pool.storage_types.SHARED_BUMP_AMOUNT = ok CometCalls.bump := by
    unfold c_pool.storage_types.SHARED_BUMP_AMOUNT c_pool.storage_types.DAY_IN_LEDGERS CometCalls.bump
    rfl
  refine ⟨hb, ?_⟩
  simp only [c_pool.storage_types.SHARED_LIFETIME_THRESHOLD, hb, bind_ok,
    c_pool.storage_types.DAY_IN_LEDGERS, CometCalls.threshold, CometCalls.bump]
  rfl
"""


def _method(name):
    return _BASE + (_TRAIT if name in _TOKEN else "") + name


def _prelude(modules):
    require(tuple(map(_hash, modules)) == _PINS, "different Comet boundary modules")
    types, _, external, funs = modules
    # Retain exact generated definitions, excluding the unrelated dispatch wrappers.
    names = ["c_pool.storage_types." + k for k in ("DAY_IN_LEDGERS", "SHARED_BUMP_AMOUNT",
                                                  "SHARED_LIFETIME_THRESHOLD")]
    names += [_method(n) for n in (*_POOL, *_TOKEN)]
    defs = []
    for name in names:
        matches = re.findall(r"^def\s+" + re.escape(name) + r"\s.*?(?=\n\n)", funs, re.M | re.S)
        require(len(matches) == 1, "missing or ambiguous Comet definition")
        defs.append(matches[0])
    body = "noncomputable section\nnamespace contracts\n" + "\n\n".join(defs) + "\nend contracts"
    ops = [m.group() for m in re.finditer(r"^axiom\s+(\S+).*?(?=\n\n|\Z)", external, re.M | re.S)
           if m[1] in body]
    return _interface(types, "namespace contracts\nend contracts",
                      "open contracts\n" + "\n\n".join(ops), body) + _TTL


def _projection(name):
    args = (_POOL | _TOKEN)[name]
    variables = [*args.split(), "s", "i"]
    signer = "spender" if name in _TOKEN else "controller" if name == "init" else "user"
    premises = [
        f"{_ADDR}.require_auth {signer} = ok ()",
        "soroban_sdk.env.Env.storage e = ok s",
        "soroban_sdk.storage.Storage.instance s = ok i",
        "soroban_sdk.storage.Instance.extend_ttl i CometCalls.threshold CometCalls.bump = ok ()",
    ]
    if name in _POOL:
        package = "init" if name == "init" else "pool"
        rhs = f"c_pool.call_logic.{package}.execute_{name} {args}"
        effect = f"the wrapper propagates the full result of execute_{name} on the original arguments."
    else:
        variables.extend(["tu", "ev"])
        premises.extend([
            "c_pool.token_utility.check_nonnegative_amount amount = ok ()",
            f"{_ADDR}.Insts.CoreCloneClone.clone src = ok src",
            "c_pool.allowance.spend_allowance e src spender amount = ok ()",
            "c_pool.balance.spend_balance e src amount = ok ()",
            "soroban_token_sdk.TokenUtils.new e = ok tu",
            "soroban_token_sdk.TokenUtils.events tu = ok ev",
        ])
        if name == "transfer_from":
            premises.extend([f"{_ADDR}.Insts.CoreCloneClone.clone dst = ok dst",
                             "c_pool.balance.receive_balance e dst amount = ok ()"])
            rhs = "soroban_token_sdk.event.Events.transfer ev src dst amount"
            effect = "successful allowance and balance operations leave exactly the transfer event result."
        else:
            variables.extend(["total", "remaining"])
            premises.extend(["c_pool.metadata.get_total_shares e = ok total",
                             "soroban_token_sdk.event.Events.burn ev src amount = ok ()",
                             "(total - amount) = ok remaining"])
            rhs = "c_pool.metadata.put_total_shares e remaining"
            effect = ("given successful allowance, debit, burn event and checked subtraction, "
                      "the result equals the supply write for the old total minus the burned amount.")
    params = " ".join(f"({v} : {_TYPES.get(v, 'Std.I128')})" for v in variables)
    statement = f"∀ [ops : SDK] {params},\n" + " →\n".join([*premises, f"{_method(name)} {args} = {rhs}"])
    refs = [f"h{i}" for i in range(len(premises))]
    proof = "by\n  intro sdk " + " ".join([*variables, *refs]) + "\n  simp only [" + ", ".join(
        [_method(name), "bind_ok", "CometCalls.calc.1", "CometCalls.calc.2", *refs]) + "]"
    coverage = (f"After {signer} authorization and a successful instance TTL request "
                f"(threshold 518400, bump 535680), {effect}")
    return statement, proof, coverage


def candidates(scan, target, record, endpoint):
    package, name = target.split("::")
    boundary = endpoint.get("boundary_translation")
    if package != "contracts" or name not in (_POOL | _TOKEN) or not boundary:
        return []
    require(record["entrypoints"] == [target] and boundary["status"] == "conditional" and
            boundary["root"] == "contracts." + _method(name) and boundary["batch"] == 1 and
            not boundary["unresolved_calls"] and boundary["local_helpers"] and
            endpoint["source"]["file"] == boundary["file"] and
            endpoint["source"]["line"] == boundary["span"]["beg"]["line"],
            "unbound Comet conditional method")
    project = scan["packages"][package]
    run = Path(project["wasm"]["path"]).parents[2]
    base = run / "translation-repair" / package / "boundary"
    report = read(base / "report.json")
    require(report["translations"].get(name) == boundary, "changed Comet boundary report")
    batch = base / "batch-1"
    attempt = report["attempts"][0]
    pins = attempt["artifacts"]
    require(attempt["status"] == "generated" and
            attempt["lean"] == str(batch / "EndpointScan/Funs.lean") and
            digest(batch / "contract.llbc") == pins["contract.llbc"] and
            tuple(pins[f"EndpointScan/{file}.lean"] for file in _FILES) == _PINS,
            "changed Comet boundary extraction")
    modules = [(batch / "EndpointScan" / f"{file}.lean").read_bytes().decode() for file in _FILES]
    prelude = _prelude(modules)
    statement, proof, coverage = _projection(name)
    bindings = dict(zip(_HASHES, _PINS), prelude_sha256=_hash(prelude), llbc_sha256=pins["contract.llbc"],
                    boundary_sha256=fingerprint(boundary))
    diverging_calls.bind(bindings, batch / "contract.llbc")
    assumptions = diverging_calls.evidence(batch / "contract.llbc").get("assumptions", []) + [
        "Only the extracted wrapper and its TTL constants are checked. Local helper bodies are opaque.",
        "The abstract SDK and helper operations satisfy the successful result premises of the theorem.",
        "No physical ledger change, actual event, host or compiled execution equivalence follows.",
        "The boundary translation uses the extraction-only ethnum compatibility adjustment.",
    ]
    return [dict(name="CometCalls." + name, statement=statement, proof=proof, coverage=coverage,
                 prelude=prelude, scope="conditional", assumptions=assumptions, bindings=bindings)]
