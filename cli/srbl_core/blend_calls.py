"""Success and propagation laws for Blend endpoint bodies with opaque local calls.

Only declarations from a pinned Aeneas boundary batch are elaborated. The
opaque operations are universally quantified. No modeled balance or effect
is substituted for a helper that has not been translated.
"""
from hashlib import sha256
from pathlib import Path
import re

from . import blend_codec, blend_proofs
from . import diverging_calls
from .evidence import fingerprint
from .execution import digest, require
from .pipeline import read


_BACKSTOP = ("add_reward", "claim", "deposit", "dequeue_withdrawal", "distribute", "donate",
             "draw", "gulp_emissions", "queue_withdrawal", "remove_reward", "withdraw")
_POOL = ("bad_debt", "claim", "flash_loan", "gulp_emissions", "set_emissions_config",
         "set_reserve", "submit", "submit_with_allowance")
_METHODS = {"backstop": _BACKSTOP, "pool": _POOL}
_PREFIX = {"backstop": "contract.BackstopContract.Insts.BackstopContractBackstop.",
           "pool": "contract.PoolContract.Insts.PoolContractPool."}
_ADDR = "soroban_sdk.address.Address"
_AUTH = _ADDR + ".require_auth "
_CLONE = _ADDR + ".Insts.CoreCloneClone"
_EQ = _ADDR + ".Insts.CoreCmpPartialEqAddress"
_F = "«from»"


def _law(package, name):
    """Specify the path independently of the extracted Lean statement."""
    checks = ["storage.extend_instance e = ok ()"]
    binders = []
    tail = ""
    if package == "pool":
        if name.startswith("submit"):
            flag = "true" if name.endswith("_allowance") else "false"
            binders.append("(different : Bool)")
            checks.extend([_AUTH + "spender = ok ()",
                           f"core.cmp.PartialEq.ne.trait_default {_EQ} {_F} spender = ok different",
                           f"(different = true → {_AUTH}{_F} = ok ())"])
            value = f"pool.submit.execute_submit e {_F} spender «to» requests {flag}"
            coverage = ("The wrapper forwards the positions result with allowance mode " + flag +
                        " after spender authorization. The sender authorization premise is needed "
                        "only for a comparison reporting distinct addresses.")
            tail = "\n  all_goals simp_all [bind_ok]"
        elif name == "flash_loan":
            checks.append(_AUTH + _F + " = ok ()")
            value = f"pool.submit.execute_submit_with_flash_loan e {_F} flash_loan requests"
            coverage = "The authorized flash loan returns the submit helper's result for the given loan and requests."
        elif name == "bad_debt":
            value = "pool.bad_debt.bad_debt e user"
            coverage = "After successful instance extension the exact result for the specified user is propagated."
        elif name == "set_emissions_config":
            binders.append(f"(admin : {_ADDR})")
            checks.extend(["storage.get_admin e = ok admin", _AUTH + "admin = ok ()"])
            value = "emissions.manager.set_pool_emissions e res_emission_metadata"
            coverage = "Authorization of the retrieved administrator lets the emissions configuration result propagate."
        else:
            amount = "index" if name == "set_reserve" else "quantity"
            typ = "Std.U32" if name == "set_reserve" else "Std.I128"
            binders.append(f"({amount} : {typ})")
            if name == "claim":
                checks.extend([_AUTH + _F + " = ok ()",
                               f"emissions.distributor.execute_claim e {_F} reserve_token_ids «to» = ok quantity",
                               f"events.PoolEvents.claim e {_F} reserve_token_ids quantity = ok ()"])
            elif name == "set_reserve":
                checks.extend(["pool.config.execute_set_reserve e asset = ok index",
                               "events.PoolEvents.set_reserve e asset index = ok ()"])
            else:
                require(name == "gulp_emissions", "unsupported pool call")
                checks.extend(["emissions.manager.gulp_emissions e = ok quantity",
                               "events.PoolEvents.gulp_emissions e quantity = ok ()"])
            value = "ok " + amount
            coverage = f"The returned {amount} equals the helper output supplied to the successful {name} event."
    elif name in ("add_reward", "remove_reward"):
        add = name == "add_reward"
        address = "to_add" if add else "to_remove"
        checks.append(f"{_CLONE}.clone {address} = ok {address}")
        if add:
            checks.append(f"core.option.Option.Insts.CoreCloneClone.clone {_CLONE} to_remove = ok to_remove")
            checks.append("emissions.manager.add_to_reward_zone e to_add to_remove = ok ()")
            value = "events.BackstopEvents.rw_zone_add e to_add to_remove"
        else:
            checks.append("emissions.manager.remove_from_reward_zone e to_remove = ok ()")
            value = "events.BackstopEvents.rw_zone_remove e to_remove"
        coverage = "With identity cloning and successful reward-zone update, the event result on the original arguments propagates."
    elif name in ("donate", "draw", "dequeue_withdrawal"):
        if name != "draw":
            checks.append(_AUTH + _F + " = ok ()")
        if name != "dequeue_withdrawal":
            checks.append(_AUTH + "pool_address = ok ()")
        if name == "draw":
            checks.append("backstop.fund_management.execute_draw e pool_address amount «to» = ok ()")
            value = "events.BackstopEvents.draw e pool_address «to» amount"
        else:
            module = "withdrawal" if name == "dequeue_withdrawal" else "fund_management"
            checks.append(f"backstop.{module}.execute_{name} e {_F} pool_address amount = ok ()")
            value = f"events.BackstopEvents.{name} e pool_address {_F} amount"
        coverage = f"After authorization and successful {name} execution, the wrapper returns the event result on the original pool, party and amount."
    elif name == "gulp_emissions":
        binders.append("(b p : Std.I128)")
        checks.extend([_AUTH + "pool = ok ()", "emissions.manager.gulp_emissions e pool = ok (b, p)",
                       "events.BackstopEvents.gulp_emissions e pool b p = ok ()"])
        value = "ok p"
        tail = ("\n  change (do events.BackstopEvents.gulp_emissions e pool b p; ok p) = ok p"
                "\n  simp only [h3, bind_ok]")
        coverage = "The event uses both emission amounts in order and the wrapper returns the pool component."
    else:
        typ = "backstop.user.Q4W" if name == "queue_withdrawal" else "Std.I128"
        binders.append(f"(quantity : {typ})")
        if name != "distribute":
            checks.append(_AUTH + _F + " = ok ()")
        if name == "claim":
            operation = f"emissions.claim.execute_claim e {_F} pool_addresses min_lp_tokens_out"
            event = f"{_F} quantity"
        elif name == "distribute":
            operation, event = "emissions.manager.distribute e", "quantity"
        else:
            require(name in ("deposit", "queue_withdrawal", "withdraw"), "unsupported backstop call")
            module = "deposit" if name == "deposit" else "withdrawal"
            operation = f"backstop.{module}.execute_{name} e {_F} pool_address amount"
            event = f"pool_address {_F} amount quantity" + (".exp" if name == "queue_withdrawal" else "")
        checks.extend([operation + " = ok quantity", f"events.BackstopEvents.{name} e {event} = ok ()"])
        value = "ok quantity"
        coverage = ("The returned queue entry is unchanged and its expiry is the event argument."
                    if name == "queue_withdrawal" else
                    f"The {name} output equals the helper amount used by the successful event.")
    return binders, checks, value, coverage, tail


def _definition(text, name):
    found = re.findall(r"^def " + re.escape(name) + r"\s.*?(?=\n\n|\Z)", text, re.S | re.M)
    require(len(found) == 1, "missing or ambiguous Blend wrapper")
    return found[0]


def _projection(package, name, modules):
    types_external, types, external, funs = modules
    method = _PREFIX[package] + name
    body = _definition(funs, method)
    # Use the exact endpoint body. Restrict its imports to the referenced
    # operations, excluding unneeded ABI dispatchers and sibling endpoints.
    extra = ""
    if name in ("add_reward", "remove_reward"):
        extra = _definition(funs, _CLONE) + "\n\n"
    if name.startswith("submit"):
        marker = "impl_def " + _EQ + " :"
        require(funs.count(marker) == 1, "unexpected address dictionary")
        definition = funs[funs.index(marker):].split("\n\n", 1)[0]
        # The trait macro needs an explicit SDK parameter for its default ne.
        extra = definition.replace(marker, "impl_def " + _EQ + " [SDK] :") + "\n\n"
    local = f"noncomputable section\nnamespace {package}\n" + extra + body + f"\nend {package}\n"
    needed = set(re.findall(r"\b[\w.]+\.[\w.]+", local))
    declarations = [m[0] for m in re.finditer(r"^axiom\s+(\S+).*?(?=\n\n|\Z)", external, re.M | re.S)
                    if m[1] in needed]
    subset = f"open {package}\n\n" + "\n\n".join(declarations)
    prelude = blend_codec.interface(types_external, types, subset, local)
    prop, proof, coverage = _statement(method, body, package, name)
    return dict(prelude=prelude, statement=prop, proof=proof, coverage=coverage,
                name="BlendCalls." + package + "." + name, scope="conditional")


# Freeze the current method, helper graph, ABI and all four generated modules.
_PINS = {
    "backstop::add_reward": "5a0da75bec9e2edb3675bb87f65e3f75007fdf00938523244d19fd7b2d5c7ac2",
    "backstop::claim": "544bae5f037d0d539a8b9251063c628fb05a10f7a71c2fa3244efffea2227424",
    "backstop::deposit": "578fa4461b0df922abed9e3fd2f67900af9106e019fa169c74c67644c5bc56e2",
    "backstop::dequeue_withdrawal": "c8a9045d7c5750bcafc05d1d52bbddef3fb4b69c8be6c8c4bc1fa9d3d680dee8",
    "backstop::distribute": "330a98fe57a31baaf396d1f3e5d88af0876663889576608afc0eb0bafcb55bf3",
    "backstop::donate": "0c5a27837ee9ce513b18cc5410f8573e8c6e0b14d469d9bd3994ff4e8904a0bc",
    "backstop::draw": "15113bf02efcde323e2b28ca6cdb1b8c1bffd1998612644f1881a518cadca856",
    "backstop::gulp_emissions": "be4a7666c3dbb81273e88da477daa648fabcf7384fa689729491888680288d17",
    "backstop::queue_withdrawal": "7618bedbf27fca6f3b8a2fb75bebd4410924fe3cdd5c5bb9d01f9670a84497aa",
    "backstop::remove_reward": "78e93dcfb06bed18859bfa1f8990a2dc7851c0dfa99d88da5fe9307645063365",
    "backstop::withdraw": "1739a1b55586ece6b499b6940af4d3edca22a56c4c5a4e0badb4d5cc77aed0e1",
    "pool::bad_debt": "8b9970b092181a7fce2f76d5b35c4a6cff2afea3bdcde5c53b06eafe4c7bc8ef",
    "pool::claim": "ba894e88b45eb9bd6a1b7aa019eefc204b2b5ac85a3d46e4a0fe7aa8b7543a9b",
    "pool::flash_loan": "3933a98cfb1666cdd5b5dc4d7410df55626912cadc195f7e480d3c697c60c564",
    "pool::gulp_emissions": "830c8108b566bf517b70b3db75b139e3cb49af2a1b45690fc841547c4b64feff",
    "pool::set_emissions_config": "167bcc1e55a210cf6f80331ddcc5b8a773b9118e4f768f76382a3aea0311d786",
    "pool::set_reserve": "514225100b12d3a0d49e771000c01fe6cc6f73902ca124a9004012493881b9b6",
    "pool::submit": "824184391bf5de98ca861c30bcf2d1aa5ff83dca74e19051e0cb15ae32bd57b7",
    "pool::submit_with_allowance": "c342ab511056c845d9410d4bf41f47667593ec3a7d668d4acd128bcbd22c6021",
}


def _statement(method, body, package, name):
    """The independently specified law applied to the exact endpoint signature."""
    args = body.split(" := do")[0].split(": Result")[0]
    params = re.findall(r"\(([^():]+?) : ([^()]+?)\)", " ".join(args.split()))
    require(params and params[0] == ("e", "soroban_sdk.env.Env"), "unexpected method signature")
    binders, checks, value, coverage, tail = _law(package, name)
    inputs = " ".join(f"({arg} : {typ})" for arg, typ in params)
    invocation = method + " " + " ".join(arg for arg, _ in params)
    prop = f"∀ [host : SDK] {inputs} {' '.join(binders)},\n" + " →\n".join(checks + [invocation + " = " + value])
    hypotheses = [f"h{i}" for i in range(len(checks))]
    variables = [arg for arg, _ in params] + [n for b in binders for n in b[1:].split(" : ")[0].split()]
    proof = "by\n  intro host " + " ".join([*variables, *hypotheses]) + "\n  "
    if name.startswith("submit"):
        proof += "cases different <;> "
    proof += f"simp only [bind_ok, {method}, {', '.join(hypotheses)}]" + tail
    return prop, proof, coverage


# The same laws over the native endpoint extraction. Each pin freezes the
# method, helper graph, ABI and all four generated modules of one scan.
_NATIVE_PINS = {
    "backstop::add_reward": "6db3bde56127856a8330a12b7c764b5e6a1c2d7ab96b57d91a1bd6be4fbbb267",
    "backstop::claim": "4e622e2842968ec4e9f4a7d6c9df199b047d2b90d060e217d6097196436dc2ca",
    "backstop::deposit": "fee375fe9ad08dcbed9ead9bcb148640ff7d8d245332fa225dfac068f9ec744e",
    "backstop::dequeue_withdrawal": "e4f36adb607ec9a3c8ac81559bcfa81d4a88c05d586d13c6f94a68dc49839c88",
    "backstop::distribute": "d35c2213ea50f1074796119b0493111229330ef940047131d6179fbab30c851f",
    "backstop::donate": "8bfbe0819343008cf6ada21671f0b9c3e0b3589b0e7d2cc155169be07c70827c",
    "backstop::draw": "6f13a1dabe4eb0d457c0b9f28f2cbb18057d9f35560da6ddad27eeb15e16805f",
    "backstop::gulp_emissions": "79bd508a8dc00b2c6c7e30daf4b10b78c8d54cd3b9fd675d20472e9c7becf2a6",
    "backstop::queue_withdrawal": "ac33b5fef39850e8f8951d3a7b1441bcfa6de5ddcd58e0b71836abec35c54eab",
    "backstop::remove_reward": "492c1b7fbf3d8be9af9b9219350b04c10d54330fc84ed185e51b29812c340e50",
    "backstop::withdraw": "8a9d8a6d6f7212b77cfa43d3c4ad90ab097e60ec77cd1e05702c86e61bdeeac4",
    "pool::bad_debt": "f0b7389cb7d2164c398a6933541c8cc1a131fc98dfd360fc3f76fdb51927ab1c",
    "pool::claim": "eda086f3a179c03c04a80bb939252282a90fde372f2dcc49e9ca05177f05fa5e",
    "pool::flash_loan": "82eeca0bfbfc5411b9e0998dcfde34b5860b8cff6a1cb0bfd77ca5194565a412",
    "pool::gulp_emissions": "7ac3ba7459d0fa1af872f959f4217f42c12180c9dac38a1c3c18905c011c3e0e",
    "pool::set_emissions_config": "6a6e4c5bbc3c17567c42a194bfb29e8350b9bbda1996113522451c41214006de",
    "pool::set_reserve": "f358720f1d2894d90a8a6383d59a418ba559a6355bab2e1d58f08c175558cb55",
    "pool::submit": "c23d8272b72e06abeb20c5723aeb302a21d3573b0398ce4feaaac05010db969a",
    "pool::submit_with_allowance": "eddc1117b634efd217d9628df2ca78fe87d7c9ae41a81607c5c7b9e0aa91e2fc",
}


def _native(scan, target, endpoint):
    package, name = target.split("::")
    modules, bindings, ev, llbc, method = blend_proofs.native(scan, target, endpoint)
    require(blend_proofs._pin(endpoint, bindings) == _NATIVE_PINS[target], "different native Blend binding")
    diverging_calls.bind(bindings, llbc)
    relative = method.split(".", 1)[1]
    body = _definition(modules[-1], relative)
    statement, proof, coverage = _statement(method, body, package, name)
    prelude = blend_proofs._interface(*modules)
    bindings["prelude_sha256"] = blend_proofs._hash(prelude)
    graph = endpoint["closure"]
    assumptions = diverging_calls.evidence(llbc).get("assumptions", []) + [
        "Conditional law over the native translation with the extraction-only ethnum compatibility patch. "
        "Only the endpoint body is unfolded. Every helper result is an explicit premise.",
        f"The helper graph is {graph['status']} with {len(graph['unresolved'])} unresolved or generated "
        "dependencies, so helper premises are not discharged from source.",
        "External types use distinct nominal handles. The theorem quantifies over SDK operations. "
        "It does not establish ledger effects, host behavior or Wasm correspondence.",
    ]
    return [dict(name="BlendCalls." + package + "." + name, statement=statement, proof=proof,
                 coverage=coverage, scope="conditional", prelude=prelude, assumptions=assumptions,
                 bindings=bindings)]


def candidates(scan, target, record, endpoint):
    """Elaborate one trusted method from its exact boundary or native extraction."""
    if endpoint.get("translation") == "translated":
        return _native(scan, target, endpoint) if target in _NATIVE_PINS else []
    if target not in _PINS or "boundary_translation" not in endpoint:
        return []
    package, name = target.split("::")
    project = scan["packages"][package]
    rows = [e for e in project["endpoints"] if e["name"] == name]
    graph = endpoint["closure"]
    root = graph["root"]
    evidence = endpoint["boundary_translation"]
    require(record["entrypoints"] == [target] and len(rows) == 1 and
            fingerprint(rows[0]["abi"]) == endpoint["abi_sha256"] and rows[0]["generated_roots"] == [root] and
            evidence["root"] == package + "." + _PREFIX[package] + name and
            evidence["rust"] == root["path"] and evidence["file"] == root["file"] and
            evidence["span"]["beg"]["line"] == root["line"] and evidence["status"] == "conditional" and
            evidence["proof"] == "open" and evidence["local_helpers"], "different helper boundary")
    workspace = Path(scan["workspace"]).resolve()
    for location in [endpoint["source"], *graph["helpers"]]:
        path = workspace / location["file"]
        require(path.resolve(strict=True) == path and path.is_relative_to(workspace) and
                digest(path) == location["source_sha256"], "changed Blend source")
    run = Path(project["wasm"]["path"]).resolve(strict=True).parents[2]
    base = run / "translation-repair" / package / "boundary"
    report = read(base / "report.json")
    require(report["translations"][name] == evidence, "different boundary report")
    batch = evidence["batch"]
    directory = base / f"batch-{batch}"
    require(type(batch) is int and 1 <= batch <= len(report["attempts"]) and
            directory.resolve(strict=True) == directory, "invalid boundary batch")
    attempt = report["attempts"][batch - 1]
    require(attempt["mode"] == "boundary" and attempt["status"] == "generated" and
            Path(attempt["lean"]) == directory / "EndpointScan/Funs.lean", "unbound Blend call")
    pins = attempt["artifacts"]

    def checked(filename):
        path = directory / filename
        require(path.resolve(strict=True) == path, "unexpected link in Blend batch")
        raw = path.read_bytes()
        require(sha256(raw).hexdigest() == pins[filename], "changed Blend boundary module")
        return raw

    modules = [checked("EndpointScan/" + fn + ".lean").decode() for fn in blend_proofs._FILES]
    bindings = dict(zip(blend_proofs._HASHES, map(blend_proofs._hash, modules)))
    require(blend_proofs._pin(endpoint, bindings) == _PINS[target], "different Blend boundary binding")
    bindings["llbc_sha256"] = sha256(checked("contract.llbc")).hexdigest()
    diverging_calls.bind(bindings, directory / "contract.llbc")
    item = _projection(package, name, modules)
    bindings["prelude_sha256"] = blend_proofs._hash(item["prelude"])
    assumptions = diverging_calls.evidence(directory / "contract.llbc").get("assumptions", []) + [
        "Conditional wrapper only. The original boundary translation used the ethnum compatibility adjustment.",
        "The theorem quantifies over SDK and local operations with nominal external types and explicit "
        "call-result premises. It does not implement these operations or establish their ledger effects.",
        "Opaque local operations include " + ", ".join(evidence["local_helpers"]) + ".",
        "Host, codec and Wasm correspondence remain open.",
    ]
    if name.startswith("submit"):
        assumptions.append("The generated address comparison dictionary takes an explicit SDK interface parameter.")
    return [dict(item, assumptions=assumptions, bindings=bindings)]
