"""Structural call and value flow through SDK-generated Wasm-target dispatchers."""
from .storage_transition import path, require


def _calls(scope, fn, inputs):
    body = fn["body"]["Structured"]
    require(body["locals"]["arg_count"] == len(inputs), "dispatcher arity mismatch")
    local = dict(enumerate(inputs, 1))
    steps = []
    ops = body["body"]["statements"]
    require(ops[-1]["kind"] == "Return", "missing dispatcher return")
    for stmt in ops[:-1]:
        op = stmt["kind"]
        require(isinstance(op, dict) and len(op) == 1, "unsupported dispatcher control flow")
        if "StorageLive" in op or "StorageDead" in op:
            local.pop(next(iter(op.values())), None)
        elif "Assign" in op:
            dst, expr = op["Assign"]
            if "Ref" in expr:
                value = scope.rhs(expr, local)
            elif "Use" in expr:
                operand = expr["Use"][0]
                place = operand["Move"] if "Move" in operand else operand["Copy"][0]
                value = local[place["kind"]["Local"]]
            else:
                raise ValueError("unsupported dispatcher assignment")
            local[dst["kind"]["Local"]] = value
        elif "Call" in op:
            call = op["Call"]
            cleanup = call["on_unwind"]["statements"]
            require(cleanup[-1]["kind"] == "UnwindResume" and
                    all("StorageDead" in s["kind"] for s in cleanup[:-1]), "dispatcher unwind effects")
            target = call["call"]["func"]["Regular"]["kind"]["Fun"]
            callee = scope.decl("fun", target)
            parts = callee["item_meta"]["name"]
            name = path([p for p in parts if "Ident" in p])
            args = [local[a["Move"]["kind"]["Local"]] for a in call["call"]["args"]]
            step = dict(declaration=target, callee=name, statement=stmt["id"], arguments=args,
                        result=f"result{len(steps)}")
            steps.append(step)
            local[call["dest"]["kind"]["Local"]] = step["result"]
        else:
            raise ValueError("unsupported dispatcher operation")
    require(steps and local.get(0) == steps[-1]["result"], "different dispatcher return")
    return steps


def validate(scope, fn, method):
    """Match the selected declaration and track argument identities, without executing conversions."""
    exports = [f for f in scope.data["fun_decls"] if f and f["item_meta"]["is_local"]
               and any(a.get("Builtin", {}).get("ExportName", {}).get("name") == method
                       for a in f["item_meta"]["attr_info"]["attributes"])]
    require(len(exports) == 1 and exports[0]["signature"]["abi"] == "C", "missing or ambiguous Rust export")
    export, = exports
    count = len(fn["signature"]["inputs"]) - 1
    require(count >= 0, "missing Env")
    words = [f"word{i}" for i in range(count)]
    outer = _calls(scope, export, words)
    require(len(outer) == 2 and outer[0]["callee"] == "soroban_sdk::env::default" and
            outer[0]["arguments"] == [] and outer[1]["arguments"] == ["result0", *words],
            "different export argument flow")
    raw = scope.decl("fun", outer[1]["declaration"])
    require(raw["item_meta"]["is_local"], "unresolved raw dispatcher")
    inner = _calls(scope, raw, ["env", *words])
    require(len(inner) == 3 + 2 * count and inner[0]["callee"] == "soroban_sdk::env::clone" and
            inner[0]["arguments"] == ["env"], "unexpected dispatcher setup")
    decoded = []
    for i, word in enumerate(words):
        convert, unwrap = inner[1+2*i:3+2*i]
        require(convert["callee"] == "soroban_sdk::try_from_val_for_contract_fn::try_from_val_for_contract_fn"
                and convert["arguments"] == ["env", word]
                and unwrap["callee"] == "soroban_sdk::unwrap::unwrap_optimized"
                and unwrap["arguments"] == [convert["result"]], "different ABI input conversion")
        decoded.append(unwrap["result"])
    invoke, encode = inner[-2:]
    require(invoke["declaration"] == fn["def_id"] and invoke["arguments"] == ["result0", *decoded],
            "different dispatched implementation or argument order")
    require(encode["callee"] == "soroban_sdk::into_val_for_contract_fn::into_val_for_contract_fn" and
            encode["arguments"] == [invoke["result"], "env"], "different ABI return conversion")
    return dict(status="structural", export=export["def_id"], method=method, outer=outer, inner=inner,
                implementation=fn["def_id"], conversion_semantics="open", compiled_execution="open")
