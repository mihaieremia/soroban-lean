"""Supply frame representations and reuse byte-identical parent definitions."""
import re



def lower(raw, parent):
    text = raw.replace("import Aeneas\n", "import StoreAdapters\n")
    shared, framed, parts = 0, 0, []
    for block in text.split("\n\n"):
        if block.startswith("/--") and block in parent:
            shared += 1
        elif "axiom core.result.Result.ok" in block or "axiom alloc.sync.Arc" in block:
            continue
        elif "axiom " in block:
            pos = block.index("axiom ")
            decl = block[pos:].removeprefix("axiom ")
            if not re.fullmatch(r"[a-zA-Z_.]+(?: \(\w+ : Type _\))* : Type", decl):
                raise ValueError(f"unrecognized external {decl}")
            parts.append("def " + decl.replace("Type _", "Type") + " := StorePayload")
            framed += 1
        else:
            parts.append(block)
    text = "\n\n".join(parts)
    if shared != 10 or framed != 26 or "axiom " in text or "sorry" in text:
        raise ValueError(f"shared declarations: {shared}, frame types: {framed}")
    return text


def host_methods(raw, caller, parent):
    """Reuse the concrete Caller extraction and isolate four macro-generated methods."""
    for block in caller.split("\n\n"):
        if block.startswith("/--") and block not in raw:
            raise ValueError("Wasmi declaration differs between extractions")
    parts = []
    for block in raw.split("\n\n"):
        if "def core.option.Option.ok_or_else" in block and block not in parent:
            raise ValueError("different Option::ok_or_else")
        if ("FuelRefillableCallerAHost" in block or
                "CallerAHost.Insts.Soroban_env_hostVmFuel_refillableFuelRefillable." in block):
            parts.append(block)
    if len(parts) != 16 or any("sorry" in p or "axiom " in p for p in parts):
        raise ValueError("unexpected wrapper translation")
    return """import Projection
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.style.longLine false
set_option linter.concreteInstances false
set_option linter.unusedVariables false
namespace srbl_host30
variable [StoreProjection]

""" + "\n\n".join(parts) + "\n\nend srbl_host30\n"
