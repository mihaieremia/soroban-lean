"""Find successful modeled calls. Only independently checked Lean statements earn credit."""
from .execution import require, run
from . import slot_model, storage_effects


def candidates(doc, effects, target):
    """Try a direct call, then one preceding success. Unknown is never unreachable."""
    methods = effects["endpoints"]
    def call(name, seed):
        return dict(endpoint=name, arguments={arg: seed for arg in methods[name]["inputs"]})

    for prefix in [None, *sorted(doc["transitions"])]:
        for start in sorted(doc["initializers"]):
            for seed in (1, 0):
                for amount in ((1, 0) if methods[target]["inputs"] else (0,)):
                    path = [call(start, seed)]
                    if prefix:
                        path.append(call(prefix, seed))
                    yield path + [call(target, amount)]


def expression(path, effects):
    """Bind each successful state. A failed prefix cannot witness a later call."""
    zero = "⟨" + ", ".join(["0"] * len(effects["fields"])) + "⟩"
    expr = ""
    for index, call in enumerate(path):
        name = call["endpoint"]
        method = effects["endpoints"][name]
        args = [str(call["arguments"][arg]) for arg in method["inputs"]]
        last = index == len(path) - 1
        function = "invoke_" if last and storage_effects.result_types(method["output"]) else "step_"
        state = zero if index == 0 else "s"
        term = " ".join([function + name, state, *args])
        expr = term if not index else f"({expr}).bind (fun s => {term})"
    return f"({expr}).isSome = true"


def search(doc, effects, library, out):
    """Lean evaluation only nominates indices into a fixed list of typed statements."""
    from itertools import islice
    choices = {name: list(islice(candidates(doc, effects, name), 64))
               for name in sorted(doc["transitions"])}
    src = out / "Search.lean"
    log = out / "search.log"
    lines = [slot_model.generate(effects), "open SlotModel"]
    for i, paths in enumerate(choices.values()):
        tests = ",\n".join(f"decide ({expression(path, effects)})" for path in paths)
        lines.append(f'#eval "SRBL_PATH {i} " ++ toString (([{tests}] : List Bool).idxOf true)')
    src.write_text("\n".join(lines) + "\n")
    run(["lake", "env", "lean", "--root", out, src], library, log, timeout=120)
    matches = [line.strip('"').split() for line in log.read_text().splitlines()
               if line.startswith('"SRBL_PATH ')]
    require(len(matches) == len(choices), "missing slot witness search output")
    found = {}
    for i, (name, paths) in enumerate(choices.items()):
        _, ident, value = matches[i]
        require(ident == str(i) and value.isdigit() and int(value) <= len(paths), "invalid slot search index")
        if int(value) < len(paths):
            found[name] = paths[int(value)]
    return found
