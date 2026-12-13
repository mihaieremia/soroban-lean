"""Mutation checks against actual replay reports, never a synthesized certificate."""
import argparse
import json
from pathlib import Path
import tempfile

from run import COMPONENTS, assemble, read, render


def controls(source):
    baseline = assemble(source)
    summary = render(baseline)
    assert len(baseline["component_statement_hashes"]) == baseline["component_statement_count"]
    assert summary.count("### ") == len(baseline["target"]["duties"])
    assert all(f'**{value}**' in summary for value in baseline["target"]["duties"].values())
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        for key in ["replay", *COMPONENTS]:
            (base / key).mkdir()
            (base / key / "report.json").write_bytes((source / key / "report.json").read_bytes())
        assert assemble(base) == baseline

        def reject(key, edit):
            path = base / key / "report.json"
            original = path.read_bytes()
            data = read(path)
            edit(data)
            path.write_text(json.dumps(data))
            try:
                assemble(base)
            except ValueError:
                return
            finally:
                path.write_bytes(original)
            raise AssertionError(f"unrejected mutation in {key}")

        def forged(data):
            row, = [r for r in data["imports"] if r["id"] == "x.3"]
            row.update(status="proved", certificate="body",
                       duties=dict.fromkeys(row["duties"], "proved"))
            data["coverage"].update(proved=1, open=199)

        reject("replay", forged)
        reject("replay", lambda d: d.update(protocol=29))
        reject("replay", lambda d: d["graph"].update(graph="unverified"))
        reject("replay", lambda d: d["evidence"].pop("body"))
        reject("replay", lambda d: d["evidence"]["state"].update(assumptions=[]))
        reject("replay", lambda d: d["imports"][0]["duties"].update(rollback="proved"))
        reject("replay", lambda d: d["imports"][0].update(certificate="body"))
        reject("replay", lambda d: d["imports"][0]["evidence"].append("body"))
        reject("replay", lambda d: d["imports"][0]["duties"].pop("rollback"))
        reject("replay", lambda d: d["imports"][0].update(name="other"))
        reject("replay", lambda d: d["imports"].pop())
        reject("replay", lambda d: d.update(status="complete"))
        reject("replay", lambda d: d["coverage"].update(proved=1))
        for key in ("evaluation", "effects"):
            reject(key, lambda d: d.update(closed_agreement_rejected=False))
            reject(key, lambda d: d.update(root="SorobanUniversal.assemble"))
            reject(key, lambda d: d["dependencies"].remove(d["root"]))
            reject(key, lambda d: d["dependencies"].append(baseline["proof_graph"]["separate"][0]))
        reject("handles", lambda d: d.update(machine_link=False))
        reject("handles", lambda d: d.update(theorems={}))
        for key in COMPONENTS:
            reject(key, lambda d: d.update(production_import_equivalence="proved"))
            reject(key, lambda d: d.update(pins={}))
            if key != "family":
                reject(key, lambda d: d.pop("assumptions"))
                reject(key, lambda d: d.update(assumptions=[" "]))
            if baseline["components"][key]["open"]:
                reject(key, lambda d: d.update(open=[]))
    print("Registry, scope, coverage, component promotion and source-pin controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    controls(parser.parse_args().out)
