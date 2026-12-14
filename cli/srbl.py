"""Stellar contract verification with Charon, Aeneas, and Lean."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import traceback

from srbl_core import __version__, project, templates, workflow
from srbl_core.agents import assist, propose, prove
from srbl_core.check import check, inspect_run, result as check_result
from srbl_core.goals import SCOPES
from srbl_core.demo import DEMOS, demo
from srbl_core.execution import CheckError, doctor, require
from srbl_core.extraction import discovered_calls, extract, inventory
from srbl_core.manifest import MANIFEST, load, project_path
from srbl_core.planning import plan, start
from srbl_core.providers import provider_availability
from srbl_core.scan import scan_workspace
from srbl_core.suite import run_suite
from srbl_core.verify import verify


class Parser(argparse.ArgumentParser):
    def error(self, message):
        if "--json" in sys.argv and sys.argv[1] in (*workflow.COMMANDS, "verify", "pipeline", "stateful", "qualify", "prove", "statements"):
            print(json.dumps({"status": "error", "exit_code": 2, "diagnostics": [message]}))
            self.exit(2)
        if "--json" in sys.argv and sys.argv[1] in ("check", "start", "demo", "assist", "review", "explain", "bundle", "recheck"):
            print(json.dumps(check_result(2, [], [message])))
            self.exit(2)
        super().error(message)


class InternalError(Exception):
    """A KeyError/TypeError/IndexError/AttributeError escaped srbl_core."""


def _located(error):
    """Exception type and innermost frame, e.g. KeyError: 'bind' at srbl_core/x.py:96 in f."""
    frames = traceback.extract_tb(error.__traceback__)
    where = ""
    if frames:
        frame = frames[-1]
        path = Path(frame.filename)
        try:
            path = path.relative_to(Path(__file__).resolve().parent)
        except ValueError:
            pass
        where = f" at {path}:{frame.lineno} in {frame.name}"
    return f"internal error: {type(error).__name__}: {error}{where}"


def main():
    parser = Parser(prog="srbl", description=__doc__)
    parser.add_argument("--version", action="version", version=f"srbl {__version__}")
    subs = parser.add_subparsers(dest="command", required=True)
    for name, description in (
        *workflow.COMMANDS.items(),
        ("bench", "Repeat the pinned property panel from a trusted checkout"),
        ("bundle", "Package a supported check for offline reproduction"),
        ("recheck", "Rebuild a supported bundle from trusted local inputs"),
        ("review", "Copy an unsigned review draft from a completed check"),
        ("explain", "Inspect the recorded scope of a property"),
        ("pipeline", "Inventory a workspace and qualify its bound contracts offline"),
        ("stateful", "Check generated stateful drafts against extracted methods"),
        ("qualify", "Automatically repeat and compare scoped proofs offline"),
        ("check", "Rebuild and evaluate requested evidence scopes"),
        ("host", "List protocol 30 imports and decoded Lean model references"),
        ("scalar", "Draft a u32 arithmetic or rounded fee rule"),
        ("start", "Draft obligations across a local Cargo workspace"),
        ("demo", "List or run offline examples from the wheel"),
        ("assist", "Preview or draft advisory stages without changing a project"),
        ("init", "Create a manifest or scaffold an audit around an existing contract"),
        ("doctor", "Check local tool availability and extraction versions"),
        ("discover", "Read the public endpoints from local Soroban Wasm"),
        ("scan", "Build workspace contracts and try to extract every public endpoint to Lean"),
        ("plan", "Draft obligations from a scan and attributed requirements"),
        ("extract", "Generate Lean and external binding templates in a new directory"),
        ("verify", "Run native, Wasm, extraction, and Lean checks"),
        ("propose", "Draft Lean proof obligations using an optional provider"),
        ("prove", "Try bounded tactic drafts against a fixed Lean theorem"),
        ("statements", "Generate a candidate lock for reviewing theorem statements"),
        ("suite", "Run cross-contract Wasm regressions and audit existing Lean models"),
        ("skills", "List, show or select the security skills sent to providers"),
    ):
        sub = subs.add_parser(name, help=description)
        sub.add_argument("--json", action="store_true", help="Write machine-readable results to stdout")
        if name in ("init", "doctor", "extract", "verify", "propose", "prove", "statements"):
            sub.add_argument("--manifest", type=Path, default=None if name in ("doctor", "verify") else Path(MANIFEST))
        if name in workflow.COMMANDS:
            workflow.configure(name, sub)
        if name == "skills":
            sub.add_argument("action", choices=("list", "show", "select"))
            sub.add_argument("name", nargs="?", help="Skill name for show")
            sub.add_argument("--stage", help="Provider stage for select")
            sub.add_argument("--packet", type=Path, help="JSON packet file for select")
            sub.add_argument("--mode", choices=("auto", "off", "all"), default="auto")
        if name == "pipeline":
            from srbl_core import pipeline
            pipeline.configure(sub)
        if name == "stateful":
            from srbl_core import stateful
            stateful.configure(sub)
        if name == "bench":
            sub.add_argument("--panel", type=Path, required=True)
            sub.add_argument("--cache", type=Path, default=Path(".srbl/panel/frozen"))
            sub.add_argument("--out", type=Path)
            sub.add_argument("--offline", action="store_true", default=True)
        if name == "bundle":
            sub.add_argument("--run", type=Path, required=True)
            sub.add_argument("--out", type=Path, required=True)
        if name == "recheck":
            sub.add_argument("bundle", type=Path)
            sub.add_argument("--technical", action="store_true")
            sub.add_argument("--require", action="append", choices=SCOPES, default=[])
            sub.add_argument("--out", type=Path)
            sub.add_argument("--soroban-lean", type=Path)
            sub.add_argument("--offline", action="store_true", default=True)
        if name in ("review", "explain"):
            sub.add_argument("--run", type=Path, required=True)
            if name == "review":
                sub.add_argument("--out", type=Path, required=True)
            else:
                sub.add_argument("--property", required=True)
        if name in ("check", "qualify"):
            sub.add_argument("--manifest", type=Path, default=Path(MANIFEST))
            sub.add_argument("--formal-spec", type=Path, help="Bind explicit Lean propositions to goals and extracted methods")
            for key in ("goals", "signatures", "artifact", "certificate", "out"):
                sub.add_argument("--" + key, type=Path)
            if name == "check":
                sub.add_argument("--review", type=Path)
                sub.add_argument("--technical", action="store_true", help="Report technical scope without release approval")
            else:
                sub.add_argument("--expect", help="Require a matching qualification receipt SHA-256")
            sub.add_argument("--offline", action="store_true", help="Use cached dependencies (default)")
            sub.add_argument("--require", action="append", choices=SCOPES, default=[])
        if name == "host":
            sub.add_argument("--wasm", type=Path)
            sub.add_argument("--lean", type=Path, help="write candidate aliases to a new Lean file")
        if name == "scalar":
            sub.add_argument("--manifest", type=Path, default=Path(MANIFEST))
            for key in ("inventory", "out"):
                sub.add_argument("--" + key, type=Path, required=True)
            sub.add_argument("--endpoint", required=True)
            sub.add_argument("--operation", choices=("min", "max", "add", "sub", "mul", "expr", "fee-floor", "fee-ceiling"), required=True)
            sub.add_argument("--formula", help="Arithmetic expression in x and y for --operation expr")
            sub.add_argument("--observation", type=Path, help="Local JSON observation to check against the selected rule")
            sub.add_argument("--denominator", type=int, help="Positive fee scale, for example 10000 for basis points")
            sub.add_argument("--source", required=True, help="Requirement reference")
        if name in ("scan", "start"):
            sub.add_argument("--features", default="", help="Cargo features separated by commas or spaces (package/feature in workspaces)")
            sub.add_argument("--no-default-features", action="store_true", help="Disable Cargo default features")
            sub.add_argument("--all-features", action="store_true", help="Enable all Cargo features")
        if name == "start":
            sub.add_argument("--workspace", type=Path, default=Path.cwd())
            sub.add_argument("--package", action="append", default=[])
            sub.add_argument("--goals", type=Path, action="append", default=[])
            sub.add_argument("--previous", type=Path)
            sub.add_argument("--non-interactive", action="store_true")
        if name in ("demo", "start"):
            sub.add_argument("--out", type=Path)
            sub.add_argument("--soroban-lean", type=Path)
        if name == "demo":
            sub.add_argument("name", choices=DEMOS, nargs="?")
        if name == "assist":
            sub.add_argument("--implementation", type=Path,
                             help="Include an explicit Rust or Lean excerpt in local prompts with --plan")
            sub.add_argument("--plan", type=Path, help="Local plan.json with attributed obligations for this property")
            sub.add_argument("--manifest", type=Path, default=Path(MANIFEST))
            sub.add_argument("--property", required=True)
            sub.add_argument("--out", type=Path, required=True)
            sub.add_argument("--fixture", type=Path)
            sub.add_argument("--resume", action="store_true")
            sub.add_argument("--timeout", type=int, default=60)
            sub.add_argument("--max-calls", type=int, default=0)
        if name == "init":
            templates.add_arguments(sub)
            for key, default in (("contract", None), ("audit", "aeneas/Cargo.toml"),
                                 ("lean", "lean"), ("proof", None),
                                 ("wasm", None),
                                 ("module", "ContractAeneas"), ("wasm-test", "wasm_endpoint")):
                sub.add_argument(f"--{key}", default=default)
            sub.add_argument("--legacy-lean", action="store_true")
            sub.add_argument("--package", help="Cargo package to verify when the workspace has multiple contracts")
            sub.add_argument("--soroban-lean", type=Path, help="Local Soroban Lean checkout for generating an audit workspace")
        if name == "doctor":
            sub.add_argument("--providers", action="store_true", help="Report optional provider availability without calling them")
        if name == "discover":
            sub.add_argument("--wasm", type=Path, required=True)
            sub.add_argument("--rust-inventory", type=Path, help="Link ABI endpoints to the inventory from srbl extract or verify")
        if name == "scan":
            sub.add_argument("--workspace", type=Path, default=Path.cwd())
            sub.add_argument("--out", type=Path, required=True, help="New directory for extraction artifacts and report")
            sub.add_argument("--package", action="append", default=[], help="Scan this Cargo package; repeat to select several")
            sub.add_argument("--endpoint", action="append", default=[], help="Scan only this contract endpoint; repeat for several")
            sub.add_argument("--changed", action="store_true", help="Scan only packages with uncommitted git changes")
            sub.add_argument("--no-cache", action="store_true", help="Bypass the content-addressed scan artifact cache")
            sub.add_argument("--soroban-lean", type=Path, help="Try the SDK shim from this checkout when native extraction falls short")
            sub.add_argument("--adapter", type=Path, action="append", default=[],
                             help="Also extract a reviewed srbl manifest (path relative to workspace); repeat for several")
            sub.add_argument("--timeout", type=int, default=300, help="Maximum seconds for each build or extraction stage")
            sub.add_argument("--lazy-aeneas", action="store_true",
                             help="Skip per-endpoint Aeneas retries during scan")
        if name in ("extract", "statements"):
            sub.add_argument("--out", type=Path, required=True)
        if name in ("prove", "statements"):
            sub.add_argument("--signatures", type=Path, help="Trusted reviewed Lean proposition definitions to match")
        if name == "statements":
            sub.add_argument("--workspace", type=Path, help="Workspace root for a cross-contract suite manifest")
            sub.add_argument("--formal-goals", type=Path, help="Bind formal goals alongside the candidate lock")
            sub.add_argument("--inventory", type=Path, help="Use rust-inventory.json to select extracted methods")
        if name == "verify":
            sub.add_argument("--auto", action="store_true", help="Infer and prove supported source properties offline")
            workflow.source_options(sub)
            sub.add_argument("--jobs", type=int, choices=range(1, 9), help="Parallel source checks for --auto")
            sub.add_argument("--out", type=Path, help="Artifact directory (default: a new directory under .srbl)")
            sub.add_argument("--review", type=Path, help="Require a matching, completed evidence review and full coverage")
            sub.add_argument("--audit-check", action="store_true", help="Check the audit Cargo crate before extraction")
            sub.add_argument("--all-features-test", action="store_true", help="Also test the contract library with all features")
            sub.add_argument("--require-coverage", action="store_true", help="Fail if any public endpoint has no registered property")
        if name == "plan":
            sub.add_argument("--scan", type=Path, required=True, help="report.json from srbl scan")
            sub.add_argument("--package", help="Select one package from a workspace inventory")
            sub.add_argument("--requirements", type=Path, help="JSON array of attributed requirements")
            sub.add_argument("--rust-inventory", type=Path, help="Audit inventory from srbl extract")
            sub.add_argument("--module", help="Audit Lean module for draft proof templates")
            sub.add_argument("--out", type=Path, required=True)
        if name in ("plan", "propose", "prove", "assist"):
            choices = ("claude", "codex", "agy", "grok", "grok-cli")
            sub.add_argument("--provider", choices=("prompt", *choices) if name != "prove" else choices,
                             default="prompt" if name != "prove" else None)
            sub.add_argument("--model")
        if name in ("propose", "prove"):
            sub.add_argument("--property", required=True, help="Property ID from the manifest")
        if name == "suite":
            sub.add_argument("--manifest", type=Path, required=True)
            sub.add_argument("--workspace", type=Path, default=Path.cwd())
            sub.add_argument("--out", type=Path, required=True)
        if name == "propose":
            sub.add_argument("--context", type=Path, help="Explicit Lean excerpt to send with the selected property")
        if name == "prove":
            sub.add_argument("--auto", action="store_true", help="Try a bounded set of built-in Lean tactics offline")
            sub.add_argument("--frozen", type=Path, help="Re-extract and recheck against a fixed v2 review packet")
            sub.add_argument("--template", type=Path, help="Trusted Lean file with one srbl_hole line")
            sub.add_argument("--inventory", type=Path, help="With --auto and --signatures, derive a single-rule template using extracted roots")
            sub.add_argument("--out", type=Path, required=True, help="New directory for drafts and diagnostics")
            sub.add_argument("--attempts", type=int, choices=range(1, 6), default=2)
            sub.add_argument("--candidate", type=Path, action="append", default=[],
                             help="Read a tactic array from a local JSON file instead of calling a provider. Repeat for retries.")

    args = parser.parse_args()
    failed = False
    try:
        if args.command in workflow.COMMANDS:
            data = workflow.execute(args)
            print(json.dumps(data, indent=2))
            if args.command in ("status", "report") and not any(
                    getattr(args, key, False) for key in ("require_accounting", "require_source", "strict")):
                return 0
            return data.get("exit_code", 0)
        if args.command == "verify":
            if args.auto:
                from srbl_core.automatic import automatic
                require(not any((args.audit_check, args.all_features_test, args.review, args.manifest)),
                        "--auto uses a Cargo workspace. Manifest and regression options require regular verify")
                from srbl_core.parallelism import proof_jobs
                args.jobs = proof_jobs(args)
                data = automatic(args)
                print(json.dumps(data, indent=2))
                return data["exit_code"]
            require(not any((args.workspace, args.soroban_lean, args.rules, args.spec, args.design, args.expect, args.jobs, args.storage_manifest)),
                    "use --auto for workspace verification")
            args.manifest = args.manifest or Path(MANIFEST)
        if args.command == "bench":
            from srbl_core.bench import bench
            data = bench(args)
            print(json.dumps(data, indent=2))
            return data["exit_code"]
        if args.command in ("bundle", "recheck"):
            from srbl_core.bundle import bundle, recheck
            data = bundle(args) if args.command == "bundle" else recheck(args)
            print(json.dumps(data, indent=2))
            return data.get("exit_code", 0)
        if args.command in ("review", "explain"):
            print(json.dumps(inspect_run(args), indent=2))
            return 0
        if args.command == "pipeline":
            data = pipeline.pipeline(args)
            print(json.dumps(data, indent=2))
            return data["exit_code"]
        if args.command == "stateful":
            data = stateful.stateful(args)
            print(json.dumps(data, indent=2))
            return data["exit_code"]
        if args.command == "qualify":
            from srbl_core.qualification import qualify
            data = qualify(args)
            print(json.dumps(data, indent=2))
            return data["exit_code"]
        if args.command == "check":
            data = check(args)
            print(json.dumps(data, indent=2))
            return data["exit_code"]
        if args.command == "host":
            from srbl_core.host import bindings, report
            data = report(args.wasm)
            if args.lean:
                with args.lean.open("x") as stream:
                    stream.write(bindings(data))
            print(json.dumps(data, indent=2))
            return 0
        if args.command == "skills":
            from srbl_core import skill_library
            if args.action == "list":
                print(json.dumps(skill_library.describe(), indent=2))
            elif args.action == "show":
                require(args.name, "skills show needs a skill name")
                skill = skill_library.show(args.name)
                print(json.dumps(skill, indent=2) if args.json else skill["body"], end="" if not args.json else "\n")
            else:
                require(args.stage in skill_library.STAGES and args.packet, "skills select needs --stage and --packet")
                packet = json.loads(args.packet.read_text())
                chosen = skill_library.select(args.stage, packet, args.mode)
                print(json.dumps(skill_library.manifest(chosen), indent=2))
            return 0
        if args.command == "scalar":
            from srbl_core.scalar import draft
            print(json.dumps(draft(args), indent=2))
            return 3
        if args.command == "start":
            print(json.dumps(start(args), indent=2))
            return 3
        if args.command == "demo":
            result, code = demo(args)
            print(json.dumps(result, indent=2))
            return code
        if args.command == "assist":
            result = assist(args)
            print(json.dumps(result, indent=2))
            return 0 if result["status"] == "draft" else 3
        if args.command == "init":
            require(args.template or not (args.contract_name or args.target_dir),
                    "--contract-name and --target-dir require --template")
            result = templates.init(args) if args.template else project.init(args)
        elif args.command == "doctor":
            lean = None
            if args.manifest:
                root, manifest = load(args.manifest)
                lean = project_path(root, manifest["lean"])
            result = doctor(lean)
            failed = not all(v["ok"] for v in result.values())
            if args.providers:
                result = {"tools": result, "providers": provider_availability()}
        elif args.command == "discover":
            result = {"endpoints": inventory(args.wasm.resolve())}
            if args.rust_inventory:
                functions = json.loads(args.rust_inventory.read_text())
                result["static_calls"] = discovered_calls(
                    [entry["name"] for entry in result["endpoints"]], functions)
        elif args.command == "extract":
            result = extract(args.manifest, args.out.resolve())
        elif args.command == "scan":
            require(args.timeout > 0, "--timeout must be positive")
            result = scan_workspace(args)
            failed = result["status"] != "completed"
        elif args.command == "plan":
            result = plan(args)
        elif args.command == "statements":
            from srbl_core.authoring import statements
            result = statements(args)
        elif args.command == "verify":
            if args.out:
                output = args.out.resolve()
            else:
                parent = args.manifest.resolve().parent / ".srbl"
                parent.mkdir(exist_ok=True)
                output = Path(tempfile.mkdtemp(prefix="run-", dir=parent))
            report = verify(args.manifest.resolve(), output, args.require_coverage,
                            audit_check=args.audit_check, all_features_test=args.all_features_test, review=args.review)
            failed = report["status"] != "passed"
            result = {"status": report["status"], "report": str(output / "report.json")}
            if failed:
                result["error"] = report["error"]
        elif args.command == "propose":
            result = propose(args)
        elif args.command == "suite":
            result = run_suite(args.manifest, args.workspace, args.out)
            failed = result["status"] != "checks_passed"
        else:
            result = prove(args)
            failed = result["status"] != "candidate_checked"
    except (OSError, ValueError, KeyError, TypeError, IndexError, AttributeError, CheckError,
            subprocess.TimeoutExpired) as e:
        if isinstance(e, (KeyError, TypeError, IndexError, AttributeError)):
            # A programming error, not a user-facing check failure: never a bare
            # "srbl: 'bind'". Fix it by raising CheckError at the validation boundary.
            cause, e = e, InternalError(_located(e))
            if not args.json:
                traceback.print_exception(cause, file=sys.stderr)
        if args.json and args.command in ("check", "start", "demo", "assist", "review", "explain", "bundle", "recheck"):
            print(json.dumps(check_result(2, [], [str(e)])))
        elif args.json and args.command in (*workflow.COMMANDS, "pipeline", "stateful", "qualify"):
            print(json.dumps({"status": "error", "exit_code": 2, "diagnostics": [str(e)], "error": str(e)}))
        elif args.json:
            print(json.dumps({"status": "error", "error": str(e)}))
        else:
            print(f"srbl: {e}", file=sys.stderr)
        return 2
    if not args.json and args.command == "verify":
        print(f"{result['status']}: {result['report']}")
        if failed:
            print(result["error"], file=sys.stderr)
    elif not args.json and args.command == "propose":
        print(result.get("draft", result.get("prompt")))
    elif not args.json and args.command == "scan":
        for name, report in result["packages"].items():
            print(f"{name} ({report['status']})")
            for row in report["endpoints"]:
                print(f"  {row['name']}  {row['status']}")
        print(result["report"])
    else:
        print(json.dumps(result, indent=2))
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
