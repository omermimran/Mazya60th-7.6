#!/usr/bin/env python3
"""Discover local imports, build the full Lean project, and audit its axioms."""

import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".lake" / "build"
ENV = os.environ | {"LAKE_ARTIFACT_CACHE": "false", "LEAN_NUM_THREADS": "1"}
TICK = chr(96)


def run(*args, env=ENV, capture=False):
    return subprocess.run(
        args, cwd=ROOT, env=env, check=True, text=True, capture_output=capture,
    ).stdout


def sources():
    files = {}
    for directory, dirs, names in os.walk(ROOT):
        dirs[:] = sorted(name for name in dirs if not name.startswith("."))
        for name in sorted(names):
            if name.endswith(".lean"):
                path = Path(directory, name)
                module = ".".join(path.relative_to(ROOT).with_suffix("").parts)
                if module in files:
                    raise SystemExit(f"Duplicate module name: {module}")
                files[module] = path
    return dict(sorted(files.items()))


def read_graph(files):
    lean_src_path = run("lake", "env", "printenv", "LEAN_SRC_PATH", capture=True).strip()
    source_modules = {path: module for module, path in files.items()}
    graph = {}
    for module, path in files.items():
        imports = run(
            "lean", "--src-deps", str(path),
            env=ENV | {"LEAN_SRC_PATH": lean_src_path}, capture=True,
        )
        graph[module] = sorted({
            source_modules[dependency] for line in imports.splitlines()
            if (dependency := Path(line).resolve()) in source_modules
        })
    return graph


def code(text):
    return f"{TICK}{text}{TICK}"


def order_document(order, files, graph):
    rows = [
        "# Lean compilation order",
        "",
        "This table lists every project Lean source in topological order. "
        "The final column gives all direct local imports. "
        f"Lean's {code('--src-deps')} reads the import headers. "
        "Lake builds external dependencies from the pinned manifest.",
        "",
        "| Order | Module | Source | Direct local imports |",
        "| ---: | --- | --- | --- |",
    ]
    for index, module in enumerate(order, start=1):
        path = files[module].relative_to(ROOT).as_posix()
        dependencies = ", ".join(map(code, graph[module])) or "—"
        rows.append(f"| {index} | {code(module)} | [{code(path)}]({path}) | {dependencies} |")
    return "\n".join(rows) + "\n"


def audit_axioms(order, olean_overlay=None, *, lean_env=None):
    imports = "\n".join(f"import {module}" for module in order)
    names = ", ".join(f"{TICK}{module}" for module in order)
    audit = f"""{imports}
import Lean

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[{names}]
  let allowed : Array Name := #[{TICK}propext, {TICK}Classical.choice, {TICK}Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some owner := env.allImportedModuleNames[idx.toNat]? | continue
    if modules.contains owner then
      count := count + 1
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          logError m!"{{owner}}: {{name}} depends on {{axiomName}}"
  if count == 0 then
    throwError "No project declarations were audited"
  logInfo m!"Audited {{count}} project declarations"
"""
    with TemporaryDirectory(prefix="mazya-axioms-") as directory:
        path = Path(directory, "Audit.lean")
        path.write_text(audit)
        if lean_env is not None:
            return run("lean", "-j1", str(path), env=lean_env, capture=True)
        if olean_overlay is None:
            run("lake", "env", "lean", "-j1", str(path))
        else:
            run("lake", "env", "bash", "-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j1 "$2"',
                "bash", str(olean_overlay), str(path))


def manual_verify(order, files, graph, report):
    """Compile fresh project artifacts while reusing pinned dependency artifacts."""
    report.parent.mkdir(parents=True, exist_ok=True)
    report.write_text(
        "# Manual Lean compilation report\n\n"
        f"Lean toolchain: `{(ROOT / 'lean-toolchain').read_text().strip()}`\n\n"
        "Project artifacts start in an empty temporary directory. "
        "Only external dependency artifacts are reused. "
        "Modules run serially with `lean -j1`.\n\n"
        "| # | Module | Result | Seconds | Peak RSS (KiB) |\n"
        "| --: | --- | --- | ---: | ---: |\n"
    )

    def append(value):
        with report.open("a") as stream:
            stream.write(value)

    lake_path = run("lake", "env", "printenv", "LEAN_PATH", capture=True).strip()
    external = [str(path) for entry in lake_path.split(os.pathsep) if entry
                and (path := (ROOT / entry).resolve()) != ROOT
                and not path.is_relative_to(BUILD.resolve())]
    with TemporaryDirectory(prefix="mazya-manual-") as directory:
        overlay = Path(directory)
        artifacts = overlay / "oleans"
        artifacts.mkdir()
        env = ENV | {"LEAN_PATH": os.pathsep.join([str(artifacts), *external])}
        compiled = set()
        for index, module in enumerate(order, 1):
            assert set(graph[module]) <= compiled
            artifact = artifacts.joinpath(*module.split(".")).with_suffix(".olean")
            artifact.parent.mkdir(parents=True, exist_ok=True)
            metrics = overlay / "metrics"
            print(f"[{index}/{len(order)}] {module}", flush=True)
            with (overlay / "compile.log").open("w") as log:
                result = subprocess.run(
                    ["/usr/bin/time", "-f", "%e %M", "-o", str(metrics),
                     "lean", "-j1", "-o", str(artifact), str(files[module])],
                    cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT,
                )
            seconds, rss = metrics.read_text().splitlines()[-1].split()
            passed = result.returncode == 0 and artifact.is_file()
            append(f"| {index} | `{module}` | {'Pass' if passed else 'Fail'} | {seconds} | {rss} |\n")
            if not passed:
                append("\n```text\n" + (overlay / "compile.log").read_text(errors="replace")[-12000:]
                       + "\n```\n")
                raise SystemExit(f"Compilation failed for {module}. See {report}.")
            compiled.add(module)
        append(f"\nCompiled all {len(compiled)} project modules from source.\n")
        audit = audit_axioms(order, lean_env=env)
        append(f"\nAxiom audit passed. {audit.strip()}\n")
        print(audit.strip(), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-order", action="store_true",
                        help="regenerate BUILD_ORDER.md and exit")
    parser.add_argument("--audit-only", action="store_true",
                        help="audit currently compiled modules without rebuilding")
    parser.add_argument("--olean-overlay", type=Path,
                        help="extra compiled artifacts to prefer in audit-only mode")
    parser.add_argument("--manual-report", type=Path,
                        help="compile serially in a fresh directory and write a Markdown report")
    args = parser.parse_args()
    if args.manual_report is not None and (args.audit_only or args.write_order):
        parser.error("--manual-report is a separate verification mode")
    if args.olean_overlay is not None and not args.audit_only:
        parser.error("--olean-overlay requires --audit-only")
    if args.olean_overlay is not None:
        args.olean_overlay = args.olean_overlay.resolve()
        if not args.olean_overlay.is_dir():
            parser.error("--olean-overlay must name a directory")

    files = sources()
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    roots = {root for lib in config["lean_lib"] for root in lib["roots"]}
    if roots != files.keys():
        raise SystemExit(
            f"Lake roots differ from sources. Missing: {sorted(files.keys() - roots)}. "
            f"Stale: {sorted(roots - files.keys())}."
        )
    graph = read_graph(files)
    order = list(TopologicalSorter(graph).static_order())
    document = order_document(order, files, graph)
    order_path = ROOT / "BUILD_ORDER.md"
    if args.write_order:
        order_path.write_text(document)
        return
    if not order_path.exists() or order_path.read_text() != document:
        raise SystemExit("BUILD_ORDER.md is stale. Run verify-project.py --write-order.")

    if args.manual_report is not None:
        manual_verify(order, files, graph, args.manual_report.resolve())
        return

    if args.audit_only:
        audit_axioms(order, args.olean_overlay)
        return

    run("lake", "--version")
    run("lake", "clean", config["name"])
    if BUILD.exists():
        raise SystemExit(f"Project build directory survived cleaning: {BUILD}")
    for index, module in enumerate(order, start=1):
        print(f"[{index}/{len(order)}] {module}", flush=True)
        run("lake", "--fail-fast", "build", f"+{module}")
        olean = (BUILD / "lib" / "lean").joinpath(*module.split(".")).with_suffix(".olean")
        if not olean.is_file():
            raise SystemExit(f"Missing build artifact: {olean}")
    run("lake", "--fail-fast", "build")
    audit_axioms(order)
    print(f"Clean build and axiom audit passed for {len(order)} modules.", flush=True)


if __name__ == "__main__":
    main()
