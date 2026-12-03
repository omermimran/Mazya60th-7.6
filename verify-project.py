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


def audit_axioms(order, olean_overlay=None):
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
        if olean_overlay is None:
            run("lake", "env", "lean", "-j1", str(path))
        else:
            run("lake", "env", "bash", "-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j1 "$2"',
                "bash", str(olean_overlay), str(path))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-order", action="store_true",
                        help="regenerate BUILD_ORDER.md and exit")
    parser.add_argument("--audit-only", action="store_true",
                        help="audit currently compiled modules without rebuilding")
    parser.add_argument("--olean-overlay", type=Path,
                        help="extra compiled artifacts to prefer in audit-only mode")
    args = parser.parse_args()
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
