#!/usr/bin/env python3
"""Audit the ErdosNesetrilDelta4 Lean 4 source and replay closed proof terms in independent kernels."""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "ErdosNesetrilDelta4"
AUDIT = PACKAGE + ".Audit"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axioms?|native_decide|sorryAx|unsafe|implemented_by|extern|admitAx|"
    r"macro_rules|run_tac|run_cmd|elab_rules|opaque|partial|nonrec|bv_decide|decide_cbv|"
    r"ofReduceBool|ofReduceNat|over)\b|\bset_option\s+linter\."
)
PRINT = re.compile(r"^#print axioms ([.\w]+)$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

HEADLINES = (
    "erdos_nesetril_delta_four", "pentagon_blowup_sharpness",
    "general_2t_coloring_criterion", "tight_group_isolated_odd_cycle",
    "triangular_sites_extension", "no_three_common_neighbors",
    "three_squares_patch", "three_square_list_coloring", "clique_card_and_weight_bound",
    "polytime_strong_20_edge_coloring", "finite_search_bound", "patch_coefficient",
)
FIXED = {"pentagon_blowup_sharpness", "patch_coefficient"}
AUXILIARY = [f"{PACKAGE}.{name}" for name in (
    'Census.expand',
    'Census.transfer',
    'Census.support_weight',
    'Census.stuck_impossible',
    'Construct.algorithm',
    'Appendix.EqualityCase.witness',
    'Appendix.Obstruction.small',
    'Appendix.has_completion',
    'Appendix.capacity',
    'Appendix.endpoint_bound',
    'Appendix.checkLeaf_exact',
    'Appendix.finite_failure',
    'Patch.Frame.algebraic_lists',
    'Patch.Grid.ninety_six',
    'Patch.Grid.integer_sum',
    'Patch.Grid.coefficient_by_grid',
)]
MAIN_TARGETS = ([f"{PACKAGE}.{n}" for n in HEADLINES] +
                [f"{AUDIT}.spec_gate_{n}" for n in HEADLINES] +
                [f"{AUDIT}.verified_bundle"] + AUXILIARY)
PINS = {
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
    "lakefile.toml": "c8a04f9957ce6e188de24cd47616ddd0f73a8f1936a387b66c29e9e8ec61c105",
    "lake-manifest.json": "49e193a1d7cb7b333872157e57c562e181362cd545073d5f49f4e075293ad51d",
    PACKAGE + "/SpecGate.lean": "03e64c45e9f3b3b34e507ad4fe3bdb5b23669080fe972e0b05f61d0028539df3",
}
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(cmd, cwd=ROOT, env=env, input=stdin, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    require(proc.returncode == 0, f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")
    return proc.stdout


def normalized(body):
    return " ".join(body.split())


def inventory(source):
    for name, expected in PINS.items():
        require(sha256(ROOT / name) == expected, f"Changed pinned file: {name}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    require([p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] == [MATHLIB],
            "Mathlib revision mismatch")
    spec, main, audit = [source[f"{PACKAGE}.{mod}"] for mod in ("SpecGate", "Main", "Audit")]
    proved, missing = [], []
    for name in HEADLINES:
        decl = name if name in FIXED else name + ".{u}"
        key = f"{PACKAGE}.SpecGate.{decl}"
        anchor = f"def {decl} : Prop :="
        require(spec.count(anchor) == 1, f"Missing specification of {name}")
        body = spec.split(anchor, 1)[1].split("\n\n", 1)[0].strip()
        header = f"theorem spec_gate_{decl} :"
        require(audit.count(header) == 1, f"Missing or duplicate rfl gate for {name}")
        gate = audit.split(header, 1)[1].split("\n\n", 1)[0]
        require(normalized(gate) == normalized(f"{key} = ({body}) := rfl"),
                f"The rfl gate is not the exact expanded statement of {name}")
        theorem = f"theorem {decl} : {key} :="
        if theorem in main:
            require(main.count(theorem) == 1, f"Duplicated export of {name}")
            proof = main.split(theorem, 1)[1].split("\n\n", 1)[0].strip()
            require(proof not in {"", "by"} and not proof.endswith(("=>", ":=", " by")),
                    "Empty proof body for " + name)
            proved.append(name)
        else:
            require(f"theorem {decl} " not in main, f"Wrong export type for {name}")
            missing.append(name)
    bundle = "verified_bundle" if not missing else "proved_subset"
    target = f"theorem {bundle}.{{u}} :"
    require(audit.count(target) == 1, f"Missing or duplicated {bundle}")
    require(not missing or "verified_bundle" not in audit, "Cannot certify an incomplete bundle")
    suffix = lambda n: n if n in FIXED else n + ".{u}"
    lhs = " ∧ ".join(f"{PACKAGE}.SpecGate.{suffix(n)}" for n in proved)
    rhs = ", ".join(f"{PACKAGE}.{suffix(n)}" for n in proved)
    actual = audit.split(target, 1)[1].split("\n\n", 1)[0]
    require(normalized(actual) == f"{lhs} := ⟨{rhs}⟩", "Bundle type or proof mismatch")
    targets = [f"{PACKAGE}.{n}" for n in proved] + [
        f"{AUDIT}.spec_gate_{n}" for n in HEADLINES] + [f"{AUDIT}.{bundle}"] + AUXILIARY
    require(Counter(PRINT.findall(audit)) == Counter(targets), "Axiom query inventory mismatch")
    require(missing or targets == MAIN_TARGETS, "Incomplete target list")
    return {"exports": proved, "missing_exports": missing, "rfl_gates": list(HEADLINES),
            "bundle": bundle, "targets": targets, "source_inventory_complete": not missing}


def strip_comments(name, content):
    """Remove nested Lean comments without dropping line breaks or joining tokens."""
    depth, i, out = 0, 0, []
    while i < len(content):
        if content.startswith("/-", i):
            depth += 1
            i += 2
            out.append(" ")
        elif depth and content.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and content.startswith("--", i):
            i = content.find("\n", i)
            if i < 0:
                break
        else:
            if not depth or content[i] == "\n":
                out.append(content[i])
            i += 1
    require(not depth, "Unclosed comment in " + name)
    return "".join(out)


def imports(source):
    graph = {}
    for mod, body in source.items():
        deps = []
        for line in body.splitlines():
            if not re.search(r"\bimport\b", line):
                continue
            match = re.fullmatch(r"public import ([\w.]+)", line)
            require(match, "Unexpected import syntax: " + line)
            dep = match[1]
            if dep == "Mathlib" or dep.startswith("Mathlib."):
                continue
            require(dep in source, f"{mod} imports missing or external module {dep}")
            require(dep not in deps, f"Repeated import: {mod} -> {dep}")
            deps.append(dep)
        graph[mod] = deps
    path, order = [], []

    def visit(mod):
        require(mod not in path, "Cyclic import: " + " -> ".join(path + [mod]))
        if mod not in order:
            path.append(mod)
            for child in graph[mod]:
                visit(child)
            path.pop()
            order.append(mod)

    visit(PACKAGE)
    require(set(order) == set(source), f"Unreachable modules: {sorted(set(source)-set(order))}")
    return order


def check_delimiters(name, lines):
    """Check the bracket pairs used in these sources, skipping comments and strings."""
    closing = dict(zip("([{⟨", ")]}⟩"))
    stack = []
    block_depth = 0
    for number, line in enumerate(lines, 1):
        pos = 0
        while pos < len(line):
            pair = line[pos:pos + 2]
            if pair == "/-":
                block_depth += 1
                pos += 2
                continue
            if block_depth:
                if pair == "-/":
                    block_depth -= 1
                    pos += 2
                else:
                    pos += 1
                continue
            if pair == "--":
                break
            ch = line[pos]
            pos += 1
            if ch == '"':
                while pos < len(line) and line[pos] != '"':
                    pos += 2 if line[pos] == "\\" else 1
                pos += 1
            elif ch in closing:
                stack.append((closing[ch], number))
            elif ch in closing.values():
                require(stack and stack[-1][0] == ch, f"{name}:{number}: unexpected {ch}")
                stack.pop()
    require(not stack, f"{name}: unmatched brackets (expected closer, opening line): {stack}")
    require(not block_depth, f"{name}: unterminated comment")


def source_audit():
    files = sorted(p for p in ROOT.rglob("*.lean")
                   if not {".lake", ".git"}.intersection(p.relative_to(ROOT).parts))
    counts, digests, findings, source = {}, {}, [], {}
    for path in files:
        lines = path.read_text(encoding="utf-8").splitlines()
        name = str(path.relative_to(ROOT))
        require(lines and lines[0] == "module" and
                any(line.startswith("public import ") for line in lines) and
                "@[expose] public section" in lines, f"Bad module header: {name}")
        counts[name] = len(lines)
        digests[name] = sha256(path)
        check_delimiters(name, lines)
        require(not path.is_symlink(), f"Linked source file: {name}")
        mod = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        require(mod == PACKAGE or mod.startswith(PACKAGE + "."), "Unexpected source: " + name)
        require(mod not in source, "Duplicate module: " + mod)
        body = strip_comments(name, "\n".join(lines))
        source[mod] = body
        scan_body = PRINT.sub("", body) if mod == AUDIT else body
        for hit in FORBIDDEN.finditer(scan_body):
            findings.append(f"{name}:{scan_body.count(chr(10), 0, hit.start())+1}: {hit[0]}")
        require('"' not in body and "«" not in body, "Unexpected literal or quoted identifier: " + name)
    require(not findings, "\n".join(findings))
    order = imports(source)
    summary = inventory(source)
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
            "Unexpected Lean toolchain pin")
    return {
        **summary,
        "import_order": order,
        "file_count": len(files),
        "total_lines": sum(counts.values()),
        "per_file_lines": counts,
        "source_sha256": digests,
        "forbidden_constructs": 0,
    }


def check_axioms(lake, env, targets):
    lean = [lake, "env", "lean", "--stdin"]
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = sorted(set(PRINT.findall(audit_text)))
    for req in targets:
        require(req in explicit, f"Missing #print axioms for {req} in Audit.lean")
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in explicit)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(explicit) == set(found), f"Axiom output mismatch: missing={set(explicit)-set(found)}")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return explicit, found, output


def inspect_export(path: Path, targets: set[str]):
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"),
                        f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(kind == "thm" and "type" in decl and "value" in decl,
                            f"{name} is missing an exported theorem type or proof")
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {
        "lean_version": VERSION,
        "lean_githash": meta["lean"]["githash"],
        "exporter": meta["exporter"],
        "format": meta["format"],
        "bytes": path.stat().st_size,
        "lines": lines,
        "sha256": digest.hexdigest(),
        "axioms": sorted(assumptions),
        "targets": sorted(found),
        "decl_counts": dict(counts),
        "total_exported_decls": sum(counts.values()),
    }


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true",
                        help="Check only source, pins and declaration inventory without invoking Lean or Lake.")
    parser.add_argument("--require-complete", action="store_true",
                        help="Require all headline exports and verified_bundle, including both appendices.")
    parser.add_argument("--fresh", action="store_true", help="Also recheck Audit from scratch with leanchecker --fresh.")
    parser.add_argument("--threads", type=int, default=4, help="Rust nanoda_bin checker threads.")
    parser.add_argument("--json-out", type=Path, default=None)
    parser.add_argument("--nanoda-out", type=Path, default=ROOT / "nanoda_report.txt")
    parser.add_argument("--axioms-out", type=Path, default=ROOT / "axioms_report.txt")
    parser.add_argument("--archive", type=Path, help="Optionally retain the replayed NDJSON as gzip.")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()
    report = source_audit()
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines.")
    print(f"{len(report['exports'])}/{len(HEADLINES)} exports, {len(report['rfl_gates'])} rfl gates, "
          f"{len(report['targets'])} targets, {report['forbidden_constructs']} forbidden constructs.")
    if report["missing_exports"]:
        print("Unproved exports: " + ", ".join(report["missing_exports"]), flush=True)
    report["static_only"] = args.static_only
    if args.static_only:
        print("Static only. No compilation, proof export, axiom inspection or kernel replay.", flush=True)
        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\\n", encoding="utf-8")
    if args.require_complete:
        require(report["source_inventory_complete"], "Full-paper source inventory incomplete")
    if args.static_only:
        return
    require(sys.platform != "darwin", "Compiler and replay tools are disabled on macOS. Use the remote node.")
    if not args.json_out:
        args.json_out = ROOT / "audit_report.json"
    for path in (args.json_out, args.nanoda_out, args.axioms_out):
        path.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = str(elan / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = str(args.threads)
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    bins = {}
    for name in TOOLS:
        resolved = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env).strip()
        require(resolved and Path(resolved).is_file(), "Missing binary " + name)
        bins[name] = resolved

    t = time.monotonic()
    checked([lake, "--wfail", "build", PACKAGE], env)
    require(source_audit()["source_sha256"] == report["source_sha256"], "Sources changed during build")
    report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    targets, axioms, axioms_text = check_axioms(lake, env, report["targets"])
    args.axioms_out.write_text(axioms_text, encoding="utf-8")
    report.update(axioms=axioms, explicit_audit_targets=targets)
    print(f"Build and theorem axiom checks passed for {len(targets)} audit targets.", flush=True)

    with tempfile.TemporaryDirectory(prefix="erdos-delta-four-") as tmp:
        export = Path(tmp) / "certificates.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run([lake, "env", bins["leanexport"], AUDIT, "--", *targets],
                           cwd=ROOT, env=env, stdout=out, check=True)
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(f"Checked proof export {report['export']['sha256']} ({report['export']['total_exported_decls']} decls).", flush=True)
        for binary in ("leanchecker", "leanchecker-paranoid"):
            report[binary + "_from_export"] = replay(
                binary + " --from-export",
                [bins[binary], "--from-export", str(export)],
                env,
            )
        if args.fresh:
            report["leanchecker_fresh"] = replay(
                "lake env leanchecker --fresh " + AUDIT,
                [lake, "env", "leanchecker", "--fresh", AUDIT],
                env,
            )
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(export),
            "permitted_axioms": sorted(ALLOWED),
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "print_success_message": True,
            "num_threads": args.threads,
        }))
        nanoda = replay("Rust nanoda_bin", [bins["nanoda_bin"], str(config)], env)
        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(count == report["export"]["total_exported_decls"],
                f"Rust declaration count {count} disagrees with NDJSON inventory {report['export']['total_exported_decls']}")
        nanoda.update(declarations=count, errors=0, threads=args.threads)
        report["nanoda_bin"] = nanoda
        args.nanoda_out.write_text(
            f"ErdosNesetrilDelta4 Quadruple-Kernel & nanoda_bin Verification Report\n"
            f"=======================================================\n"
            f"Lean version: {VERSION}\n"
            f"Export SHA-256: {report['export']['sha256']}\n"
            f"Exported targets: {', '.join(targets)}\n"
            f"Exported axioms: {', '.join(report['export']['axioms'])}\n"
            f"Total exported declarations: {count}\n"
            f"leanchecker --from-export: PASS ({report['leanchecker_from_export']['seconds']}s)\n"
            f"leanchecker-paranoid --from-export: PASS ({report['leanchecker-paranoid_from_export']['seconds']}s)\n"
            f"nanoda_bin: PASS ({nanoda['seconds']}s) — {nanoda['output']}\n",
            encoding="utf-8",
        )
        if args.archive:
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)

    report["elapsed_seconds"] = elapsed(started)
    args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"All requested checks passed. Rust checked {count} declarations with zero errors.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except RuntimeError as exc:
        sys.exit("FAIL: " + str(exc))
