#!/usr/bin/env python3
"""Audit the released Zarankiewicz witnesses, search logs and deletion bounds."""
import argparse
import hashlib
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import zipfile
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path
from src.deletion_table import improved_cells

ROOT = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def witness(m, n, weight, suffix="txt"):
    name = f"z_{m}_{n}_{weight}.{suffix}"
    lines = (ROOT / "witness" / name).read_text(encoding="ascii").splitlines()
    rows = [line.split(",") if suffix == "csv" else list(line) for line in lines]
    require(len(rows) == m and all(len(r) == n and set(r) <= {"0", "1"} for r in rows),
            f"{name}: invalid binary matrix or dimensions")
    masks = [int("".join(r), 2) for r in rows]
    require(sum(x.bit_count() for x in masks) == weight, f"{name}: weight mismatch")
    cols = [int("".join(c), 2) for c in zip(*rows)]
    for orientation in (masks, cols):
        require(all((a & b & c).bit_count() <= 2
                    for a, b, c in itertools.combinations(orientation, 3)),
                f"{name}: contains K3,3")
    return masks


def gate1():
    for n, weight in [(18, 137), (17, 132)]:
        witness(16, n, weight)
        print(f"[Gate 1] 16x{n}: {weight} ones, K3,3-free in both orientations")


def gate2():
    rows = witness(12, 17, 103, "csv")
    # A six-row support is blocked iff one of its triples already shares two columns.
    saturated = [sum(1 << i for i in triple)
                 for triple in itertools.combinations(range(12), 3)
                 if (rows[triple[0]] & rows[triple[1]] & rows[triple[2]]).bit_count() == 2]
    cases = 0
    for subset in itertools.combinations(range(12), 6):
        mask = sum(1 << i for i in subset)
        require(any(t & mask == t for t in saturated), f"unblocked extension {subset}")
        cases += 1
    require(cases == 924, "wrong number of six-row supports")
    print("[Gate 2] 924/924 extensions blocked; 12x18 <= 108 given the 12x17 classification")


@dataclass(frozen=True)
class Split:
    level: int
    workers: int
    # Shared incoming nauty calls before this level's modulo return. Reproduce
    # with -L at this level (retain the outer -s for a second-level split).
    shared_calls: int


@dataclass(frozen=True)
class Run:
    directory: str
    n: int
    f: int
    target: int
    row_floor: int
    col_floor: int
    ceilings: tuple
    split: Split
    replaced: int = -1
    subsplit: Split | None = None

    @property
    def header(self):
        z = ",".join(map(str, self.ceilings + (self.target,)))
        return (f"N={self.n} F={self.f} T={self.target} min_r={self.row_floor} "
                f"min_c={self.col_floor} min_2c=0 Z={z}")


N18 = (18, 36, 38, 44, 54, 61, 69, 78, 85, 94, 101, 108, 116, 124, 132)
N16 = (16, 32, 34, 40, 49, 56, 63, 70, 77, 85, 92, 99, 107, 115, 123, 128)
RUNS = (
    Run("T140", 18, 16, 140, 8, 7, N18, Split(3, 120, 1312), 15, Split(5, 64, 8329)),
    Run("T139", 18, 16, 139, 7, 6, N18, Split(4, 240, 21607)),
    Run("T138", 18, 16, 138, 6, 5, N18, Split(4, 480, 21966)),
    Run("16x17_T133", 16, 17, 133, 5, 7, N16, Split(4, 320, 14327)),
    Run("16x19_T144", 16, 19, 144, 7, 5, N16 + (132, 137), Split(4, 320, 14352),
        106, Split(6, 64, 69524)),
)
LEVEL = re.compile(r"level\s+(\d+): nodes (\d+)  cand (\d+)  nauty (\d+)")


def read_log(archive, manifest, name, spec, worker, sub=None):
    raw = archive.read(name)
    if manifest is not None:
        require(hashlib.sha256(raw).hexdigest() == manifest.pop(name), f"{name}: SHA-256 mismatch")
    lines = raw.decode("ascii").splitlines()
    split = spec.split
    prefix = [spec.header, f"split level {split.level}: worker {worker} of {split.workers}"]
    if sub is not None:
        s = spec.subsplit
        prefix.append(f"split2 level {s.level}: worker {sub} of {s.workers}")
    require(lines[:len(prefix)] == prefix, f"{name}: wrong header or modulo partition")
    levels = []
    for i, line in enumerate(lines[len(prefix):-2]):
        m = LEVEL.fullmatch(line)
        require(m and int(m[1]) == i, f"{name}: malformed or missing level {i}")
        levels.append(tuple(map(int, m.groups()[1:])))
    require(len(levels) == spec.f + 1 and levels[-1][0] == 0, f"{name}: invalid levels")
    require(lines[-2] == f"final (>= T={spec.target}): 0 raw (modo prova)",
            f"{name}: missing zero proof-mode final")
    time = re.fullmatch(r"time (\d+\.\d)s", lines[-1])
    require(time, f"{name}: missing time footer")
    return levels, Decimal(time[1])


def merge(parts, split, legacy):
    """Merge residue classes. Incoming counts at the split are shared across workers."""
    merged = []
    for i, group in enumerate(zip(*parts)):
        first = group[0]
        if i < split.level:
            require(all(row == first for row in group), f"shared prefix differs at L{i}")
            merged.append(first)
        elif i == split.level:
            require(all(row[:2] == first[:2] and row[2] >= split.shared_calls for row in group),
                    f"invalid split frontier at L{i}")
            calls = first[2] if legacy else (
                split.shared_calls + sum(row[2] - split.shared_calls for row in group))
            merged.append((*first[:2], calls))
        else:
            merged.append(tuple(map(sum, zip(*group))))
    return merged


def audit(spec):
    directory = ROOT / "proofs" / spec.directory
    report = json.loads((directory / "AUDIT_REPORT.json").read_text(encoding="utf-8"))
    require(report.get("audit_passed") is True or report.get("status") == "PASSED",
            f"{spec.directory}: archived audit did not pass")
    require(report["header"] == spec.header, "wrong report header")
    passed = report["audit_passed"] if "audit_passed" in report else report["status"] == "PASSED"
    require(passed is True and not report.get("errors"), "report records an audit failure")
    manifest = {}
    for line in (directory / "MANIFEST.sha256").read_text(encoding="ascii").splitlines():
        digest, name = line.split()
        require(name not in manifest and re.fullmatch("[a-f0-9]{64}", digest), "invalid manifest")
        manifest[name] = digest
    count = len(manifest)
    seconds = Decimal(0)
    parts = []
    # Three older reports used worker zero's nauty count at the split. Compute
    # their convention and the fully deduplicated count separately.
    legacy = spec.n == 18
    corrected_parts = []
    with zipfile.ZipFile(directory / f"logs_{spec.directory}.zip") as archive:
        names = archive.namelist()
        require(count == len(names) and set(names) == manifest.keys(), "zip/manifest differ")
        for w in range(spec.split.workers):
            if w == spec.replaced:
                children = []
                for j in range(spec.subsplit.workers):
                    name = f"c{w:04d}_sub{spec.subsplit.workers}/s{j:03d}.log"
                    levels, time = read_log(archive, manifest, name, spec, w, j)
                    children.append(levels)
                    seconds += time
                parts.append(merge(children, spec.subsplit, legacy))
                corrected_parts.append(merge(children, spec.subsplit, False))
            else:
                levels, time = read_log(archive, manifest, f"c{w:04d}.log", spec, w)
                seconds += time
                parts.append(levels)
                corrected_parts.append(levels)
    require(not manifest, "unassigned archive members")
    if spec.directory == "16x19_T144":
        split = Split(6, 64, 25759)
        names = [f"s{j:03d}.log" for j in range(split.workers)]
        with zipfile.ZipFile(directory / "crosscheck_c0068.zip") as bonus:
            require(sorted(bonus.namelist()) == names, "wrong c0068 bonus archive members")
            children = [read_log(bonus, None, name, spec, 68, j)[0]
                        for j, name in enumerate(names)]
        require(merge(children, split, False) == parts[68], "c0068 replay counters differ")
        print("[Gate 3/c0068] independent 64-way replay matches all 20 levels "
              "(nodes, candidates and deduplicated nauty)")
    levels = merge(parts, spec.split, legacy)
    corrected = sum(v[2] for v in merge(corrected_parts, spec.split, False))
    nodes = {str(i): row[0] for i, row in enumerate(levels)}
    calls = {str(i): row[2] for i, row in enumerate(levels)}
    node_count, call_count = sum(nodes.values()), sum(calls.values())
    require(nodes == report["nodes_by_level"], "per-level nodes differ from report")
    if "nauty_by_level" in report:
        require(calls == report["nauty_by_level"], "per-level nauty counts differ from report")
    hours = seconds / 3600
    checks = [
        (count, report.get("chunks_verified", report.get("total_files_hashed"))),
        (node_count, report.get("total_canonical_nodes", report.get("sum_all_nodes"))),
        (call_count, report.get("total_nauty_calls", report.get("sum_all_nauty"))),
        (round(hours, 3), Decimal(str(report["total_cpu_hours"]))),
        (0, report.get("final_total", report.get("total_final_matrices",
                                                 report.get("total_final_matrices_ge_140")))),
    ]
    if "total_cpu_seconds" in report:
        checks.append((seconds, Decimal(str(report["total_cpu_seconds"]))))
    if "split_level" in report:
        checks.append((spec.split.level, report["split_level"]))
    if "split_level_nodes" in report:
        checks.append((levels[spec.split.level][0], report["split_level_nodes"]))
    require(all(a == b for a, b in checks), f"summary differs from report: {checks}")
    print(f"[Gate 3/{spec.directory}] {count} logs, {node_count:,} nodes, "
          f"{call_count:,} reported nauty, {hours:.3f} h, final=0")
    return count, node_count, call_count, corrected, seconds


def gate3():
    count, nodes, calls, corrected, seconds = map(sum, zip(*(audit(spec) for spec in RUNS)))
    require(count == 1606, "unexpected number of proof logs")
    print(f"[Gate 3] {count} logs, {nodes:,} nodes, {calls:,} reported nauty, "
          f"{corrected:,} consistently deduplicated nauty, {seconds / 3600:.3f} h")


def gate4():
    bounds = {(16, 17): 132, (16, 18): 137, (16, 19): 143}
    expected = {(16, 20): 150, (16, 21): 157, (16, 22): 164, (17, 17): 140,
                (17, 18): 145, (17, 19): 151, (18, 18): 153, (18, 19): 159,
                (19, 19): 167, (19, 20): 175, (20, 20): 184}
    # Each one survives in d-1 of the d deletions, so (d-1)w <= dU.
    for m, n in sorted(expected):
        parents = [((m-1, n), m), ((m, n-1), n)]
        bounds[m, n] = min(bounds[parent] * d // (d-1) for parent, d in parents
                           if parent in bounds)
        require(bounds[m, n] == expected[m, n], f"deletion bound mismatch at {(m, n)}")
    print("[Gate 4] " + ", ".join(f"{m}x{n}<={u}" for (m, n), u in expected.items()))
    improved = improved_cells()
    closed = {(m, n): new for m, n, old, new in improved}
    require(all(closed.get(cell) == value for cell, value in expected.items()),
            "full literature closure differs from key deletion bounds")
    window_count = sum(16 <= m <= 20 and n <= 23 for m, n in closed)
    require((window_count, len(closed)) == (28, 42), "literature comparison differs")
    print("[Gate 4] 28 improvements in the stated window; 42 up to transpose in [8,24]^2")


def lean_check():
    project = ROOT / "lean"
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    lake = shutil.which("lake") or shutil.which("lake", path=str(elan / "bin"))
    if not lake:
        print("[Lean SKIPPED] lake unavailable")
        return
    env = os.environ.copy()
    if Path(lake).resolve().parent == (elan / "bin").resolve() or Path(lake).parent == elan / "bin":
        env["ELAN_HOME"] = str(elan)
    env["ELAN_TOOLCHAIN"] = (project / "lean-toolchain").read_text().strip()
    for args in (["build"], ["env", "lean", "CheckAxioms.lean"]):
        result = subprocess.run([lake, *args], cwd=project, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
        output = result.stdout
        require(result.returncode == 0 and not re.search(r"\b(warning|error):", output, re.I),
                f"lake {' '.join(args)} failed:\n{output}")
    expected = re.findall(r"^#print axioms (\S+)$",
                          (project / "CheckAxioms.lean").read_text(encoding="utf-8"), re.M)
    modules = [p.read_text(encoding="utf-8") for p in (project / "Zarankiewicz").glob("*.lean")]
    public = {"Zarankiewicz." + name for module in modules
              for name in re.findall(r"^theorem\s+(\w+)", module, re.M)}
    require(public == set(expected), "public theorem omitted from the axiom audit")
    for module in modules:
        require(not re.search(r"\b(sorry|native_decide|Lean\.ofReduceBool)\b", module),
                "placeholder or native reduction found in the formalization")
    audited = set()
    dependencies = set()
    for name, axioms in re.findall(r"'([^']+)' (?:does not depend on any axioms|"
                                   r"depends on axioms:\s*\[([^\]]*)\])", output):
        audited.add(name)
        dependencies.update(a.strip() for a in axioms.split(",") if a.strip())
    require(audited == set(expected) and len(audited) == len(expected) > 0, "axiom audit incomplete")
    require(dependencies <= {"propext", "Classical.choice", "Quot.sound"},
            f"unexpected Lean axiom dependencies: {dependencies}")
    print(f"[Lean] build and {len(audited)} axiom checks passed; {', '.join(sorted(dependencies))}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-lean", action="store_true", help="also run the pinned Lean project")
    args = parser.parse_args()
    gate1()
    gate2()
    gate3()
    gate4()
    if args.with_lean:
        lean_check()
    print("ALL FOUR VERIFICATION GATES PASSED")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, zipfile.BadZipFile) as error:
        sys.exit(f"Verification failed: {error}")
