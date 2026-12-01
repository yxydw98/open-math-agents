"""Generate and kernel-check the finite extension of the exact catalogue estimate."""

import argparse
import concurrent.futures as futures
import hashlib
import json
from math import isqrt
import os
from pathlib import Path
import re
import subprocess
import sys


REFERENCE = "ee4cf3adcadc1d415e448a5db9cf5f3b0188cd9c"
STEP = "GoldbachConjecture.goldbach.R2.H2.R1.H2"
LOWER, UPPER = 1_000_000, 3_000_000
BASE = 2**22
INDEX_BOUND = 345
SOURCE_MODULES = ("FiniteLog", "PrimeBitmap", "FiniteProgression", "FiniteWindow",
                  "PackedHistogram", "PackedPrimes", "WindowBranch", "FullWindowVerification", "StreamingRows")


def write(path, data):
    if not path.exists() or path.read_text() != data:
        path.write_text(data)


def stage_base(src, repo, ref, audit):
    audit.stage_reductions(src, repo)
    for name in SOURCE_MODULES:
        data = (ref / (name + ".lean")).read_text()
        data = data.replace("1000001", str(UPPER + 1)).replace("1000000", str(UPPER))
        if name in ("PackedPrimes", "StreamingRows"):
            data = data.replace("320", str(INDEX_BOUND))
        if name == "FiniteProgression":
            data = data.replace("2097152", str(BASE))
        if name == "FullWindowVerification":
            data = data.replace("import WindowArithmetic", "import IntervalChecks\nimport PackedPrimes")
        write(src / (name + ".lean"), data)
    # Only the range checker is needed from the original small numerical example.
    template = (ref / "WindowArithmetic.lean").read_text()
    checks = template[template.index("def onRange "):template.index("def budgetCheck ")]
    write(src / "IntervalChecks.lean", "import Mathlib.Tactic\nnamespace GoldbachFinite\n" +
          checks + "end GoldbachFinite\n")


def make_windows():
    windows = []
    lo = LOWER
    while lo < UPPER:
        hi = min(UPPER, lo + 2 * (lo // 200 // 2))
        windows.append(dict(L=lo, U=hi, B=1))
        lo = hi
    return windows


def blocks(endpoints, size):
    return [endpoints[i:i + size] for i in range(0, len(endpoints), size)]


def module(src, name, imports, namespace, body, description=None):
    options = ["set_option maxHeartbeats 0", "set_option maxRecDepth 40000", "set_option Elab.async false"]
    lines = [*(f"import {dep}" for dep in imports), ""]
    if description:
        lines.extend([f"/-! {description} -/", ""])
    lines.extend([f"namespace {namespace}", *options, "", *body, "", f"end {namespace}", ""])
    write(src / (name + ".lean"), "\n".join(lines))


def emit_codes(src, name, endpoints, tables, ds, fw):
    lines = []
    for p in endpoints:
        row = [0] * (ds[-1] + 1)
        for d in ds:
            row[d] = fw.packed(tables[p][d])
        lines += [f"private def values{p} : Array ℕ := #[", ",\n".join(map(hex, row)) + "]",
                  f"def row{p} (d : ℕ) : ℕ := values{p}[d]?.getD 0"]
    module(src, "Codes" + name, ["Mathlib.Data.Nat.Prime.Defs"], "GoldbachExtension", lines)


def emit_block_steps(src, name, previous_name, previous, endpoints):
    imports = ["Anchors", "Codes" + name, "PrimeSegments" + name]
    if previous_name is not None:
        imports.append("Codes" + previous_name)
    lines = ["open GoldbachFinite"]
    for p in endpoints:
        start, length = previous + 1, p - previous
        if previous == -1:
            lines.extend([
                f"private theorem values{p} : ∀ d ∈ moduli, segmentTo{p} % (radix^d-1) = row{p} d := by decide +kernel",
                f"theorem step{p} : Raw {p} row{p} := by",
                f"  intro d hd; rw [segmentTo{p}_ok]; exact values{p} d hd"])
        else:
            lines.extend([
                f"private theorem values{p} : ∀ d ∈ moduli, nextCode d {start} (row{previous} d) segmentTo{p} = row{p} d := by decide +kernel",
                f"theorem step{p} (h : Raw {previous} row{previous}) : Raw {p} row{p} := by",
                "  intro d hd",
                f"  exact update_row_code (bits:=millionCompositeBits) (l:={start}) (m:={length})",
                f"    (h d hd) segmentTo{p}_ok (values{p} d hd)"])
        previous = p
    module(src, "BlockSteps" + name, imports, "GoldbachExtension", lines)


def emit_window(src, name, previous_name, windows, ds, tables, fw):
    endpoints = [windows[0]["L"] - 2, *(w["U"] - 2 for w in windows)]
    sh = dict(name=name, windows=windows, endpoints=endpoints, moduli=ds)
    # Reuse the original budget generator. Each endpoint table already has a
    # shared definition, giving the range tests and the prime-sieve checks the same rows.
    original = fw.data_module(sh, tables)
    start, finish = original.index("private def endpoint"), original.index("def RowsCorrect")
    row_lookup = ["def rowCode (P d : ℕ) : ℕ :=",
                  *(f"  if P = {p} then GoldbachExtension.row{p} d else" for p in endpoints), "  0", ""]
    data = original[:start] + "\n".join(row_lookup) + "\n" + original[finish:]
    data = f"import Codes{name}\nimport Codes{previous_name}\n" + data
    write(src / f"FullWindowData{name}.lean", data)
    write(src / f"FullWindowChecks{name}.lean", fw.cert_module(sh))
    lines = ["open GoldbachExtension",
             "theorem rows_ok : RowsCorrect := by",
             "  intro P hP d hd a ha",
             "  have hmod : moduli ⊆ GoldbachExtension.moduli := by decide +kernel",
             "  have hend : ∀ p ∈ endpoints, " + " ∨ ".join(f"p={p}" for p in endpoints) +
             " := by decide +kernel",
             "  rcases hend P hP with " + " | ".join("rfl" for _ in endpoints)]
    for p in endpoints:
        lines += [f"  · exact hist_from_code (N:={UPPER}) (P:={p}) (d:=d) (a:=a)",
                  f"      (by decide) (by decide) (by omega) ha million_composite_bits_ok (GoldbachExtension.raw{p} d (hmod hd))"]
    module(src, "WindowRows" + name, ["RawEndpoints", "FullWindowData" + name],
           "GoldbachFinite.Shard" + name, lines)


def generate(src, repo, ref):
    import generate_full_prime_data as masks
    import generate_full_windows as fw

    masks.N = UPPER
    masks.TAG_BASE = fw.BASE = BASE
    windows = make_windows()
    ds = sorted(set().union(*(fw.modulus_set(w["L"], w["U"]) for w in windows)))
    # Bounded warm-up pieces avoid dividing a single 52-million-bit prefix.
    warm = [*range(19998, LOWER - 2, 20000), LOWER - 2]
    groups = [("W%03d" % i, ps, []) for i, ps in enumerate(blocks(warm, 4))]
    for i, ws in enumerate(blocks(windows, 4)):
        groups.append(("E%03d" % i, [w["U"] - 2 for w in ws], ws))
    module(src, "Anchors", ["FullPrimeMask", "StreamingRows"], "GoldbachExtension",
           ["open GoldbachFinite", "def moduli : Finset ℕ := " + fw.lean_set(ds),
            "def Raw (P : ℕ) (row : ℕ → ℕ) : Prop := ∀ d ∈ moduli,",
            "  packRun millionCompositeBits 0 (P+1) % (radix^d-1) = row d"])
    mask = 0
    for d in range(2, isqrt(UPPER) + 1):
        row = 1
        for j in range((UPPER // d).bit_length()):
            row |= row << (d << j)
        mask |= row << (2 * d)
    masks.generate_mask(src, mask)
    flags = masks.prime_flags(UPPER)
    all_ends = [p for _, ps, _ in groups for p in ps]
    stream = fw.calculate_tables([dict(endpoints=all_ends, moduli=ds)])
    previous, old_table, last_name = -1, None, None
    raw, deps = [], []
    for name, endpoints, ws in groups:
        tables = {previous: old_table}
        pieces, prior = [], previous
        for p in endpoints:
            key, table = next(stream)
            if key != p:
                raise ValueError("nonconsecutive endpoint table")
            tables[p] = table
            pieces.append((prior + 1, p + 1))
            proof = f"step{p}" + (f" raw{prior}" if prior >= 0 else "")
            raw.append(f"theorem raw{p} : Raw {p} row{p} := {proof}")
            prior = p
        masks.generate_blocks(src, mask, pieces, name, flags)
        emit_codes(src, name, endpoints, tables, ds, fw)
        emit_block_steps(src, name, last_name, previous, endpoints)
        if ws:
            emit_window(src, name, last_name, ws, ds, tables, fw)
        deps.append("BlockSteps" + name)
        previous, old_table, last_name = endpoints[-1], tables[endpoints[-1]], name
    module(src, "RawEndpoints", deps, "GoldbachExtension", raw)
    real_groups = [(name, ws) for name, _, ws in groups if ws]
    deps = [prefix + name for name, _ in real_groups for prefix in ("WindowRows", "FullWindowChecks")]
    target = (repo / "reductions" / "GoldbachConjecture.goldbach.R2.H2.R1.lean").read_text()
    target = target.split("def H2 : Prop :=\n", 1)[1].split("\n\n", 1)[0].strip()
    head = "∀ n : ℕ, 50000 < n → Even n →"
    if not target.startswith(head):
        raise ValueError("catalogue theorem changed")
    restricted = target.replace(head, f"∀ n : ℕ, {LOWER} ≤ n → n ≤ {UPPER} → Even n →", 1)
    lines = ["open GoldbachFinite", "theorem checked_extension :", "  " + restricted + " := by",
             "  intro n hl hu he", "  change filteredWeight n ≤ (1/5:ℝ)*n"]
    for name, ws in real_groups[:-1]:
        hi = ws[-1]["U"]
        lines.extend([f"  by_cases h{name} : n ≤ {hi}",
                      f"  · exact Shard{name}.range_of_rows Shard{name}.rows_ok (by omega) h{name} he"])
    final_name = real_groups[-1][0]
    lines.extend([f"  exact Shard{final_name}.range_of_rows Shard{final_name}.rows_ok (by omega) hu he",
                  "", "#print axioms GoldbachExtension.checked_extension"])
    module(src, "CheckedExtension", deps, "GoldbachExtension", lines,
           "The catalogue's filtered progression error for even inputs from one million through three million.")
    if (src / "CheckedExtension.lean").read_bytes() != Path(__file__).with_name("CheckedExtension.lean").read_bytes():
        raise ValueError("generated theorem differs from the published declaration")


def compile_modules(build, lean, libraries, jobs, target):
    src, lib, logs = (build / part for part in ("src", "lib", "logs"))
    lib.mkdir(exist_ok=True)
    logs.mkdir(exist_ok=True)
    paths = {".".join(p.relative_to(src).with_suffix("").parts): p for p in src.rglob("*.lean")}
    imports = {}
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, *libraries])))
    stamps = {}

    def stamp(name):
        if name not in stamps:
            data = paths[name].read_bytes()
            h = hashlib.sha256(data)
            imports[name] = set(re.findall(r"^import ([\w.]+)", data.decode(), re.M)) & paths.keys()
            for dep in sorted(imports[name]):
                h.update(stamp(dep).encode())
            stamps[name] = h.hexdigest()
        return stamps[name]

    for name in target:
        stamp(name)

    def compile_one(name):
        p = paths[name]
        out = (lib / p.relative_to(src)).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        stamp_path = logs / (name + ".sha256")
        if out.exists() and stamp_path.exists() and stamp_path.read_text() == stamps[name]:
            return
        log = logs / (name + ".log")
        with log.open("w") as dest:
            proc = subprocess.run([lean, "-j1", "-R", src, "-o", out, p], cwd=src, env=env,
                                  stdout=dest, stderr=subprocess.STDOUT)
        report = log.read_text()
        if proc.returncode or "sorryAx" in report or "declaration uses `sorry`" in report:
            raise RuntimeError(f"{name} failed. {report[-4000:]}")
        stamp_path.write_text(stamps[name])
        print(name, flush=True)

    pending, done, running = set(stamps), set(), {}
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = sorted(n for n in pending if imports[n] <= done)
            for name in ready[:jobs - len(running)]:
                running[pool.submit(compile_one, name)] = name
                pending.remove(name)
            if not running:
                raise RuntimeError("cyclic Lean imports")
            completed, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for future in completed:
                future.result()
                done.add(running.pop(future))
    return stamps


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("reference", "repository", "formal-conjectures", "lean", "build-dir"):
        ap.add_argument("--" + name, required=True, type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--base-only", action="store_true")
    modes.add_argument("--tail-only", action="store_true")
    modes.add_argument("--ordinary-only", action="store_true")
    ap.add_argument("--verdict", type=Path)
    args = ap.parse_args()
    reference = args.reference.resolve()
    ref = reference / "research" / STEP
    revision = subprocess.check_output(["git", "-C", reference, "rev-parse", "HEAD"], text=True).strip()
    clean = subprocess.run(["git", "-C", reference, "diff", "--quiet", "HEAD", "--", "research/" + STEP])
    if revision != REFERENCE or clean.returncode:
        raise ValueError("use the unmodified pinned reference checkout")
    sys.path.insert(0, str(ref))
    import check_full_finite as audit
    repo, formal, lean, version, libs = audit.check_tools(args)
    packages = json.loads((formal / "lake-manifest.json").read_text())["packages"]
    mathlib_pin = next(p["rev"] for p in packages if p["name"] == "mathlib")
    if audit.git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") != mathlib_pin:
        raise ValueError("the Mathlib checkout differs from the pinned Lake manifest")
    build = args.build_dir.resolve()
    src = build / "src"
    src.mkdir(parents=True, exist_ok=True)
    if args.ordinary_only:
        audit.stage_reductions(src, repo)
        original = ("ConductorWeight", "SelbergMass", "ExceptionalBudget", "ConductorTail",
                    "CharacterMoments", "MangoldtMoments", "LargeSieveTail", "EffectiveConductorTail")
        local = ("SharperVaughan", "EffectiveOrdinary", "ExceptionalFamily", "LiteratureBridge")
        extension = Path(__file__).resolve().parent
        for directory, names in ((ref, original), (extension, ("TailComparison",)),
                                 (extension.parent / "ordinary", local)):
            for name in names:
                filename = name + ".lean"
                write(src / filename, (directory / filename).read_text())
        root = "LiteratureBridge"
        hashes = compile_modules(build, lean, libs, args.jobs, [root])
        reports = {t: v for name in local for t, v in
                   audit.REPORT.findall((build / "logs" / (name + ".log")).read_text())}
        final = "GoldbachOrdinary.ordinary_from_literature"
        axioms = {t: sorted(v.split(", ")) for t, v in reports.items()}
        if final not in axioms or any(set(v) - audit.STANDARD for v in axioms.values()):
            raise ValueError(f"unexpected axiom report: {axioms}")
        result = dict(theorem=final, log_n_min=15000, conclusion="ordinary(n) <= 37*n/250",
                      hypotheses=["uncentered character norm sum", "principal character error",
                                  "primitive character mean value"],
                      lean=version, axioms=axioms, modules=len(hashes),
                      root_dependency_sha256=hashes[root], reference_commit=REFERENCE,
                      formal_conjectures_commit=audit.FORMAL_PIN, mathlib_commit=mathlib_pin)
        verdict = json.dumps(result, indent=2) + "\n"
        print(verdict)
        if args.verdict:
            args.verdict.write_text(verdict)
        return
    if args.tail_only:
        audit.stage_reductions(src, repo)
        names = ["TailComparison", "DivisorCorrection"]
        for name in names:
            filename = name + ".lean"
            write(src / filename, Path(__file__).with_name(filename).read_text())
        hashes = compile_modules(build, lean, libs, args.jobs, ["DivisorCorrection"])
        report = {t: v for name in names for t, v in
                  audit.REPORT.findall((build / "logs" / (name + ".log")).read_text())}
        targets = ["divisor_budget", "absolute_comparison", "filtered_le_ordinary", "ordinary_suffices",
                   "public_step_of_tail", "removed_eq_cofactor_sum", "removed_le_cofactor_divisor_bound",
                   "discrepancy_le_cofactor_divisor_bound"]
        axioms = {"GoldbachTail." + t: sorted(report["GoldbachTail." + t].split(", ")) for t in targets}
        if any(set(v) - audit.STANDARD for v in axioms.values()):
            raise ValueError(f"unexpected axioms: {axioms}")
        result = dict(lower=100_000_000, correction="n/1600", sufficient_ordinary_bound="319n/1600",
                      lean=version, axioms=axioms, root_dependency_sha256=hashes["DivisorCorrection"],
                      reference_commit=REFERENCE, formal_conjectures_commit=audit.FORMAL_PIN,
                      mathlib_commit=mathlib_pin)
        verdict = json.dumps(result, indent=2) + "\n"
        print(verdict)
        if args.verdict:
            args.verdict.write_text(verdict)
        return
    stage_base(src, repo, ref, audit)
    if args.base_only:
        compile_modules(build, lean, libs, args.jobs, ["FullWindowVerification", "StreamingRows"])
        return
    generate(src, repo, ref)
    hashes = compile_modules(build, lean, libs, args.jobs, ["CheckedExtension"])
    audit_lines = (build / "logs/CheckedExtension.log").read_text().replace("\n ", " ")
    matches = dict(audit.REPORT.findall(audit_lines))
    theorem = "GoldbachExtension.checked_extension"
    axioms = sorted(matches[theorem].split(", "))
    if set(axioms) - audit.STANDARD:
        raise ValueError(f"unexpected axioms: {axioms}")
    result = dict(theorem=theorem, lower=LOWER, upper=UPPER, new_even_inputs=(UPPER - LOWER) // 2,
                  windows=len(make_windows()), lean=version, axioms=axioms, modules=len(hashes),
                  root_dependency_sha256=hashes["CheckedExtension"], reference_commit=REFERENCE,
                  formal_conjectures_commit=audit.FORMAL_PIN, mathlib_commit=mathlib_pin)
    verdict = json.dumps(result, indent=2) + "\n"
    print(verdict)
    if args.verdict:
        args.verdict.write_text(verdict)


if __name__ == "__main__":
    main()
