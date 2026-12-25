#!/usr/bin/env python3
"""
Heterogeneous Adversarial Tamper Control Suite (40 Negative Controls + 3 Positive Controls = 43).

All acceptance-critical checks use explicit conditional exceptions (never `assert`),
so the suite remains fully active under `python3 -O -B`.
Every negative control asserts a specific expected failure diagnostic (not just any exception
or nonzero exit code).

Layers tested:
  Layer 1 (17 neg + 1 pos): Exact rational witness, Theorem 7 top-2 product gap, & evaluated Lean
                            consistency tampers (Theorems 5-9)
  Layer 2 ( 9 neg + 1 pos): Live Lean v4.36.0 controls cleanly distinguishing build warning (`sorry`),
                            axiom-policy checks (`cheat_ax`, `native_decide`), tactic rejections
                            (`decide`), elaborator type mismatch, evaluated arithmetic-expression
                            mismatch (`1 + 1`), AND direct C++ kernel `Environment.addDeclCore`
                            acceptance (positive) & `Kernel.Exception.declTypeMismatch` rejection
  Layer 3 ( 8 neg):         Live external Rust kernel (`nanoda_bin` + `con-ron --verified`) controls:
                            well-scoped wrong-proof substitution (defeq/type mismatch), out-of-scope
                            universe parameter rejection, unpermitted axiom rejection, parser error,
                            omitted-export rejection, AND dotted single-component Lean Name spoofing
                            via production `verify_all.sh --check-ndjson-exports`
  Layer 4 ( 6 neg + 1 pos): Production release manifest validator (`verify_all.sh --check-manifest-only`)
                            covering extra files, empty dirs, symlinks, SHA-256 digest mutation,
                            duplicate manifest entries, AND unreadable directory rejection
"""

import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

SCRIPT_DIR = pathlib.Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

import verify_examples as ve


class TamperEscaped(RuntimeError):
    """Raised when a tampered artifact escapes rejection or fails for the wrong reason."""


def require_test(cond: bool, label: str) -> None:
    if not cond:
        raise TamperEscaped(f"TAMPER ESCAPED DETECTION: {label}")


def expect_raises_msg(fn, exc_type, expected_substr: str, label: str) -> None:
    try:
        fn()
    except exc_type as exc:
        msg = str(exc)
        if expected_substr not in msg:
            raise TamperEscaped(
                f"{label}: raised {exc_type.__name__} with wrong diagnostic {msg!r} (expected substring {expected_substr!r})"
            ) from exc
        return
    raise TamperEscaped(f"TAMPER ESCAPED DETECTION (no {exc_type.__name__}): {label}")


EXPECTED_THEOREMS = {
    "SatiatingFairness.exists_mnw",
    "SatiatingFairness.mnw_is_po",
    "SatiatingFairness.mnw_is_mef1",
    "SatiatingFairness.mef1_implies_prop1",
    "SatiatingFairness.mnw_is_prop1_sharp",
    "SatiatingFairness.mnw_is_prop1",
    "SatiatingFairness.exists_prop1_mef1_po",
    "SatiatingFairness.monotoneClosureMC_spec",
    "SatiatingFairness.monotone_closure_breaks_submodularity",
    "SatiatingFairness.signed_submodular_breaks_mnw_prop1_mef1",
    "SatiatingFairness.unconstrained_signed_submodular_no_prop1",
    "SatiatingFairness.mnw_satiating_breaks_ef1",
    "SatiatingFairness.teac_algorithm1_fails_po_satiating",
    "SatiatingFairness.teac_ratio_step_fails_satiating",
    "SatiatingFairness.prop1_po_recovers_max_cut",
}


def check_axioms_text(txt: str) -> bool:
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    found = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", txt, re.S):
        found[m.group(1)] = {x.strip() for x in m.group(2).split(",") if x.strip()}
    if set(found.keys()) != EXPECTED_THEOREMS:
        return False
    for _, axs in found.items():
        if not axs.issubset(allowed):
            return False
    return True


def run_layer1(lean_work_dir: pathlib.Path) -> tuple[int, int]:
    neg = 0
    pos = 0
    v_mc = [0, 1, 2, 2, 2, 2, 4, 1]
    v_signed = [0, 2, 2, 4, -3, -1, -1, 1]
    v_neg1 = [0, -1]
    v0_ef1 = [0, 3, 2, 3, 2, 3, 4, 2, 2, 3, 4, 2, 4, 2, 6, 1]
    v1_ef1 = [0, 1, 2, 3, 2, 3, 4, 5, 2, 3, 4, 5, 4, 5, 6, 7]
    v0_teac = [0, 2, 0, 1]
    v1_teac = [0, 0, 0, 0]
    v0_ratio = [0, 2, 3, 5, 0, 0, 1, 1]
    v1_ratio = [0, 0, 4, 4, 0, 0, 2, 2]

    # Positive control L1.P1
    ve.verify_theorem5(v_mc)
    ve.verify_theorem6(v_signed)
    ve.verify_unconstrained_signed_no_prop1(v_neg1)
    ve.verify_theorem7(v0_ef1, v1_ef1)
    ve.verify_theorem8(v0_teac, v1_teac)
    ve.verify_theorem9(v0_ratio, v1_ratio)
    ve.verify_lean_evaluated_witnesses(
        ROOT, lean_work_dir, v_mc, v_signed, v_neg1, v0_ef1, v1_ef1, v0_teac, v1_teac, v0_ratio, v1_ratio
    )
    pos += 1

    # Negative controls on Theorem 5
    t = list(v_mc); t[0] = 1
    expect_raises_msg(lambda: ve.verify_theorem5(t), ve.VerificationError,
                      "not satiating submodular", "L1.01 Thm5 v(empty)=1"); neg += 1
    t = list(v_mc); t[7] = -1
    expect_raises_msg(lambda: ve.verify_theorem5(t), ve.VerificationError,
                      "not satiating submodular", "L1.02 Thm5 negative entry"); neg += 1
    t = list(v_mc); t[6] = 5
    expect_raises_msg(lambda: ve.verify_theorem5(t), ve.VerificationError,
                      "not satiating submodular", "L1.03 Thm5 non-submodular v_mc"); neg += 1
    t = [0, 1, 2, 3, 2, 3, 4, 5]
    expect_raises_msg(lambda: ve.verify_theorem5(t), ve.VerificationError,
                      "strictly non-monotone", "L1.04 Thm5 monotone v_mc"); neg += 1

    # Negative controls on Theorem 6
    t = [0, 2, 2, 4, 0, 2, 2, 4]
    expect_raises_msg(lambda: ve.verify_theorem6(t), ve.VerificationError,
                      "at least one negative value", "L1.05 Thm6 non-negative"); neg += 1
    t = list(v_signed); t[3] = 5
    expect_raises_msg(lambda: ve.verify_theorem6(t), ve.VerificationError,
                      "not submodular", "L1.06 Thm6 non-submodular"); neg += 1
    t = [0, 1, 1, 2, -3, -2, -2, -1]
    expect_raises_msg(lambda: ve.verify_theorem6(t), ve.VerificationError,
                      "v_signed(M) must be > 0", "L1.07 Thm6 v(M)<=0"); neg += 1
    t = [0, 2, 2, 4, -1, 1, 1, 3]
    expect_raises_msg(lambda: ve.verify_theorem6(t, check_exact_mnw=False), ve.VerificationError,
                      "unexpectedly satisfies PROP1", "L1.08 Thm6 MNW satisfies PROP1"); neg += 1

    # Negative controls on Theorem 7
    t = list(v0_ef1); t[14] = 9
    expect_raises_msg(lambda: ve.verify_theorem7(t, v1_ef1), ve.VerificationError,
                      "v0 not satiating submodular", "L1.09 Thm7 v0 non-submodular"); neg += 1
    t = list(v0_ef1); t[15] = -1
    expect_raises_msg(lambda: ve.verify_theorem7(t, v1_ef1), ve.VerificationError,
                      "v0 not satiating submodular", "L1.10 Thm7 v0 negative"); neg += 1
    t = list(v1_ef1)
    expect_raises_msg(lambda: ve.verify_theorem7(t, v1_ef1), ve.VerificationError,
                      "strictly non-monotone", "L1.11 Thm7 monotone"); neg += 1
    t = [0, 5, 2, 5, 2, 5, 4, 4, 2, 5, 4, 4, 4, 4, 6, 3]
    expect_raises_msg(lambda: ve.verify_theorem7(t, v1_ef1, check_exact_mnw=False), ve.VerificationError,
                      "unexpectedly satisfies EF1", "L1.12 Thm7 satisfies EF1"); neg += 1

    # Negative controls on Theorems 8 & 9 exercising the actual PO and ratio checks
    expect_raises_msg(lambda: ve.verify_theorem8([0, 1, 0, 1], v1_teac, check_exact_mnw=False),
                      ve.VerificationError, "unexpectedly satisfies PO",
                      "L1.13 Thm8 TEAC Alg 1 output satisfies PO"); neg += 1
    expect_raises_msg(lambda: ve.verify_theorem9(v0_ratio, [0, 0, 2, 2, 0, 0, 2, 2], check_exact_mnw=False),
                      ve.VerificationError, "TEAC ratio inequality unexpectedly held",
                      "L1.14 Thm9 TEAC ratio inequality holds"); neg += 1

    # Negative controls on evaluated Lean-vs-Python witness consistency (including vTEACAlg1_1)
    t = list(v_mc); t[6] = 3
    expect_raises_msg(
        lambda: ve.verify_lean_evaluated_witnesses(
            ROOT, lean_work_dir, t, v_signed, v_neg1, v0_ef1, v1_ef1, v0_teac, v1_teac, v0_ratio, v1_ratio
        ),
        ve.VerificationError, "Evaluated Lean witness vMC mismatch", "L1.15 Evaluated Lean vMC mismatch"
    ); neg += 1
    t = [0, 0, 1, 1]
    expect_raises_msg(
        lambda: ve.verify_lean_evaluated_witnesses(
            ROOT, lean_work_dir, v_mc, v_signed, v_neg1, v0_ef1, v1_ef1, v0_teac, t, v0_ratio, v1_ratio
        ),
        ve.VerificationError, "Evaluated Lean witness vTEACAlg1_1 mismatch", "L1.16 Evaluated Lean vTEACAlg1_1 mismatch"
    ); neg += 1

    # L1.17: Theorem 7 intermediate runner-up product 15 in (12, 18) must be caught!
    t = list(v0_ef1); t[2] = 3; t[14] = 5
    expect_raises_msg(lambda: ve.verify_theorem7(t, v1_ef1, check_exact_mnw=True),
                      ve.VerificationError, "unexpected top-2 positive Nash products",
                      "L1.17 Thm7 intermediate product 15 rejected"); neg += 1

    return neg, pos


def run_layer2_and_3(lean_work_dir: pathlib.Path, ndjson_path: pathlib.Path) -> tuple[int, int]:
    neg = 0
    pos = 0
    env = os.environ.copy()

    def build_tampered_copy(
        rel_file: str,
        mutator,
        label: str,
        expect_build_fail: bool = True,
        expected_diag: str = "",
    ):
        nonlocal neg
        with tempfile.TemporaryDirectory(prefix="satiating_tamper_lean_") as td:
            work = pathlib.Path(td) / "lean"
            shutil.copytree(lean_work_dir, work)
            target = work / rel_file
            old_txt = target.read_text(encoding="utf-8")
            new_txt = mutator(old_txt)
            require_test(new_txt != old_txt, f"{label}: mutator had no effect")
            target.write_text(new_txt, encoding="utf-8")
            for f in (work / ".lake").rglob("*"):
                if f.is_file() and f.stem in {target.stem, "Witnesses", "SatiatingFairness", "Solution"}:
                    f.unlink(missing_ok=True)
            cmd = ["lake", "--wfail", "build", "SatiatingFairness", "Solution"] if expect_build_fail else ["lake", "build", "SatiatingFairness", "Solution"]
            proc = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
            combined = proc.stdout + "\n" + proc.stderr
            if expect_build_fail:
                require_test(proc.returncode != 0, f"{label}: lake --wfail build unexpectedly succeeded")
                if expected_diag:
                    require_test(expected_diag in combined, f"{label}: missing expected diagnostic {expected_diag!r} in {combined!r}")
            else:
                require_test(proc.returncode == 0, f"{label}: setup build failed unexpectedly: {combined}")
                ax = subprocess.run(
                    ["lake", "env", "lean", "CheckAxioms.lean"],
                    cwd=work, env=env, capture_output=True, text=True
                )
                require_test(not check_axioms_text(ax.stdout), f"{label}: axiom gate failed to reject")
                if expected_diag:
                    require_test(expected_diag in ax.stdout, f"{label}: missing expected axiom diagnostic {expected_diag!r}")
            neg += 1

    # L2.01: Inject `sorry` -> lake --wfail build fails on warning-as-error
    build_tampered_copy(
        "SatiatingFairness/MainTheorems.lean",
        lambda s: s.replace("theorem mnw_is_po", "theorem mnw_is_po_tamper : False := by sorry\n\ntheorem mnw_is_po", 1),
        "L2.01 sorry injection rejected by lake --wfail",
        expect_build_fail=True,
        expected_diag="declaration uses `sorry`",
    )

    # L2.02: Inject custom axiom into `exists_prop1_mef1_po` -> axiom-policy gate rejects
    build_tampered_copy(
        "SatiatingFairness/MainTheorems.lean",
        lambda s: s.replace(
            "theorem exists_prop1_mef1_po",
            "axiom cheat_ax : ∀ (P : Prop), P\n\ntheorem exists_prop1_mef1_po",
            1,
        ).replace(
            "  obtain ⟨A, hA⟩ := exists_mnw hn v\n  exact ⟨A, mnw_is_po (fun k => (hv k).nonneg) hA, mnw_is_mef1 hv hA, mnw_is_prop1 hn hv hA⟩",
            "  have _ := hn\n  have _ := hv\n  exact cheat_ax _",
            1,
        ),
        "L2.02 custom axiom rejected by axiom-policy gate",
        expect_build_fail=False,
        expected_diag="cheat_ax",
    )

    # L2.03: Inject `native_decide` -> axiom-policy gate rejects
    build_tampered_copy(
        "SatiatingFairness/Witnesses.lean",
        lambda s: s.replace(
            "have hnn : ∀ a : Fin 8, (0 : Int) ≤ mcTableInt a.val := by decide",
            "have hnn : ∀ a : Fin 8, (0 : Int) ≤ mcTableInt a.val := by native_decide",
            1,
        ),
        "L2.03 native_decide rejected by axiom-policy gate",
        expect_build_fail=False,
        expected_diag="native_decide",
    )

    # L2.04: Mutate mcTableInt (4 -> 2) -> tactic `decide` rejects Theorem 5
    build_tampered_copy(
        "SatiatingFairness/Witnesses.lean",
        lambda s: s.replace("| 6 => 4", "| 6 => 2", 1),
        "L2.04 mutated mcTableInt rejected by tactic decide",
        expect_build_fail=True,
        expected_diag="Tactic `decide` proved that the proposition",
    )

    # L2.05: Mutate signedTableInt (-3 -> 0) -> tactic `decide` rejects Theorem 6
    build_tampered_copy(
        "SatiatingFairness/Witnesses.lean",
        lambda s: s.replace("| 4 => -3", "| 4 => 0", 1),
        "L2.05 mutated signedTableInt rejected by tactic decide",
        expect_build_fail=True,
        expected_diag="Tactic `decide` proved that the proposition",
    )

    # L2.06: Mutate teacAlg1Table0Int (1 -> 2) -> tactic `decide` rejects Theorem 8
    build_tampered_copy(
        "SatiatingFairness/Witnesses.lean",
        lambda s: s.replace("def teacAlg1Table0Int : Nat → Int\n  | 0 => 0\n  | 1 => 2\n  | 2 => 0\n  | 3 => 1",
                            "def teacAlg1Table0Int : Nat → Int\n  | 0 => 0\n  | 1 => 2\n  | 2 => 0\n  | 3 => 2", 1),
        "L2.06 mutated teacAlg1Table0Int rejected by tactic decide",
        expect_build_fail=True,
        expected_diag="Tactic `decide` proved that the proposition",
    )

    # L2.07: Elaborator-level wrong-proof substitution (Theorem 8 term for Theorem 9)
    build_tampered_copy(
        "SatiatingFairness/Witnesses.lean",
        lambda s: re.sub(
            r"(theorem teac_ratio_step_fails_satiating :.*? := )by\n.*",
            r"\1teac_algorithm1_fails_po_satiating\n\nend SatiatingFairness\n",
            s,
            count=1,
            flags=re.S,
        ),
        "L2.07 wrong-proof substitution rejected by Lean elaborator",
        expect_build_fail=True,
        expected_diag="Type mismatch",
    )

    # L2.08: Arithmetic expression mutation `| 7 => 1` -> `| 7 => 1 + 1` in mcTableInt
    #        caught by actual evaluated Lean witness check
    with tempfile.TemporaryDirectory(prefix="satiating_tamper_eval_") as td:
        work = pathlib.Path(td) / "lean"
        shutil.copytree(lean_work_dir, work)
        wit = work / "SatiatingFairness" / "Witnesses.lean"
        txt = wit.read_text(encoding="utf-8")
        mut_txt = txt.replace(
            "def mcTableInt : Nat → Int\n  | 0 => 0\n  | 1 => 1\n  | 2 => 2\n  | 3 => 2\n  | 4 => 2\n  | 5 => 2\n  | 6 => 4\n  | 7 => 1",
            "def mcTableInt : Nat → Int\n  | 0 => 0\n  | 1 => 1\n  | 2 => 2\n  | 3 => 2\n  | 4 => 2\n  | 5 => 2\n  | 6 => 4\n  | 7 => 1 + 1",
            1,
        )
        require_test(mut_txt != txt, "L2.08 setup: mcTableInt mutator had no effect")
        wit.write_text(mut_txt, encoding="utf-8")
        for f in (work / ".lake").rglob("*"):
            if f.is_file() and f.stem in {"Witnesses", "SatiatingFairness", "Solution"}:
                f.unlink(missing_ok=True)
        b = subprocess.run(["lake", "--wfail", "build", "SatiatingFairness"], cwd=work, env=env, capture_output=True, text=True)
        require_test(b.returncode == 0, f"L2.08 setup: mutated Witnesses.lean failed to build: {b.stdout}\n{b.stderr}")
        expect_raises_msg(
            lambda: ve.verify_lean_evaluated_witnesses(
                ROOT, work,
                [0, 1, 2, 2, 2, 2, 4, 1],
                [0, 2, 2, 4, -3, -1, -1, 1],
                [0, -1],
                [0, 3, 2, 3, 2, 3, 4, 2, 2, 3, 4, 2, 4, 2, 6, 1],
                [0, 1, 2, 3, 2, 3, 4, 5, 2, 3, 4, 5, 4, 5, 6, 7],
                [0, 2, 0, 1],
                [0, 0, 0, 0],
                [0, 2, 3, 5, 0, 0, 1, 1],
                [0, 0, 4, 4, 0, 0, 2, 2],
            ),
            ve.VerificationError,
            "Evaluated Lean witness vMC mismatch",
            "L2.08 arithmetic expression | 7 => 1 + 1 caught by evaluated Lean check",
        )
        neg += 1

    # L2.P1 (Positive) & L2.09 (Negative): Direct Lean C++ reference kernel check via Environment.addDeclCore!
    # Bypasses elaborator/tactics completely by submitting compiled kernel Expr declarations directly.
    kernel_probe = """import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Solution }] {}
  let some ci8 := env.find? `SatiatingFairness.teac_algorithm1_fails_po_satiating
    | throw <| IO.userError "missing thm8"
  let some ci9 := env.find? `SatiatingFairness.teac_ratio_step_fails_satiating
    | throw <| IO.userError "missing thm9"
  let .thmInfo ti8 := ci8 | throw <| IO.userError "thm8 not thmInfo"
  let .thmInfo ti9 := ci9 | throw <| IO.userError "thm9 not thmInfo"
  let dGood := Declaration.thmDecl {
    name := `KernelReplay.goodThm9
    levelParams := ti9.levelParams
    type := ti9.type
    value := ti9.value
  }
  match env.addDeclCore 0 0 dGood none with
  | .ok _ => IO.println "KERNEL_POS: OK"
  | .error e =>
    let msg ← e.toMessageData {} |>.toString
    throw <| IO.userError s!"KERNEL_POS_FAIL: {msg}"
  let dBad := Declaration.thmDecl {
    name := `KernelReplay.badThm9
    levelParams := ti9.levelParams
    type := ti9.type
    value := ti8.value
  }
  match env.addDeclCore 0 0 dBad none with
  | .ok _ => throw <| IO.userError "KERNEL_NEG_ESCAPED"
  | .error (.declTypeMismatch ..) => IO.println "KERNEL_NEG: Kernel.Exception.declTypeMismatch"
  | .error e =>
    let msg ← e.toMessageData {} |>.toString
    throw <| IO.userError s!"KERNEL_NEG_WRONG_ERROR: {msg}"

#eval main
"""
    p_kern = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=kernel_probe,
        cwd=lean_work_dir,
        env=env,
        capture_output=True,
        text=True,
    )
    out_kern = p_kern.stdout + "\n" + p_kern.stderr
    require_test(p_kern.returncode == 0 and "KERNEL_POS: OK" in out_kern,
                 f"L2.P1 direct kernel addDeclCore positive control failed: {out_kern!r}")
    pos += 1
    require_test("KERNEL_NEG: Kernel.Exception.declTypeMismatch" in out_kern,
                 f"L2.09 direct kernel addDeclCore wrong-proof control failed: {out_kern!r}")
    neg += 1

    # Layer 3: External Rust kernel negative controls (`nanoda_bin` + `con-ron --verified`) + 15-export NDJSON gate
    raw_lines = ndjson_path.read_text(encoding="utf-8").splitlines()
    require_test(len(raw_lines) > 100, "L3 setup: ndjson unexpectedly small")

    expected_tuples = {
        (("str", "SatiatingFairness"), ("str", nm.split(".", 1)[1])): nm
        for nm in EXPECTED_THEOREMS
    }
    names: dict[int, tuple[tuple[str, object], ...]] = {0: ()}
    name_line_idx: dict[int, int] = {}
    thm_records: dict[str, tuple[int, dict]] = {}
    for idx, line in enumerate(raw_lines):
        if idx == 0:
            continue
        rec = json.loads(line)
        if "in" in rec:
            nid = rec["in"]
            name_line_idx[nid] = idx
            if "str" in rec:
                names[nid] = names[rec["str"]["pre"]] + (("str", rec["str"]["str"]),)
            elif "num" in rec:
                names[nid] = names[rec["num"]["pre"]] + (("num", rec["num"]["i"]),)
        elif "thm" in rec:
            nm_tup = names.get(rec["thm"]["name"])
            if nm_tup in expected_tuples:
                thm_records[expected_tuples[nm_tup]] = (idx, rec)

    require_test(set(thm_records.keys()) == EXPECTED_THEOREMS,
                 f"L3 setup: expected all 15 headline theorems in NDJSON, got {len(thm_records)}")
    t8_name = "SatiatingFairness.teac_algorithm1_fails_po_satiating"
    t9_name = "SatiatingFairness.teac_ratio_step_fails_satiating"
    omit_name = "SatiatingFairness.unconstrained_signed_submodular_no_prop1"
    _, rec8 = thm_records[t8_name]
    idx9, rec9 = thm_records[t9_name]
    idx_omit, _ = thm_records[omit_name]

    with tempfile.TemporaryDirectory(prefix="satiating_tamper_kernels_") as td:
        tdp = pathlib.Path(td)

        # Control set A: Well-scoped wrong-proof substitution (Theorem 8 proof -> Theorem 9 value)
        swap_lines = list(raw_lines)
        rec9_swap = json.loads(json.dumps(rec9))
        rec9_swap["thm"]["value"] = rec8["thm"]["value"]
        swap_lines[idx9] = json.dumps(rec9_swap, separators=(",", ":"))
        swap_ndjson = tdp / "swap_proof.ndjson"
        swap_ndjson.write_text("\n".join(swap_lines) + "\n", encoding="utf-8")

        # L3.01: Well-scoped wrong-proof substitution rejected by nanoda_bin (defeq failure)
        cfg_swap = tdp / "nanoda_swap.json"
        cfg_swap.write_text(json.dumps({
            "export_file_path": str(swap_ndjson),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }), encoding="utf-8")
        p_nan_swap = subprocess.run(["nanoda_bin", str(cfg_swap)], env=env, capture_output=True, text=True)
        out_nan_swap = p_nan_swap.stdout + "\n" + p_nan_swap.stderr
        require_test(p_nan_swap.returncode != 0 and "assertion failed: self.def_eq(u, v)" in out_nan_swap,
                     f"L3.01 well-scoped wrong-proof substitution wrong diagnostic on nanoda_bin: {out_nan_swap!r}")
        neg += 1

        # L3.02: Well-scoped wrong-proof substitution rejected by con-ron --verified (type mismatch)
        p_con_swap = subprocess.run(["con-ron", "--verified", "--jobs=2", str(swap_ndjson)],
                                    env=env, capture_output=True, text=True)
        out_con_swap = p_con_swap.stdout + "\n" + p_con_swap.stderr
        require_test(
            p_con_swap.returncode != 0
            and "rejected: type mismatch in declaration" in out_con_swap
            and t9_name in out_con_swap,
            f"L3.02 well-scoped wrong-proof substitution wrong diagnostic on con-ron: {out_con_swap!r}",
        )
        neg += 1

        # Control set B: Out-of-scope expression ID (value = 0 -> undeclared universe parameter)
        oob_lines = list(raw_lines)
        rec9_oob = json.loads(json.dumps(rec9))
        rec9_oob["thm"]["value"] = 0
        oob_lines[idx9] = json.dumps(rec9_oob, separators=(",", ":"))
        oob_ndjson = tdp / "oob_proof.ndjson"
        oob_ndjson.write_text("\n".join(oob_lines) + "\n", encoding="utf-8")

        # L3.03: Out-of-scope expr ID rejected by nanoda_bin (universe parameter check)
        cfg_oob = tdp / "nanoda_oob.json"
        cfg_oob.write_text(json.dumps({
            "export_file_path": str(oob_ndjson),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }), encoding="utf-8")
        p_nan_oob = subprocess.run(["nanoda_bin", str(cfg_oob)], env=env, capture_output=True, text=True)
        out_nan_oob = p_nan_oob.stdout + "\n" + p_nan_oob.stderr
        require_test(p_nan_oob.returncode != 0 and "all_uparams_defined" in out_nan_oob,
                     f"L3.03 out-of-scope expr ID wrong diagnostic on nanoda_bin: {out_nan_oob!r}")
        neg += 1

        # L3.04: Out-of-scope expr ID rejected by con-ron --verified (undeclared universe parameter)
        p_con_oob = subprocess.run(["con-ron", "--verified", "--jobs=2", str(oob_ndjson)],
                                   env=env, capture_output=True, text=True)
        out_con_oob = p_con_oob.stdout + "\n" + p_con_oob.stderr
        require_test(p_con_oob.returncode != 0 and "rejected: undeclared universe parameter in value" in out_con_oob,
                     f"L3.04 out-of-scope expr ID wrong diagnostic on con-ron: {out_con_oob!r}")
        neg += 1

        # L3.05: Unpermitted axiom rejected by nanoda_bin
        cfg_forbid = tdp / "nanoda_forbid.json"
        cfg_forbid.write_text(json.dumps({
            "export_file_path": str(ndjson_path),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "print_success_message": True,
        }), encoding="utf-8")
        p_forbid = subprocess.run(["nanoda_bin", str(cfg_forbid)], env=env, capture_output=True, text=True)
        out_forbid = p_forbid.stdout + "\n" + p_forbid.stderr
        require_test(p_forbid.returncode != 0 and 'unpermitted axiom "Classical.choice"' in out_forbid,
                     f"L3.05 unpermitted axiom wrong diagnostic on nanoda_bin: {out_forbid!r}")
        neg += 1

        # L3.06: Corrupted NDJSON record rejected by con-ron --verified (parser error)
        corrupt = tdp / "corrupt.ndjson"
        bad_lines = list(raw_lines)
        bad_lines[-1] = '{"axiom": {"name": 999999999, "levelParams": [], "type": 0}}'
        corrupt.write_text("\n".join(bad_lines) + "\n", encoding="utf-8")
        p_cor = subprocess.run(["con-ron", "--verified", "--jobs=2", str(corrupt)],
                               env=env, capture_output=True, text=True)
        out_cor = p_cor.stdout + "\n" + p_cor.stderr
        require_test(p_cor.returncode != 0 and "missing key" in out_cor,
                     f"L3.06 corrupted NDJSON wrong diagnostic on con-ron: {out_cor!r}")
        neg += 1

        # L3.07: Omitted headline theorem in NDJSON rejected by production verify_all.sh --check-ndjson-exports
        omit_lines = [ln for i, ln in enumerate(raw_lines) if i != idx_omit]
        omit_ndjson = tdp / "omit_export.ndjson"
        omit_ndjson.write_text("\n".join(omit_lines) + "\n", encoding="utf-8")
        p_omit = subprocess.run(
            ["bash", str(ROOT / "verify_all.sh"), "--check-ndjson-exports", str(omit_ndjson)],
            env=env, capture_output=True, text=True,
        )
        out_omit = p_omit.stdout + "\n" + p_omit.stderr
        require_test(
            p_omit.returncode != 0
            and "Missing exported theorem record(s) in NDJSON" in out_omit
            and omit_name in out_omit,
            f"L3.07 omitted NDJSON export wrong diagnostic: {out_omit!r}",
        )
        neg += 1

        # L3.08: Dotted single-component Lean Name spoofing rejected by structural --check-ndjson-exports
        mc_name = "SatiatingFairness.prop1_po_recovers_max_cut"
        _, rec_mc = thm_records[mc_name]
        mc_nid = rec_mc["thm"]["name"]
        mc_name_idx = name_line_idx[mc_nid]
        dotted_lines = list(raw_lines)
        dotted_lines[mc_name_idx] = json.dumps(
            {"in": mc_nid, "str": {"pre": 0, "str": mc_name}}, separators=(",", ":")
        )
        dotted_ndjson = tdp / "dotted_name.ndjson"
        dotted_ndjson.write_text("\n".join(dotted_lines) + "\n", encoding="utf-8")
        p_dot = subprocess.run(
            ["bash", str(ROOT / "verify_all.sh"), "--check-ndjson-exports", str(dotted_ndjson)],
            env=env, capture_output=True, text=True,
        )
        out_dot = p_dot.stdout + "\n" + p_dot.stderr
        require_test(
            p_dot.returncode != 0
            and "Missing exported theorem record(s) in NDJSON" in out_dot
            and mc_name in out_dot,
            f"L3.08 dotted single-component Name spoofing wrong diagnostic: {out_dot!r}",
        )
        neg += 1

    return neg, pos


def run_layer4() -> tuple[int, int]:
    """Invoke the EXACT production manifest validator (`verify_all.sh --check-manifest-only`) directly."""
    neg = 0
    pos = 0
    verify_sh = ROOT / "verify_all.sh"
    require_test(verify_sh.is_file(), "L4 setup: verify_all.sh must exist")
    require_test((ROOT / "MANIFEST.sha256").is_file(), "L4 setup: MANIFEST.sha256 must exist")

    def run_prod_manifest(target_dir: pathlib.Path) -> tuple[int, str]:
        p = subprocess.run(
            ["bash", str(verify_sh), "--check-manifest-only", str(target_dir)],
            capture_output=True, text=True,
        )
        return p.returncode, p.stdout + "\n" + p.stderr

    # Positive control L4.P1
    rc, out = run_prod_manifest(ROOT)
    require_test(rc == 0 and "MANIFEST EXACT COVERAGE PASS" in out,
                 f"L4.P1 production manifest validator failed on clean release: {out!r}")
    pos += 1

    with tempfile.TemporaryDirectory(prefix="satiating_tamper_manifest_") as td:
        copy_root = pathlib.Path(td) / "rel"
        shutil.copytree(ROOT, copy_root)

        # L4.01: Unlisted extra file
        extra = copy_root / "unlisted_extra.txt"
        extra.write_text("rogue", encoding="utf-8")
        rc, out = run_prod_manifest(copy_root)
        require_test(rc != 0 and "MANIFEST.sha256 coverage mismatch" in out,
                     f"L4.01 unlisted file wrong diagnostic: {out!r}")
        extra.unlink()
        neg += 1

        # L4.02: Empty directory
        edir = copy_root / "empty_dir"
        edir.mkdir()
        rc, out = run_prod_manifest(copy_root)
        require_test(rc != 0 and "Empty directory in release" in out,
                     f"L4.02 empty directory wrong diagnostic: {out!r}")
        edir.rmdir()
        neg += 1

        # L4.03: Symlink injection
        slink = copy_root / "bad_link"
        slink.symlink_to("README.md")
        rc, out = run_prod_manifest(copy_root)
        require_test(rc != 0 and "Symlink file in release" in out,
                     f"L4.03 symlink injection wrong diagnostic: {out!r}")
        slink.unlink()
        neg += 1

        # L4.04: File content mutation (SHA-256 digest mismatch)
        readme = copy_root / "README.md"
        orig = readme.read_bytes()
        readme.write_bytes(orig + b"\n")
        rc, out = run_prod_manifest(copy_root)
        require_test(rc != 0 and "FAILED" in out,
                     f"L4.04 file digest mutation wrong diagnostic: {out!r}")
        readme.write_bytes(orig)
        neg += 1

        # L4.05: Duplicate valid entry appended to MANIFEST.sha256
        mcopy = copy_root / "MANIFEST.sha256"
        orig_m = mcopy.read_text(encoding="utf-8")
        first_line = orig_m.splitlines()[0]
        mcopy.write_text(orig_m + first_line + "\n", encoding="utf-8")
        rc, out = run_prod_manifest(copy_root)
        require_test(rc != 0 and "Duplicate MANIFEST.sha256 entry" in out,
                     f"L4.05 duplicate manifest entry wrong diagnostic: {out!r}")
        mcopy.write_text(orig_m, encoding="utf-8")
        neg += 1

        # L4.06: Unreadable directory containing an unmanifested file must NOT be silently skipped
        udir = copy_root / "unreadable_dir"
        udir.mkdir()
        (udir / "hidden.txt").write_text("hidden", encoding="utf-8")
        try:
            os.chmod(udir, 0o000)
            rc, out = run_prod_manifest(copy_root)
            require_test(rc != 0 and "Directory enumeration failed" in out,
                         f"L4.06 unreadable directory escaped production manifest check: {out!r}")
        finally:
            os.chmod(udir, 0o700)
            shutil.rmtree(udir, ignore_errors=True)
        neg += 1

    return neg, pos


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-work-dir", type=pathlib.Path, required=True)
    parser.add_argument("--ndjson", type=pathlib.Path, required=True)
    args = parser.parse_args()

    n1, p1 = run_layer1(args.lean_work_dir)
    n23, p23 = run_layer2_and_3(args.lean_work_dir, args.ndjson)
    n4, p4 = run_layer4()
    total_neg = n1 + n23 + n4
    total_pos = p1 + p23 + p4
    require_test(total_neg == 40 and total_pos == 3,
                 f"Expected exactly 40 negative + 3 positive controls, got {total_neg} + {total_pos}")
    print(f"TAMPER CONTROL SUITE PASS: {total_neg} negative controls rejected + {total_pos} positive controls accepted ({total_neg + total_pos} total).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
