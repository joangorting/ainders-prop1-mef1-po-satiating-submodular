# Proportionality, Marginal Envy-Freeness, and Pareto Optimality for Satiating Submodular Goods

Self-contained mathematical paper, zero-dependency Pure Lean 4.36.0 formalization, and deterministic multi-kernel verification bundle affirmatively resolving **Section 7 Open Problem #1** (and settling exact computational complexity via Simple Max-Cut NP-hardness, addressing **Open Problem #2**) of Andersen, Caragiannis, Ipsen, and Søltoft (*Proceedings of the 40th AAAI Conference on Artificial Intelligence (AAAI-26)*, Vol. 40, No. 20, pp. 16631–16638, DOI `10.1609/aaai.v40i20.38704`; full version `arXiv:2508.12453v1`).

## Main Results

In **every** complete allocation instance with $n \ge 1$ agents, a finite set $M$ of indivisible goods, and **satiating submodular** valuations ($v_i(\emptyset) = 0$, $v_i(S) \ge 0$ for all $S \subseteq M$, submodular, allowing negative marginals) over any linearly ordered field $\mathbb{K}$ (including $\mathbb{Q}$ and $\mathbb{R}$):

- A **complete-allocation Maximum Nash Welfare (MNW)** allocation always exists (`exists_mnw`).
- Every complete-allocation MNW allocation is simultaneously **Pareto-optimal (`PO`)**, **marginally envy-free up to one good (`MEF1`)**, and **proportional up to one good (`PROP1`)** (`mnw_is_po`, `mnw_is_mef1`, `mef1_implies_prop1`, `mnw_is_prop1_sharp`, `mnw_is_prop1`).
- In particular, **`PROP1`, `MEF1`, and `PO` are always simultaneously compatible for satiating submodular goods** (`exists_prop1_mef1_po`).
- **Exact computation is NP-hard even for two monotone submodular agents (Proposition 2, `prop1_po_recovers_max_cut`):** for any simple graph $G = (V, E)$ on $d$ vertices, $m = 2d + 2$ goods, and $C = |E| + 1$, the monotone submodular valuations $v_1(S) = C|S| + \operatorname{cut}_G(S \cap V)$ and $v_2(S) = C|S|$ guarantee that every `PROP1 + PO` allocation satisfies $d \le |A_1| \le d + 2$ and recovers a **maximum cut** $A_1 \cap V$ of $G$, establishing NP-hardness under polynomially evaluable succinct valuations (or value-oracle access) via Garey–Johnson–Stockmeyer (1976).
- Sharpness, boundary, and prior-proof witnesses are machine-checked in Lean 4.36.0 over exact `Rat` (with exact MNW uniqueness/characterization for Theorems 6–9):
  1. Monotone closure $\bar{v}(S) = \max_{T \subseteq S} v(T)$ breaks submodularity already at $m = 3$ (`monotoneClosureMC_spec`, `monotone_closure_breaks_submodularity`).
  2. Non-negativity ($v_i(S) \ge 0$) is strictly necessary for both `MNW => PROP1` and `MNW => MEF1` already at $n = 2, m = 3$ (`signed_submodular_breaks_mnw_prop1_mef1`), while unconstrained signed submodular valuations admit no `PROP1` allocation at all at $n = 2, m = 1$ (`unconstrained_signed_submodular_no_prop1`).
  3. Even for strictly satiating submodular valuations, the unique MNW allocation can satisfy `PO + MEF1 + PROP1` while violating `EF1` ($n = 2, m = 4$; `mnw_satiating_breaks_ef1`).
  4. Literal two-stage Caragiannis et al. (TEAC 2019, Algorithm 1) — choosing a maximum-cardinality feasible positive-agent subset $S$ and partitioning $M$ among $S$ with $A_i = \emptyset$ for $i \notin S$ — fails `PO` on satiating submodular goods already at $n = m = 2$, whereas complete-allocation MNW achieves `PO + MEF1 + PROP1` (`teac_algorithm1_fails_po_satiating`).
  5. The standalone positive-welfare ratio inequality in the published proof of Caragiannis et al. (TEAC 2019, Theorem 3.5, p. 12:26) fails strictly on the unique strictly positive-NW MNW allocation for satiating submodular goods already at $n = 2, m = 3$ (`teac_ratio_step_fails_satiating`).

## Multi-Kernel Formal Verification

The Lean formalization (`lean/`) uses **Pure Lean 4.36.0 (`Init` only)** with **zero external library dependencies**, `autoImplicit = false`, zero `sorry`, zero custom axioms, and zero `native_decide`. All **15** exported declarations in `lean/Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`, are independently verified by exact structural Lean `Name` tuples to appear **exactly once** in the exported NDJSON theorem stream prior to external replay, and are checked by **3 independent proof kernels**:

1. **Lean 4.36.0 reference kernel (C++):** `lake --wfail build SatiatingFairness Solution` + `CheckAxioms.lean` + `leanchecker --fresh Solution`.
2. **`nanoda_bin` (independent Rust kernel):** verifies the exported `leanexport` NDJSON environment with `unpermitted_axiom_hard_error = true` (3,215 declarations).
3. **`con-ron --verified` (independent Rust kernel):** verifies the same exported NDJSON environment (2,983 declarations).

Outside Lean, the monotone XOS enumeration (Remark 3), evaluated Lean-vs-Python consistency across all 11 witness valuation functions, small-graph Max-Cut checks, and exhaustive small-instance checks are verified by exact rational arithmetic (`verifiers/verify_examples.py`), while the elementary additive tightness constructions for $n \ge 2$ over $\mathbb{Q}$ or $\mathbb{R}$ (Remark 2) are proved directly in the paper.

## Repository Layout

- `paper/prop1_mef1_po_satiating_submodular.tex` and `.pdf`: complete self-contained paper (deterministically compiled with `Tectonic 0.17.0` and `SOURCE_DATE_EPOCH=1798156800`, 0 warnings and 0 overfull/underfull boxes across every pass and log).
- `lean/`: Pure Lean 4.36.0 formalization (`OrderedField.lean`, `Basic.lean`, `MainTheorems.lean`, `Witnesses.lean`, `MaxCutHardness.lean`, `SatiatingFairness.lean`, `Solution.lean`, `CheckAxioms.lean`).
- `verifiers/verify_examples.py`: zero-dependency Python exact `fractions.Fraction` auditor checking Theorems 5–9, Proposition 1, the Remark 1 monotone tie counterexample, Proposition 2 across all 75 labeled simple graphs on $d \in \{1, 2, 3, 4\}$ (14,810 `PROP1+PO` allocations), evaluated consistency across all 11 actual Lean witness valuation functions via `lake env lean --stdin`, the AAAI-26 Table 1 / Theorem 18 monotone XOS impossibility and `MEF1` failure ($n = 3, m = 7$), and exhaustive enumeration across 240 strictly distinct non-monotone satiating submodular profiles (482 MNW allocations and 7,820 `MEF1` allocations).
- `verifiers/tamper_tests.py`: 43-test heterogeneous adversarial tamper control suite (40 negative controls + 3 positive controls with checker-specific diagnostic assertions) cleanly distinguishing witness mutations (including Theorem 7's intermediate product-15 gap), Lean build warning (`sorry`), axiom-policy gates (`cheat_ax`, `native_decide`), tactic rejections (`decide`), elaborator type mismatch, evaluated arithmetic-expression mismatch (`1 + 1`), **direct Lean C++ reference kernel `Environment.addDeclCore` acceptance and `Kernel.Exception.declTypeMismatch` rejection**, external Rust kernel rejections (`nanoda_bin` defeq/universe/unpermitted-axiom, `con-ron` type-mismatch/universe/parser), omitted-export and dotted-component Name spoofing rejections (`verify_all.sh --check-ndjson-exports`), and production manifest validation including unreadable-directory rejection (`verify_all.sh --check-manifest-only`).
- `verify_all.sh`: read-only 7-gate end-to-end verification pipeline (portable across macOS and Linux; also exposes `--check-manifest-only` and `--check-ndjson-exports`).
- `MANIFEST.sha256`: exact duplicate-free SHA-256 coverage of every file in the release.

## Prerequisites & Reproduction

Verified toolchain versions (note that bit-identical PDF hash matching in Gate 7 depends on the TeX engine/bundle version):

- `lean` / `lake` / `leanchecker` / `leanexport`: **Lean `v4.36.0`** (`Lake 5.0.0`)
- `nanoda_bin`: **`0.4.17`** (independent Rust Lean 4 type-checker)
- `con-ron`: independent Rust Lean 4 type-checker (`--verified` mode)
- `tectonic`: **`0.17.0`** (with `SOURCE_DATE_EPOCH=1798156800`)
- `python3`: **Python 3.10+** (verified with `Python 3.13.18`, stdlib only)
- `shasum` (macOS) or `sha256sum` (Linux)

Run the full read-only pipeline:

```bash
./verify_all.sh
```

`verify_all.sh` never modifies files in the release directory; all Lean builds, kernel exports, tamper tests, and 2-pass PDF determinism checks execute in a temporary workspace, and exact duplicate-free `MANIFEST.sha256` coverage, regular-file checks, unreadable-directory checks, and identical pre/post manifest digests (optionally anchored via `EXPECTED_MANIFEST_SHA256`) are verified both before and after execution.

## AI-Assisted Research & Verification Disclosure

This work was conducted using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, incorporating frontier AI models from Google, OpenAI, and Anthropic for literature analysis, exploratory search, proof drafting, Lean 4 formalization, code synthesis, and independent adversarial auditing. All 15 exported main theorems, finite boundary witnesses, and the Simple Max-Cut reduction (Proposition 2) in `lean/Solution.lean` are independently machine-checked by three formal proof kernels (`Lean 4.36.0` / `leanchecker`, `nanoda_bin`, and `con-ron`); the monotone XOS enumeration, evaluated Lean-vs-Python consistency across all 11 witness valuation functions, small-graph Max-Cut checks, and exhaustive small-instance checks are verified by deterministic exact-rational arithmetic in `verifiers/verify_examples.py`, while the elementary tightness constructions in Remark 2 are proved directly in the paper. The human author (Anders Houlberg) takes full responsibility for the release.
