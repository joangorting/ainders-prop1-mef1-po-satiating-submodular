#!/usr/bin/env python3
"""
Zero-dependency exact rational/integer verifier for:
  "Proportionality, Marginal Envy-Freeness, and Pareto Optimality for Satiating Submodular Goods"

All checks use explicit conditional exceptions (never `assert`), so every check remains
fully active under `python3 -O -B`.

Verifies:
  1. Theorem 5 witness (m=3): satiating submodular v_mc whose monotone closure is non-submodular.
  2. Theorem 6 witness (n=2, m=3): signed submodular v_signed where EVERY MNW fails PROP1 and MEF1,
     plus Proposition 1 unconstrained signed non-existence of PROP1 (n=2, m=1, v({0})=-1).
  3. Theorem 7 witness (n=2, m=4): strictly satiating submodular v_ef1 where the unique MNW
     satisfies PO + MEF1 + PROP1 while violating EF1, strictly verifying top-2 positive Nash
     products [18, 12] and all six product-12 runner-up allocations.
  4. Theorem 8 witness (n=2, m=2): literal two-stage TEAC 2019 Algorithm 1 fails PO on satiating
     goods while complete-allocation MNW achieves PO + MEF1 + PROP1, plus the Remark 1 monotone
     Stage-1 tie counterexample (n=2, m=1, v1({g})=1, v2({g})=2).
  5. Theorem 9 witness (n=2, m=3): TEAC 2019 Theorem 3.5 standalone ratio inequality fails on the
     unique strictly positive-NW MNW allocation for satiating submodular goods.
  6. Proposition 2 (Simple Max-Cut NP-hardness reduction): exhaustive verification across all 75
     labeled simple graphs on d in {1, 2, 3, 4} vertices (monotonicity, submodularity, bundle-size
     window d <= |A_1| <= d + 2, and maximum-cut recovery for every PROP1 + PO allocation).
  7. Actual evaluated Lean 4.36.0 consistency: evaluates all 11 witness valuation functions
     (`vMC`, `vSigned 0/1`, `vNegOne 0/1`, `vEF1Sep 0/1`, `vTEACAlg1 0/1`, `vRatioGap 0/1`)
     across every subset mask via `lake env lean --stdin` and checks exact rational equality.
  8. Primary-source reproduction of Andersen et al. (AAAI 2026 Table 1 & Theorem 18;
     arXiv:2508.12453v1 Theorem 21) monotone XOS impossibility of PROP1 + PO (n=3, m=7),
     including verification that all 126 MNW allocations fail MEF1.
  9. Deterministic exhaustive exact-arithmetic verification of Theorems 1-4 across 240 strictly
     distinct non-monotone satiating submodular profiles (checking every MNW allocation for
     PO/MEF1/PROP1/sharp-PROP1 and every MEF1 allocation for MEF1 => PROP1).
"""

import argparse
from fractions import Fraction
import itertools
import os
import pathlib
import random
import shutil
import subprocess
import sys
import tempfile


class VerificationError(RuntimeError):
    """Raised when any mathematical or consistency check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def check_submodular(v: list[Fraction], m: int, require_nonneg: bool = True) -> bool:
    if len(v) != (1 << m):
        return False
    if v[0] != 0:
        return False
    if require_nonneg and any(x < 0 for x in v):
        return False
    for s in range(1 << m):
        for t in range(s, 1 << m):
            if v[s | t] + v[s & t] > v[s] + v[t]:
                return False
    return True


def is_monotone(v: list[Fraction], m: int) -> bool:
    for s in range(1 << m):
        for g in range(m):
            if not (s & (1 << g)):
                if v[s | (1 << g)] < v[s]:
                    return False
    return True


def all_allocations(n: int, m: int) -> list[tuple[int, ...]]:
    out = []
    for assign in itertools.product(range(n), repeat=m):
        masks = [0] * n
        for g, ag in enumerate(assign):
            masks[ag] |= 1 << g
        out.append(tuple(masks))
    return out


def find_mnw_allocations(vals: list[list[Fraction]], allocs: list[tuple[int, ...]]):
    n = len(vals)
    best_key = None
    mnws = []
    for a in allocs:
        u = [vals[i][a[i]] for i in range(n)]
        ne = sum(1 for x in u if x > 0)
        prod = Fraction(1)
        for x in u:
            if x > 0:
                prod *= x
        key = (ne, prod)
        if best_key is None or key > best_key:
            best_key = key
            mnws = [a]
        elif key == best_key:
            mnws.append(a)
    return best_key, mnws


def find_teac_alg1_allocations(vals: list[list[Fraction]], allocs: list[tuple[int, ...]]):
    """Literal two-stage Caragiannis et al. (TEAC 2019, Algorithm 1, p. 12:8):
    - Stage 1: find all maximum-cardinality feasible positive-agent subsets S subseteq [n]
      (those for which some complete allocation gives v_i(B_i) > 0 for every i in S).
    - Stage 2: for each such maximum-cardinality S, maximize prod_{i in S} v_i(A_i) over
      complete allocations satisfying A_i = empty for every i not in S.
    Returns (max_size, all_outputs_with_S) where each item is (S_tuple, alloc, prod_S)."""
    n = len(vals)
    feasible_sets = []
    for s_mask in range(1 << n):
        s_agents = tuple(i for i in range(n) if s_mask & (1 << i))
        if any(all(vals[i][b[i]] > 0 for i in s_agents) for b in allocs):
            feasible_sets.append(s_agents)
    require(len(feasible_sets) > 0, "TEAC Algorithm 1: empty feasible set list")
    max_card = max(len(s) for s in feasible_sets)
    max_sets = [s for s in feasible_sets if len(s) == max_card]

    outputs = []
    for s_agents in max_sets:
        s_set = set(s_agents)
        eligible = [a for a in allocs if all(a[i] == 0 for i in range(n) if i not in s_set)]
        best_prod = None
        best_allocs = []
        for a in eligible:
            prod = Fraction(1)
            for i in s_agents:
                prod *= vals[i][a[i]]
            if best_prod is None or prod > best_prod:
                best_prod = prod
                best_allocs = [a]
            elif prod == best_prod:
                best_allocs.append(a)
        for a in best_allocs:
            outputs.append((s_agents, a, best_prod))
    return max_card, outputs


def is_po(vals: list[list[Fraction]], a: tuple[int, ...], allocs: list[tuple[int, ...]]) -> bool:
    n = len(vals)
    cur = tuple(vals[i][a[i]] for i in range(n))
    for b in allocs:
        cand = tuple(vals[i][b[i]] for i in range(n))
        if all(c >= x for c, x in zip(cand, cur)) and any(c > x for c, x in zip(cand, cur)):
            return False
    return True


def is_mef1(vals: list[list[Fraction]], a: tuple[int, ...], m: int) -> bool:
    n = len(vals)
    for i in range(n):
        vi = vals[i]
        ai = a[i]
        for j in range(n):
            aj = a[j]
            if aj == 0:
                continue
            ok = False
            for g in range(m):
                if aj & (1 << g):
                    rem = aj ^ (1 << g)
                    marg = vi[rem | ai] - vi[ai]
                    if marg <= vi[ai]:
                        ok = True
                        break
            if not ok:
                return False
    return True


def is_prop1(vals: list[list[Fraction]], a: tuple[int, ...], m: int) -> bool:
    n = len(vals)
    full = (1 << m) - 1
    for i in range(n):
        vi = vals[i]
        thr = vi[full] / n
        if vi[a[i]] >= thr:
            continue
        ok = False
        for g in range(m):
            if not (a[i] & (1 << g)):
                if vi[a[i] | (1 << g)] >= thr:
                    ok = True
                    break
        if not ok:
            return False
    return True


def is_prop1_sharp(vals: list[list[Fraction]], a: tuple[int, ...], m: int) -> bool:
    n = len(vals)
    full = (1 << m) - 1
    for i in range(n):
        vi = vals[i]
        ai = a[i]
        if vi[full] <= vi[ai]:
            continue
        ok = False
        for g in range(m):
            if not (ai & (1 << g)):
                v_ins = vi[ai | (1 << g)]
                if v_ins > vi[ai] and vi[full] < n * v_ins:
                    if vi[ai] != 0 or vi[full] <= (n - 1) * v_ins:
                        ok = True
                        break
        if not ok:
            return False
    return True


def is_ef1(vals: list[list[Fraction]], a: tuple[int, ...], m: int) -> bool:
    n = len(vals)
    for i in range(n):
        vi = vals[i]
        ai = a[i]
        for j in range(n):
            aj = a[j]
            if vi[aj] <= vi[ai]:
                continue
            ok = False
            for g in range(m):
                if aj & (1 << g):
                    if vi[aj ^ (1 << g)] <= vi[ai]:
                        ok = True
                        break
            if not ok:
                return False
    return True


def verify_theorem5(v_mc_ints: list[int]) -> None:
    m = 3
    v = [Fraction(x) for x in v_mc_ints]
    require(check_submodular(v, m, require_nonneg=True), "Theorem 5: v_mc is not satiating submodular")
    require(v[(1 << m) - 1] > 0, "Theorem 5: v_mc(M) must be > 0")
    require(not is_monotone(v, m), "Theorem 5: v_mc must be strictly non-monotone")
    v_bar = [max(v[sub] for sub in range(1 << m) if (sub & s) == sub) for s in range(1 << m)]
    require(not check_submodular(v_bar, m, require_nonneg=True), "Theorem 5: v_bar unexpectedly submodular")
    require(v_bar[3] + v_bar[5] < v_bar[1] + v_bar[7], "Theorem 5: explicit violation pair failed")


def verify_theorem6(v_signed_ints: list[int], check_exact_mnw: bool = True) -> None:
    n, m = 2, 3
    v = [Fraction(x) for x in v_signed_ints]
    require(check_submodular(v, m, require_nonneg=False), "Theorem 6: v_signed is not submodular")
    require(v[(1 << m) - 1] > 0, "Theorem 6: v_signed(M) must be > 0")
    require(any(x < 0 for x in v), "Theorem 6: v_signed must take at least one negative value")
    vals = [v, v]
    allocs = all_allocations(n, m)
    best_key, mnws = find_mnw_allocations(vals, allocs)
    for a in mnws:
        require(not is_prop1(vals, a, m), f"Theorem 6: MNW {a} unexpectedly satisfies PROP1")
        require(not is_mef1(vals, a, m), f"Theorem 6: MNW {a} unexpectedly satisfies MEF1")
    if check_exact_mnw:
        require(best_key == (1, Fraction(4)), f"Theorem 6: unexpected MNW key {best_key}")
        require(set(mnws) == {(3, 4), (4, 3)}, f"Theorem 6: unexpected MNW set {mnws}")


def verify_unconstrained_signed_no_prop1(v_neg1_ints: list[int]) -> None:
    n, m = 2, 1
    v = [Fraction(x) for x in v_neg1_ints]
    require(check_submodular(v, m, require_nonneg=False), "Unconstrained signed: v is not submodular")
    vals = [v, v]
    allocs = all_allocations(n, m)
    require(all(not is_prop1(vals, a, m) for a in allocs),
            "Unconstrained signed: unexpectedly found a PROP1 allocation")


def verify_theorem7(v0_ints: list[int], v1_ints: list[int], check_exact_mnw: bool = True) -> None:
    n, m = 2, 4
    v0 = [Fraction(x) for x in v0_ints]
    v1 = [Fraction(x) for x in v1_ints]
    require(check_submodular(v0, m, require_nonneg=True), "Theorem 7: v0 not satiating submodular")
    require(check_submodular(v1, m, require_nonneg=True), "Theorem 7: v1 not satiating submodular")
    require(v0[(1 << m) - 1] > 0, "Theorem 7: v0(M) must be > 0")
    require(v0[(1 << m) - 1] < v0[1], "Theorem 7: v0 must be strictly non-monotone")
    vals = [v0, v1]
    allocs = all_allocations(n, m)
    best_key, mnws = find_mnw_allocations(vals, allocs)
    for a in mnws:
        require(is_po(vals, a, allocs), f"Theorem 7: MNW {a} fails PO")
        require(is_mef1(vals, a, m), f"Theorem 7: MNW {a} fails MEF1")
        require(is_prop1(vals, a, m), f"Theorem 7: MNW {a} fails PROP1")
        require(is_prop1_sharp(vals, a, m), f"Theorem 7: MNW {a} fails sharp PROP1")
        require(not is_ef1(vals, a, m), f"Theorem 7: MNW {a} unexpectedly satisfies EF1")
    if check_exact_mnw:
        require(best_key == (2, Fraction(18)), f"Theorem 7: unexpected MNW key {best_key}")
        require(mnws == [(1, 14)], f"Theorem 7: unexpected MNW set {mnws}")
        # Strictly verify top-2 distinct positive Nash products are [18, 12] (no value in (12, 18))
        pos_prods = sorted(
            {vals[0][a[0]] * vals[1][a[1]] for a in allocs if vals[0][a[0]] > 0 and vals[1][a[1]] > 0},
            reverse=True,
        )
        require(pos_prods[:2] == [Fraction(18), Fraction(12)],
                f"Theorem 7: unexpected top-2 positive Nash products {pos_prods[:2]}")
        runner_ups = [a for a in allocs if vals[0][a[0]] > 0 and vals[1][a[1]] > 0 and vals[0][a[0]] * vals[1][a[1]] == 12]
        require(set(runner_ups) == {(3, 12), (5, 10), (9, 6), (6, 9), (10, 5), (12, 3)},
                f"Theorem 7: unexpected product-12 family {runner_ups}")


def verify_theorem8(v0_ints: list[int], v1_ints: list[int], check_exact_mnw: bool = True) -> None:
    """Verify literal two-stage TEAC 2019 Algorithm 1 fails PO on satiating submodular goods (n=2, m=2),
    and verify the Remark 1 monotone Stage-1 tie counterexample (n=2, m=1)."""
    n, m = 2, 2
    v0 = [Fraction(x) for x in v0_ints]
    v1 = [Fraction(x) for x in v1_ints]
    require(check_submodular(v0, m, require_nonneg=True), "Theorem 8: v0 not satiating submodular")
    require(check_submodular(v1, m, require_nonneg=True), "Theorem 8: v1 not satiating submodular")
    vals = [v0, v1]
    allocs = all_allocations(n, m)
    max_card, teac_outputs = find_teac_alg1_allocations(vals, allocs)
    require(len(teac_outputs) > 0, "Theorem 8: no TEAC Algorithm 1 output")
    for _, a_teac, _ in teac_outputs:
        require(not is_po(vals, a_teac, allocs),
                "Theorem 8: TEAC Algorithm 1 output unexpectedly satisfies PO")
    if check_exact_mnw:
        require(max_card == 1 and teac_outputs == [((0,), (3, 0), Fraction(1))],
                f"Theorem 8: unexpected TEAC Algorithm 1 output max_card={max_card}, outputs={teac_outputs}")
    cmnw_key, cmnws = find_mnw_allocations(vals, allocs)
    if check_exact_mnw:
        require(cmnw_key == (1, Fraction(2)) and cmnws == [(1, 2)],
                f"Theorem 8: unexpected complete-allocation MNW output {cmnw_key}, {cmnws}")
    for a_cmnw in cmnws:
        require(is_po(vals, a_cmnw, allocs) and is_mef1(vals, a_cmnw, m) and is_prop1(vals, a_cmnw, m),
                "Theorem 8: complete-allocation MNW fails PO/MEF1/PROP1")

    # Verify Remark 1 monotone Stage-1 tie counterexample: n=2, m=1, v0({0})=1, v1({0})=2
    tie_vals = [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(2)]]
    tie_allocs = all_allocations(2, 1)
    tie_card, tie_teac = find_teac_alg1_allocations(tie_vals, tie_allocs)
    tie_key, tie_cmnws = find_mnw_allocations(tie_vals, tie_allocs)
    require(tie_card == 1 and len(tie_teac) == 2, f"Remark 1 tie: unexpected TEAC outputs {tie_teac}")
    require(tie_key == (1, Fraction(2)) and tie_cmnws == [(0, 1)], f"Remark 1 tie: unexpected MNW {tie_cmnws}")
    require(any(a == (1, 0) and a not in tie_cmnws for _, a, _ in tie_teac),
            "Remark 1 tie: expected Stage-1 choice S={0} to diverge from global MNW")


def verify_theorem9(v0_ints: list[int], v1_ints: list[int], check_exact_mnw: bool = True) -> None:
    """Verify failure of the TEAC 2019 Theorem 3.5 standalone ratio inequality on a strictly positive-NW satiating MNW."""
    n, m = 2, 3
    v0 = [Fraction(x) for x in v0_ints]
    v1 = [Fraction(x) for x in v1_ints]
    require(check_submodular(v0, m, require_nonneg=True), "Theorem 9: v0 not satiating submodular")
    require(check_submodular(v1, m, require_nonneg=True), "Theorem 9: v1 not satiating submodular")
    vals = [v0, v1]
    allocs = all_allocations(n, m)
    best_key, mnws = find_mnw_allocations(vals, allocs)
    if check_exact_mnw:
        require(best_key == (2, Fraction(4)) and mnws == [(1, 6)],
                f"Theorem 9: unexpected MNW {best_key}, {mnws}")
        pos2 = [a for a in allocs if vals[0][a[0]] > 0 and vals[1][a[1]] > 0]
        require(pos2 == [(1, 6)], f"Theorem 9: expected unique strictly positive-NW alloc [(1, 6)], got {pos2}")
    require(best_key[0] == 2 and len(mnws) >= 1, f"Theorem 9: expected strictly positive NW MNW, got {best_key}")
    for a0, a1 in mnws:
        items_a1 = [g for g in range(m) if a1 & (1 << g)]
        d0 = {g: v0[a0 | (1 << g)] - v0[a0] for g in items_a1}
        d1 = {g: v1[a1] - v1[a1 ^ (1 << g)] for g in items_a1}
        sum_d0 = sum(d0.values(), Fraction(0))
        sum_d1 = sum(d1.values(), Fraction(0))
        require(sum_d0 > 0, f"Theorem 9: expected sum_d0 > 0, got {sum_d0}")
        pos_items = [g for g in items_a1 if d0[g] > 0]
        require(len(pos_items) > 0, "Theorem 9: no positive-marginal item in A1")
        min_ratio = min(d1[g] / d0[g] for g in pos_items)
        ratio_sum = sum_d1 / sum_d0
        require(ratio_sum < min_ratio,
                f"Theorem 9: TEAC ratio inequality unexpectedly held ({ratio_sum} >= {min_ratio})")


def check_monotone_submodular_fast(v: list[int], m: int) -> bool:
    """Exhaustive exact check of normalization, non-negativity, single-element monotonicity,
    and pairwise diminishing returns (equivalent to submodularity on finite ground sets)."""
    n_masks = 1 << m
    if len(v) != n_masks or v[0] != 0:
        return False
    for s in range(n_masks):
        vs = v[s]
        if vs < 0:
            return False
        for a in range(m):
            ba = 1 << a
            if s & ba:
                continue
            vsa = v[s | ba]
            if vsa < vs:
                return False
            for b in range(a + 1, m):
                bb = 1 << b
                if s & bb:
                    continue
                if v[s | ba | bb] + vs > vsa + v[s | bb]:
                    return False
    return True


def verify_proposition2_max_cut() -> tuple[int, int]:
    """Independently verify Proposition 2 (Simple Max-Cut reduction) exhaustively across all
    75 labeled simple graphs on d in {1, 2, 3, 4} vertices."""
    graphs_checked = 0
    prop1_po_checked = 0
    for d in (1, 2, 3, 4):
        m = 2 * d + 2
        pairs = [(u, v) for u in range(d) for v in range(u + 1, d)]
        full_mask = (1 << m) - 1
        v_mask = (1 << d) - 1
        # Precompute popcount for all subsets of m goods
        popc = [bin(s).count("1") for s in range(1 << m)]
        for emask in range(1 << len(pairs)):
            edges = [pairs[idx] for idx in range(len(pairs)) if emask & (1 << idx)]
            C = len(edges) + 1
            # Precompute cut_G(U) for all U subseteq V
            cuts = [0] * (1 << d)
            for u_set in range(1 << d):
                c = 0
                for u, w in edges:
                    if ((u_set >> u) & 1) != ((u_set >> w) & 1):
                        c += 1
                cuts[u_set] = c
            max_cut = max(cuts)

            v1 = [C * popc[s] + cuts[s & v_mask] for s in range(1 << m)]
            v2 = [C * popc[s] for s in range(1 << m)]
            # Exhaustively verify normalization, non-negativity, monotonicity, and submodularity on ALL 75 graphs (d=1..4)
            require(check_monotone_submodular_fast(v1, m),
                    f"Prop 2: v1 not monotone submodular at d={d}, emask={emask}")
            require(check_monotone_submodular_fast(v2, m),
                    f"Prop 2: v2 not monotone submodular at d={d}, emask={emask}")

            # Thresholds: both v1(M) and v2(M) equal C*(2d+2), so 2*v_i >= C*(2d+2) iff v_i >= C*(d+1)
            thr = C * (d + 1)
            # Compute PO efficiently via Pareto frontier on (v1(a0), v2(a1)):
            # For fixed |a0| = k, v2(a1) = C*(m-k) is fixed and max v1(a0) is achieved by max_cut when k in [0..m],
            # wait: for exact PO across ALL allocations, bucket by v2(a1) = C*(m-k) (i.e., by k) and check dominance!
            max_v1_by_k = [-1] * (m + 1)
            for s in range(1 << m):
                k = popc[s]
                if v1[s] > max_v1_by_k[k]:
                    max_v1_by_k[k] = v1[s]
            # Allocation s (agent 0 gets s, agent 1 gets full^s) is PO iff no s' has v1[s'] >= v1[s], v2[full^s'] >= v2[full^s] with strict
            # Since v2[full^s'] >= v2[full^s] iff k' <= k, and v1 is strictly increasing in k (since C > |E|),
            # s is PO iff v1[s] == max_v1_by_k[k] (no k' < k can have v1 >= v1[s] because C*(k-1)+|E| < C*k!).
            # Still check directly against all k' <= k so we make zero assumptions!
            for s in range(1 << m):
                k = popc[s]
                # Check PROP1 for agent 0 and agent 1
                p1_0 = (v1[s] >= thr) or any(v1[s | (1 << g)] >= thr for g in range(m) if not (s & (1 << g)))
                if not p1_0:
                    continue
                s1 = full_mask ^ s
                p1_1 = (v2[s1] >= thr) or any(v2[s1 | (1 << g)] >= thr for g in range(m) if not (s1 & (1 << g)))
                if not p1_1:
                    continue
                # Check PO against all sizes k' <= k (same or higher v2)
                po_ok = True
                for kp in range(k + 1):
                    if kp == k and max_v1_by_k[kp] > v1[s]:
                        po_ok = False
                        break
                    if kp < k and max_v1_by_k[kp] >= v1[s]:
                        po_ok = False
                        break
                if po_ok:
                    prop1_po_checked += 1
                    require(d <= k <= d + 2, f"Prop 2: bundle size out of [d, d+2] at d={d}, k={k}")
                    require(cuts[s & v_mask] == max_cut,
                            f"Prop 2: cut {cuts[s & v_mask]} != max_cut {max_cut} at d={d}, emask={emask}")
            graphs_checked += 1

    require(graphs_checked == 75, f"Prop 2: expected 75 labeled graphs, got {graphs_checked}")
    require(prop1_po_checked == 14810, f"Prop 2: expected exactly 14810 PROP1+PO allocations, got {prop1_po_checked}")
    return graphs_checked, prop1_po_checked


def evaluate_lean_witnesses(root: pathlib.Path, lean_work_dir: pathlib.Path | None) -> dict[str, list[Fraction]]:
    """Evaluate all actual Lean `Valuation Rat m` witness functions on every bitmask via `lake env lean --stdin`."""
    lean_script = """import SatiatingFairness.Witnesses
open SatiatingFairness

private def ofMask (m : Nat) (k : Nat) : Bundle m :=
  fun g => ((k >>> g.val) &&& 1) == 1

private def ratStr (q : Rat) : String :=
  if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

private def evalTable (m : Nat) (v : Valuation Rat m) : List String :=
  (List.range (Nat.pow 2 m)).map (fun k => ratStr (v (ofMask m k)))

private def fmtRow (name : String) (xs : List String) : String :=
  s!"ROW:{name}:" ++ String.intercalate "," xs

#eval do
  IO.println (fmtRow "vMC" (evalTable 3 vMC))
  IO.println (fmtRow "vSigned_0" (evalTable 3 (vSigned 0)))
  IO.println (fmtRow "vSigned_1" (evalTable 3 (vSigned 1)))
  IO.println (fmtRow "vNegOne_0" (evalTable 1 (vNegOne 0)))
  IO.println (fmtRow "vNegOne_1" (evalTable 1 (vNegOne 1)))
  IO.println (fmtRow "vEF1Sep_0" (evalTable 4 (vEF1Sep 0)))
  IO.println (fmtRow "vEF1Sep_1" (evalTable 4 (vEF1Sep 1)))
  IO.println (fmtRow "vTEACAlg1_0" (evalTable 2 (vTEACAlg1 0)))
  IO.println (fmtRow "vTEACAlg1_1" (evalTable 2 (vTEACAlg1 1)))
  IO.println (fmtRow "vRatioGap_0" (evalTable 3 (vRatioGap 0)))
  IO.println (fmtRow "vRatioGap_1" (evalTable 3 (vRatioGap 1)))
"""
    env = os.environ.copy()
    if lean_work_dir is not None:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=lean_script,
            cwd=lean_work_dir,
            env=env,
            capture_output=True,
            text=True,
        )
        require(proc.returncode == 0, f"Lean witness evaluation failed: {proc.stdout}\n{proc.stderr}")
        out = proc.stdout
    else:
        with tempfile.TemporaryDirectory(prefix="satiating_eval_lean_") as td:
            work = pathlib.Path(td) / "lean"
            shutil.copytree(root / "lean", work)
            b = subprocess.run(
                ["lake", "--wfail", "build", "SatiatingFairness"],
                cwd=work, env=env, capture_output=True, text=True,
            )
            require(b.returncode == 0, f"Standalone Lean build failed: {b.stdout}\n{b.stderr}")
            proc = subprocess.run(
                ["lake", "env", "lean", "--stdin"],
                input=lean_script,
                cwd=work, env=env, capture_output=True, text=True,
            )
            require(proc.returncode == 0, f"Lean witness evaluation failed: {proc.stdout}\n{proc.stderr}")
            out = proc.stdout

    parsed: dict[str, list[Fraction]] = {}
    for ln in out.splitlines():
        if ln.startswith("ROW:"):
            _, name, vals_s = ln.split(":", 2)
            parsed[name] = [Fraction(tok) for tok in vals_s.split(",") if tok != ""]
    return parsed


def verify_lean_evaluated_witnesses(
    root: pathlib.Path,
    lean_work_dir: pathlib.Path | None,
    v_mc: list[int],
    v_signed: list[int],
    v_neg1: list[int],
    v0_ef1: list[int],
    v1_ef1: list[int],
    v0_teac: list[int],
    v1_teac: list[int],
    v0_ratio: list[int],
    v1_ratio: list[int],
) -> None:
    evaluated = evaluate_lean_witnesses(root, lean_work_dir)
    expected = {
        "vMC": [Fraction(x) for x in v_mc],
        "vSigned_0": [Fraction(x) for x in v_signed],
        "vSigned_1": [Fraction(x) for x in v_signed],
        "vNegOne_0": [Fraction(x) for x in v_neg1],
        "vNegOne_1": [Fraction(x) for x in v_neg1],
        "vEF1Sep_0": [Fraction(x) for x in v0_ef1],
        "vEF1Sep_1": [Fraction(x) for x in v1_ef1],
        "vTEACAlg1_0": [Fraction(x) for x in v0_teac],
        "vTEACAlg1_1": [Fraction(x) for x in v1_teac],
        "vRatioGap_0": [Fraction(x) for x in v0_ratio],
        "vRatioGap_1": [Fraction(x) for x in v1_ratio],
    }
    require(set(evaluated.keys()) == set(expected.keys()),
            f"Evaluated Lean witness key mismatch: got {sorted(evaluated.keys())}")
    for key, exp_vals in expected.items():
        require(evaluated[key] == exp_vals,
                f"Evaluated Lean witness {key} mismatch: got {evaluated[key]} expected {exp_vals}")


def verify_andersen_etal_xos_impossibility() -> None:
    """Reproduce Andersen et al. (AAAI 2026 Table 1 & Theorem 18; arXiv:2508.12453v1 Thm 21)
    and verify that all 126 MNW allocations also fail MEF1."""
    n, m = 3, 7
    size_val = [0, 2, 2, 3, 4, 5, 6, 7]
    v = [Fraction(size_val[bin(s).count("1")]) for s in range(1 << m)]
    for s in range(1 << m):
        f0 = sum(1 for g in range(m) if (s & (1 << g)))
        ft_max = max((2 if (s & (1 << t)) else 0) for t in range(m))
        require(v[s] == Fraction(max(f0, ft_max)), f"XOS formula mismatch at mask {s}")
    require(is_monotone(v, m), "XOS witness must be monotone")
    require(not check_submodular(v, m, require_nonneg=True), "XOS witness should be non-submodular")
    vals = [v, v, v]
    allocs = all_allocations(n, m)
    require(len(allocs) == 3**7, "Unexpected allocation count")
    prop1_allocs = [a for a in allocs if is_prop1(vals, a, m)]
    require(len(prop1_allocs) == 630, f"Expected 630 PROP1 allocations, got {len(prop1_allocs)}")
    prop1_po = [a for a in prop1_allocs if is_po(vals, a, allocs)]
    require(len(prop1_po) == 0, f"Expected 0 PROP1+PO allocations in XOS witness, got {len(prop1_po)}")
    best_key, mnws = find_mnw_allocations(vals, allocs)
    require(best_key == (3, Fraction(20)) and len(mnws) == 126,
            f"Expected 126 MNW allocations with key (3, 20), got {len(mnws)} with {best_key}")
    mef1_on_mnw = [a for a in mnws if is_mef1(vals, a, m)]
    require(len(mef1_on_mnw) == 0, f"Expected 0 MEF1 allocations among 126 XOS MNWs, got {len(mef1_on_mnw)}")


def sample_satiating_submodular(rng: random.Random, m: int, kind: int) -> list[Fraction]:
    """Deterministically generate exact-integer strictly non-monotone satiating submodular valuations."""
    N = 1 << m
    if kind == 0:
        w = [[0] * m for _ in range(m)]
        for i in range(m):
            for j in range(i + 1, m):
                val = rng.randint(0, 6)
                w[i][j] = w[j][i] = val
        w[0][1] = w[1][0] = max(w[0][1], 2)
        v = []
        for s in range(N):
            tot = 0
            for i in range(m):
                if s & (1 << i):
                    for j in range(m):
                        if not (s & (1 << j)):
                            tot += w[i][j]
            v.append(Fraction(tot))
        return v
    elif kind == 1:
        ws = [rng.randint(1, 3) for _ in range(m)]
        W_tot = sum(ws)
        extra_lin = rng.randint(0, 1)
        v = []
        for s in range(N):
            W = sum(ws[g] for g in range(m) if (s & (1 << g)))
            v.append(Fraction(W * (W_tot - W) + extra_lin * W))
        return v
    else:
        d = [[0] * m for _ in range(m)]
        for i in range(m):
            for j in range(m):
                if i != j:
                    d[i][j] = rng.randint(0, 4)
        d[0][m - 1] = max(d[0][m - 1], 3)
        a = [rng.randint(0, 2) for _ in range(m)]
        C = rng.randint(1, max(1, sum(a)))
        v = []
        for s in range(N):
            cut = 0
            for i in range(m):
                if s & (1 << i):
                    for j in range(m):
                        if not (s & (1 << j)):
                            cut += d[i][j]
            cov = min(C, sum(a[g] for g in range(m) if (s & (1 << g))))
            v.append(Fraction(cut + cov))
        return v


def verify_exhaustive_small_instances() -> tuple[int, int, int, int]:
    """Deterministically generate and verify 240 strictly distinct non-monotone satiating submodular profiles."""
    rng = random.Random(20261225)
    configs = [
        (2, 3, 40),
        (2, 4, 50),
        (2, 5, 40),
        (3, 3, 40),
        (3, 4, 40),
        (3, 5, 30),
    ]
    seen_profiles: set[tuple[int, int, tuple[tuple[Fraction, ...], ...]]] = set()
    total_instances = 0
    nonmonotone_instances = 0
    total_mnw_checked = 0
    total_mef1_checked = 0
    zero_agent_cases = 0

    for n, m, target_count in configs:
        allocs = all_allocations(n, m)
        accepted = 0
        attempt = 0
        while accepted < target_count:
            vals = []
            for ag in range(n):
                if accepted % 10 == 0 and ag == n - 1:
                    v = [Fraction(0)] * (1 << m)
                elif accepted % 10 == 5 and ag >= n - 2:
                    # Distinct parameterized satiation stress profile forcing a non-trivial zero-utility agent
                    peak = 2 + (accepted // 10)
                    sat = 1 + (attempt % 2)
                    g0 = accepted % m
                    g1 = (g0 + 1) % m
                    b0, b1 = 1 << g0, 1 << g1
                    v = [
                        Fraction(peak if (s & b0) and not (s & b1) else (sat if (s & b0) and (s & b1) else 0))
                        for s in range(1 << m)
                    ]
                else:
                    v = sample_satiating_submodular(rng, m, (attempt + ag) % 3)
                require(check_submodular(v, m, require_nonneg=True),
                        f"Generated valuation not satiating submodular at ({n},{m},{attempt})")
                vals.append(v)
            attempt += 1
            if not any(not is_monotone(v, m) for v in vals):
                continue
            key = (n, m, tuple(tuple(v) for v in vals))
            if key in seen_profiles:
                continue
            seen_profiles.add(key)
            accepted += 1
            total_instances += 1
            nonmonotone_instances += 1

            best_key, mnws = find_mnw_allocations(vals, allocs)
            if best_key[0] < n:
                zero_agent_cases += 1
            for a in mnws:
                total_mnw_checked += 1
                require(is_po(vals, a, allocs), f"PO failed at ({n},{m},{accepted}) alloc={a}")
                require(is_mef1(vals, a, m), f"MEF1 failed at ({n},{m},{accepted}) alloc={a}")
                require(is_prop1(vals, a, m), f"PROP1 failed at ({n},{m},{accepted}) alloc={a}")
                require(is_prop1_sharp(vals, a, m), f"Sharp PROP1 failed at ({n},{m},{accepted}) alloc={a}")
            for a in allocs:
                if is_mef1(vals, a, m):
                    total_mef1_checked += 1
                    require(is_prop1(vals, a, m), f"MEF1 => PROP1 failed at ({n},{m},{accepted}) alloc={a}")

    require(len(seen_profiles) == 240, f"Expected 240 strictly distinct profiles, got {len(seen_profiles)}")
    require(total_instances == 240 and nonmonotone_instances == 240,
            f"Expected 240/240 non-monotone instances, got {total_instances}/{nonmonotone_instances}")
    require(zero_agent_cases >= 40, f"Expected >=40 zero-agent stress cases, got {zero_agent_cases}")
    require(total_mnw_checked == 482, f"Expected exact regression total 482 MNW allocations, got {total_mnw_checked}")
    require(total_mef1_checked == 7820, f"Expected exact regression total 7820 MEF1 allocations, got {total_mef1_checked}")
    return total_instances, nonmonotone_instances, total_mnw_checked, total_mef1_checked


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("root", nargs="?", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent.parent)
    parser.add_argument("--lean-work-dir", type=pathlib.Path, default=None)
    args = parser.parse_args()
    root = args.root.resolve()

    v_mc = [0, 1, 2, 2, 2, 2, 4, 1]
    v_signed = [0, 2, 2, 4, -3, -1, -1, 1]
    v_neg1 = [0, -1]
    v0_ef1 = [0, 3, 2, 3, 2, 3, 4, 2, 2, 3, 4, 2, 4, 2, 6, 1]
    v1_ef1 = [0, 1, 2, 3, 2, 3, 4, 5, 2, 3, 4, 5, 4, 5, 6, 7]
    v0_teac = [0, 2, 0, 1]
    v1_teac = [0, 0, 0, 0]
    v0_ratio = [0, 2, 3, 5, 0, 0, 1, 1]
    v1_ratio = [0, 0, 4, 4, 0, 0, 2, 2]

    verify_theorem5(v_mc)
    print("PASS [1/9]: Theorem 5 (m=3 monotone closure non-submodularity) verified.")

    verify_theorem6(v_signed)
    verify_unconstrained_signed_no_prop1(v_neg1)
    print("PASS [2/9]: Theorem 6 (n=2, m=3 signed submodular breaks MNW=>PROP1 & MEF1) + Proposition 1 (n=2, m=1) verified.")

    verify_theorem7(v0_ef1, v1_ef1)
    print("PASS [3/9]: Theorem 7 (n=2, m=4 satiating submodular unique MNW satisfies PO+MEF1+PROP1, fails EF1; top-2 prods [18, 12]) verified.")

    verify_theorem8(v0_teac, v1_teac)
    print("PASS [4/9]: Theorem 8 (n=2, m=2 literal two-stage TEAC 2019 Algorithm 1 fails PO; complete-allocation MNW succeeds) + Remark 1 tie verified.")

    verify_theorem9(v0_ratio, v1_ratio)
    print("PASS [5/9]: Theorem 9 (n=2, m=3 TEAC 2019 Thm 3.5 standalone ratio inequality fails on unique strictly positive-NW satiating MNW) verified.")

    g_cnt, p2_cnt = verify_proposition2_max_cut()
    print(f"PASS [6/9]: Proposition 2 (Simple Max-Cut reduction) exhaustively verified across all {g_cnt} labeled graphs on d=1..4 ({p2_cnt} PROP1+PO allocations, 0 failures).")

    verify_lean_evaluated_witnesses(root, args.lean_work_dir, v_mc, v_signed, v_neg1, v0_ef1, v1_ef1, v0_teac, v1_teac, v0_ratio, v1_ratio)
    print("PASS [7/9]: All 11 evaluated Lean 4.36.0 witness valuation functions match Python exact witnesses bit-for-bit.")

    verify_andersen_etal_xos_impossibility()
    print("PASS [8/9]: Andersen et al. (AAAI 2026 Table 1 / Thm 18) monotone XOS impossibility (n=3, m=7: 630 PROP1, 0 PROP1+PO, 0/126 MNW MEF1) verified.")

    tot, nonm, mnw_cnt, mef1_cnt = verify_exhaustive_small_instances()
    print(f"PASS [9/9]: Exhaustive exact-Fraction check on {tot} strictly distinct non-monotone satiating submodular profiles ({mnw_cnt} MNW allocations, {mef1_cnt} MEF1 allocations): 0 failures.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
