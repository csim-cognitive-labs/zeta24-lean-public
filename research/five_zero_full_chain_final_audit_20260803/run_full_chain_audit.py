#!/usr/bin/env python3
"""Tour 10C, Part III — full-chain numerical audit.

Single-process, deterministic, mpmath-based. Reuses the EXACT Lean definitions
(see PREREGISTRATION.md §1) for p, g, aT, phiOf, innovationJ, blockKernelWeight,
scaleBlockPairEnergy, and the canonical block endpoints my(x)/mx(x). No object
here asserts that any synthetic point is a zero of zeta: campaign S seeds are
generic complex numbers used only to exercise the L2/reflection mechanism.

Status: INFORMATIF ET EXPLORATOIRE ; NON NORMATIF ; AUCUNE PREMISE DE PREUVE.
"""
from __future__ import annotations

import argparse
import csv
import json
import time
from bisect import bisect_right
from pathlib import Path

import mpmath as mp

HERE = Path(__file__).resolve().parent
RESULTS_DIR = HERE / "results"
INPUTS_DIR = HERE / "inputs"

# ---------------------------------------------------------------------------
# Stage definitions (PREREGISTRATION.md §4)
# ---------------------------------------------------------------------------
STAGE_X_VALUES = {
    1: [10, 30, 100, 300, 1000, 3000, 10000],
    2: [30000, 100000],
    3: [300000, 1000000],
}
STAGE_DPS = {1: 80, 2: 100, 3: 100}

DELTAS = [mp.mpf("1e-4"), mp.mpf("1e-3"), mp.mpf("1e-2"), mp.mpf("5e-2"), mp.mpf("2e-1")]


# ---------------------------------------------------------------------------
# Prime sieve (single process, cheap; computed once per run and reused)
# ---------------------------------------------------------------------------
def sieve_primes(limit: int) -> list[int]:
    """Simple sieve of Eratosthenes up to `limit` inclusive."""
    is_composite = bytearray(limit + 1)
    primes = []
    for n in range(2, limit + 1):
        if not is_composite[n]:
            primes.append(n)
            if n * n <= limit:
                for k in range(n * n, limit + 1, n):
                    is_composite[k] = 1
    return primes


class PrimeTable:
    """0-indexed prime table: P[0] = 2, matching Lean's `p 0 = 2` (Basic.lean:26)."""

    def __init__(self, limit: int):
        self.limit = limit
        self.P = sieve_primes(limit)

    def p(self, n: int) -> int:
        if n >= len(self.P):
            raise IndexError(
                f"prime index {n} exceeds sieve limit {self.limit} "
                f"(sieved {len(self.P)} primes)"
            )
        return self.P[n]

    def count_le_from_index1(self, y: mp.mpf) -> int:
        """#{ j >= 1 : P[j] <= y }, i.e. my(x)/mx(x) characterisation with
        start index 1 (n < bound <=> p(n+1) <= y)."""
        # bisect_right(P, y) = number of P[i] <= y for i in [0, len(P))
        idx = bisect_right(self.P, float(y))
        return max(0, idx - 1)

    def my_of(self, x: mp.mpf) -> int:
        return self.count_le_from_index1(x / 4)

    def mx_of(self, x: mp.mpf) -> int:
        return self.count_le_from_index1(x)


# ---------------------------------------------------------------------------
# Canonical Lean objects, replicated numerically (PREREGISTRATION.md §1)
# ---------------------------------------------------------------------------
def g_of(pt: PrimeTable, n: int) -> int:
    return pt.p(n + 1) - pt.p(n)


def aT_of(pt: PrimeTable, n: int) -> mp.mpf:
    return mp.mpf(g_of(pt, n)) - mp.log(pt.p(n))


def phiOf(pt: PrimeTable, n: int) -> int:
    return 1 if pt.p(n) % 6 == 5 else 0


def innovationJ(pt: PrimeTable, n: int) -> mp.mpf:
    return aT_of(pt, n) - mp.mpf(phiOf(pt, n + 1) - phiOf(pt, n))


def block_innovation_prefix(pt: PrimeTable, my: int, k: int, cache: dict) -> mp.mpf:
    """P(my, k) = sum_{i=my}^{k-1} innovationJ(i). Cached cumulative sums keyed
    by `my` for efficiency across many k queries at fixed my."""
    if my not in cache:
        cache[my] = {my: mp.mpf(0)}
    row = cache[my]
    if k in row:
        return row[k]
    # extend from the largest known index below k (or from my)
    known = [idx for idx in row if idx <= k]
    start = max(known)
    val = row[start]
    for i in range(start, k):
        val += innovationJ(pt, i)
        row[i + 1] = val
    return row[k]


def block_kernel_weight(x: mp.mpf, pt: PrimeTable, k: int) -> mp.mpf:
    return max(x - mp.mpf(pt.p(k + 1)), mp.mpf(0))


def scale_block_pair_energy(x: mp.mpf, pt: PrimeTable, my: int, mx: int,
                             prefix_cache: dict) -> mp.mpf:
    """E(x, my, mx) via the Abel-expanded positive form (Tour 10B), NOT the
    raw O((mx-my)^2) double sum, for tractability at scale:
      E = w(mx-1) * P(mx)^2 + sum_{k=my}^{mx-2} (w(k)-w(k+1)) * P(k+1)^2
    where w(k) = blockKernelWeight(x, k), P(j) = blockInnovationPrefix(my, j).
    This is the theorem `scaleBlockPairEnergy_eq_positive_prefix_square_sum`
    (Round26M57PositiveAbelExpansion.lean), used here ONLY to make the
    numerical evaluation tractable; the double-sum definition is the ground
    truth and is cross-checked on small blocks in `positive_abel_checks.csv`.
    """
    if mx <= my:
        return mp.mpf(0)
    r = mx - 1
    w_r = block_kernel_weight(x, pt, r)
    p_r1 = block_innovation_prefix(pt, my, r + 1, prefix_cache)
    total = w_r * p_r1 ** 2
    for k in range(my, r):
        wk = block_kernel_weight(x, pt, k)
        wk1 = block_kernel_weight(x, pt, k + 1)
        pk1 = block_innovation_prefix(pt, my, k + 1, prefix_cache)
        total += (wk - wk1) * pk1 ** 2
    return total


def scale_block_pair_energy_raw(x: mp.mpf, pt: PrimeTable, my: int, mx: int) -> mp.mpf:
    """Ground-truth double sum, for cross-checking the Abel-expanded form on
    small blocks only (O((mx-my)^2))."""
    total = mp.mpf(0)
    js = [innovationJ(pt, n) for n in range(my, mx)]
    for i, m in enumerate(range(my, mx)):
        for j, n in enumerate(range(my, mx)):
            w = block_kernel_weight(x, pt, max(m, n))
            total += js[i] * js[j] * w
    return total


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------
def run_base_change_checks(pt: PrimeTable, x_values: list[mp.mpf], tol: mp.mpf) -> list[dict]:
    rows = []
    prefix_cache: dict = {}
    for x in x_values:
        mx = pt.mx_of(x)
        my = pt.my_of(x)
        if mx == 0:
            rows.append({
                "x": str(x), "my": my, "mx": mx, "my_prime": None,
                "regime": "EMPTY_BLOCK", "residual": None, "status": "SKIPPED",
            })
            continue
        r = mx - 1
        x_prime = mp.mpf(pt.p(mx + 1))
        my_prime = pt.count_le_from_index1(x_prime / 4)
        if my_prime == my:
            regime = "my_prime_eq_my"
        elif my_prime == mx:
            regime = "my_prime_eq_mx_CONTRADICTION"
        elif my < my_prime < mx:
            regime = "my_lt_my_prime_lt_mx"
        else:
            regime = f"UNEXPECTED(my={my},my_prime={my_prime},mx={mx})"

        # BASE_CHANGE_RESIDUAL = P_my(mx) - P_my(my') - P_my'(mx)
        p_my_mx = block_innovation_prefix(pt, my, mx, prefix_cache)
        p_my_myp = block_innovation_prefix(pt, my, my_prime, prefix_cache)
        p_myp_mx = block_innovation_prefix(pt, my_prime, mx, prefix_cache)
        residual = p_my_mx - p_my_myp - p_myp_mx
        status = "PASS" if abs(residual) <= tol else "FAIL"
        rows.append({
            "x": str(x), "my": my, "mx": mx, "my_prime": my_prime,
            "x_prime": str(x_prime), "regime": regime,
            "residual": mp.nstr(residual, 10), "status": status,
        })
    return rows


def run_two_block_coercivity_checks(pt: PrimeTable, x_values: list[mp.mpf],
                                     max_block: int) -> list[dict]:
    rows = []
    prefix_cache: dict = {}
    for x in x_values:
        mx = pt.mx_of(x)
        my = pt.my_of(x)
        if mx <= my or mx == 0:
            continue
        r = mx - 1
        if r - my > max_block:
            # too large a block for the O(block) energy eval within budget;
            # still tractable via the Abel form (O(block)), so just proceed.
            pass
        x_prime = mp.mpf(pt.p(mx + 1))
        my_prime = pt.count_le_from_index1(x_prime / 4)

        p_mx = block_innovation_prefix(pt, my, mx, prefix_cache)
        e = scale_block_pair_energy(x, pt, my, mx, prefix_cache)
        e_prime = scale_block_pair_energy(x_prime, pt, my_prime, mx + 1, prefix_cache)
        denom = 2 * e + 2 * e_prime
        if denom == 0:
            ratio = mp.mpf(0) if p_mx == 0 else mp.inf
        else:
            ratio = (p_mx ** 2) / denom
        status = "PASS" if ratio <= 1 + mp.mpf("1e-15") else "FAIL"
        rows.append({
            "x": str(x), "my": my, "mx": mx, "my_prime": my_prime,
            "P_mx_sq": mp.nstr(p_mx ** 2, 10),
            "E": mp.nstr(e, 10), "E_prime": mp.nstr(e_prime, 10),
            "ratio": mp.nstr(ratio, 10), "status": status,
        })
    return rows


def run_positive_abel_checks(pt: PrimeTable, x_values: list[mp.mpf], tol: mp.mpf) -> list[dict]:
    rows = []
    prefix_cache: dict = {}
    for x in x_values:
        mx = pt.mx_of(x)
        my = pt.my_of(x)
        if mx <= my or mx == 0:
            continue
        r = mx - 1
        w_mx = block_kernel_weight(x, pt, mx)
        w_r = block_kernel_weight(x, pt, r)
        terminal_exact = x - mp.mpf(pt.p(mx))
        terminal_residual = w_r - terminal_exact
        # cross-check Abel-expanded energy against the raw double sum on a
        # bounded block size (tractability guard)
        if r - my <= 400:
            e_abel = scale_block_pair_energy(x, pt, my, mx, prefix_cache)
            e_raw = scale_block_pair_energy_raw(x, pt, my, mx)
            abel_vs_raw_residual = e_abel - e_raw
        else:
            abel_vs_raw_residual = None
        status_tail = "PASS" if abs(w_mx) <= tol else "FAIL"
        status_term = "PASS" if abs(terminal_residual) <= tol else "FAIL"
        status_cross = (
            "NOT_TESTED" if abel_vs_raw_residual is None
            else ("PASS" if abs(abel_vs_raw_residual) <= tol else "FAIL")
        )
        rows.append({
            "x": str(x), "my": my, "mx": mx,
            "w_mx": mp.nstr(w_mx, 10), "w_mx_status": status_tail,
            "terminal_coeff_residual": mp.nstr(terminal_residual, 10),
            "terminal_coeff_status": status_term,
            "abel_vs_raw_residual": (
                "NOT_TESTED" if abel_vs_raw_residual is None
                else mp.nstr(abel_vs_raw_residual, 10)
            ),
            "abel_vs_raw_status": status_cross,
        })
    return rows


def run_synthetic_scale_growth(deltas: list[mp.mpf], scales: list[int]) -> list[dict]:
    rows = []
    for delta in deltas:
        values = [mp.mpf(4) ** (scale * delta) for scale in scales]
        env_min = min(values)
        env_max = max(values)
        all_above_one = all(v > 1 for v in values)
        neg_values = [mp.mpf(4) ** (-scale * delta) for scale in scales]
        all_below_one = all(v < 1 for v in neg_values)
        rows.append({
            "delta": mp.nstr(delta, 10),
            "scales_tested": ";".join(str(s) for s in scales),
            "envelope_min_pos": mp.nstr(env_min, 10),
            "envelope_max_pos": mp.nstr(env_max, 10),
            "all_scales_gt_one": all_above_one,
            "all_scales_neg_lt_one": all_below_one,
            "status": "PASS" if (all_above_one and all_below_one) else "FAIL",
        })
    return rows


def run_zero_verification(dps: int) -> tuple[list[dict], list[complex]]:
    rows = []
    gammas = []
    for i in range(1, 6):
        rho = mp.zetazero(i)
        val = mp.zeta(rho)
        gammas.append(rho.imag)
        rows.append({
            "index": i, "re": mp.nstr(rho.real, dps // 2),
            "im": mp.nstr(rho.imag, dps // 2),
            "abs_zeta_rho": mp.nstr(abs(val), 10),
            "status": "PASS" if abs(val) < mp.mpf(10) ** (-(dps - 20)) else "FAIL",
        })
    return rows, gammas


def run_constellation_gaps(gammas: list[mp.mpf], deltas: list[mp.mpf]) -> dict:
    """Real campaign gaps (positive representatives, strictly increasing
    heights), synthetic full-orbit campaign (with reflected partners -> height
    collisions), and the BROKEN_SYMMETRY_CONTROL (no reflected partners).

    Seeds are paired 1-1: seed_j = (1/2 + delta_j) + i*gamma_j, j = 1..5
    (mandate: "reuse the SAME five heights gamma_j" with "delta = [...]",
    i.e. delta_j indexed the same as gamma_j, not a cross-product)."""
    real_heights = sorted(gammas)
    real_gaps = [real_heights[i + 1] - real_heights[i] for i in range(len(real_heights) - 1)]

    n = min(len(gammas), len(deltas))
    # full orbit: 5 seeds -> 10 positive-height representatives
    # (1/2+delta_j)+i*gamma_j and (1/2-delta_j)+i*gamma_j, SAME height gamma_j.
    synthetic_heights = []
    for j in range(n):
        synthetic_heights.append(gammas[j])
        synthetic_heights.append(gammas[j])  # reflected partner, same height
    synthetic_heights_sorted = sorted(synthetic_heights)
    synthetic_gaps = [
        synthetic_heights_sorted[i + 1] - synthetic_heights_sorted[i]
        for i in range(len(synthetic_heights_sorted) - 1)
    ]
    synthetic_zero_gaps = sum(1 for g in synthetic_gaps if g == 0)

    # broken symmetry control: seeds only, NO reflected partner -> exactly the
    # n real heights, each appearing once.
    broken_heights = sorted(gammas[:n])
    broken_gaps = [broken_heights[i + 1] - broken_heights[i] for i in range(len(broken_heights) - 1)]
    broken_zero_gaps = sum(1 for g in broken_gaps if g == 0)

    return {
        "real_gaps": [mp.nstr(g, 15) for g in real_gaps],
        "real_all_positive": all(g > 0 for g in real_gaps),
        "synthetic_full_orbit_gaps_count": len(synthetic_gaps),
        "synthetic_full_orbit_zero_gaps": synthetic_zero_gaps,
        "broken_symmetry_control_zero_gaps": broken_zero_gaps,
    }


# ---------------------------------------------------------------------------
# CSV writers (deterministic: fixed column order, sorted rows where relevant)
# ---------------------------------------------------------------------------
def write_csv(path: Path, rows: list[dict], fieldnames: list[str]) -> None:
    with path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=fieldnames)
        writer.writeheader()
        for row in rows:
            writer.writerow(row)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--stage", type=int, default=1, choices=[1, 2, 3])
    parser.add_argument("--sieve-margin-factor", type=float, default=1.2)
    args = parser.parse_args()

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    INPUTS_DIR.mkdir(parents=True, exist_ok=True)

    stages_to_run = [s for s in (1, 2, 3) if s <= args.stage]
    x_values_all: list[int] = []
    for s in stages_to_run:
        x_values_all.extend(STAGE_X_VALUES[s])
    dps = STAGE_DPS[args.stage]
    mp.mp.dps = dps
    tol = mp.mpf(10) ** (-(dps - 20))

    max_x = max(x_values_all)
    sieve_limit = int(max_x * args.sieve_margin_factor) + 100
    t0 = time.time()
    pt = PrimeTable(sieve_limit)
    t_sieve = time.time() - t0

    x_values = [mp.mpf(x) for x in x_values_all]

    timings = {"sieve_seconds": t_sieve, "sieve_limit": sieve_limit,
               "num_primes_sieved": len(pt.P)}

    t0 = time.time()
    base_change_rows = run_base_change_checks(pt, x_values, tol)
    timings["base_change_seconds"] = time.time() - t0
    write_csv(RESULTS_DIR / "base_change_checks.csv", base_change_rows,
              ["x", "my", "mx", "my_prime", "x_prime", "regime", "residual", "status"])

    t0 = time.time()
    two_block_rows = run_two_block_coercivity_checks(pt, x_values, max_block=2000)
    timings["two_block_seconds"] = time.time() - t0
    write_csv(RESULTS_DIR / "two_block_coercivity_checks.csv", two_block_rows,
              ["x", "my", "mx", "my_prime", "P_mx_sq", "E", "E_prime", "ratio", "status"])

    t0 = time.time()
    abel_rows = run_positive_abel_checks(pt, x_values, tol)
    timings["abel_seconds"] = time.time() - t0
    write_csv(RESULTS_DIR / "positive_abel_checks.csv", abel_rows,
              ["x", "my", "mx", "w_mx", "w_mx_status", "terminal_coeff_residual",
               "terminal_coeff_status", "abel_vs_raw_residual", "abel_vs_raw_status"])

    scales = list(range(1, 21))
    growth_rows = run_synthetic_scale_growth(DELTAS, scales)
    write_csv(RESULTS_DIR / "synthetic_scale_growth.csv", growth_rows,
              ["delta", "scales_tested", "envelope_min_pos", "envelope_max_pos",
               "all_scales_gt_one", "all_scales_neg_lt_one", "status"])

    t0 = time.time()
    zero_rows, gammas = run_zero_verification(dps)
    timings["zetazero_seconds"] = time.time() - t0
    write_csv(RESULTS_DIR / "zero_verification.csv", zero_rows,
              ["index", "re", "im", "abs_zeta_rho", "status"])

    constellation = run_constellation_gaps(gammas, DELTAS)
    with (RESULTS_DIR / "constellation_gaps.csv").open("w", newline="", encoding="utf-8") as fh:
        writer = csv.writer(fh)
        writer.writerow(["metric", "value"])
        for k, v in constellation.items():
            writer.writerow([k, v])

    # crosswalk (fixed content: derived from the compiled Lean theorem names
    # and the numeric statuses computed above; no invented numbers)
    def worst_status(rows, key):
        if not rows:
            return "NOT_TESTED"
        statuses = {r[key] for r in rows}
        if "FAIL" in statuses:
            return "FAIL"
        if all(s == "NOT_TESTED" for s in statuses):
            return "NOT_TESTED"
        return "PASS"

    crosswalk_rows = [
        {
            "STEP": "L1", "OBJECT": "blockInnovationPrefix_base_change",
            "REAL_FIVE_ZERO_RESULT": "N/A (arithmetic identity, independent of zero set)",
            "SYNTHETIC_OFFLINE_RESULT": "N/A",
            "LEAN_THEOREM": "RhGap.blockInnovationPrefix_base_change",
            "FORMAL_STATUS": "PROVED",
            "NUMERICAL_STATUS": worst_status(base_change_rows, "status"),
            "TOLERANCE": mp.nstr(tol, 3),
            "CIRCULARITY_RISK": "none",
            "REMAINING_HYPOTHESIS": "none",
            "NEXT_ACTION": "none",
        },
        {
            "STEP": "L2", "OBJECT": "canonical_extension_left_endpoint_le",
            "REAL_FIVE_ZERO_RESULT": "N/A (block-index geometry, independent of zero set)",
            "SYNTHETIC_OFFLINE_RESULT": "N/A",
            "LEAN_THEOREM": "RhGap.canonical_extension_left_endpoint_le",
            "FORMAL_STATUS": "PROVED",
            "NUMERICAL_STATUS": (
                "FAIL" if any(r["regime"].endswith("CONTRADICTION") for r in base_change_rows)
                else "PASS"
            ),
            "TOLERANCE": "exact (integer comparison my' <= r)",
            "CIRCULARITY_RISK": "none",
            "REMAINING_HYPOTHESIS": "none",
            "NEXT_ACTION": "none",
        },
        {
            "STEP": "L3/L4", "OBJECT": "terminal_prefix_two_block_coercivity",
            "REAL_FIVE_ZERO_RESULT": "N/A (block energy identity, independent of zero set)",
            "SYNTHETIC_OFFLINE_RESULT": "N/A",
            "LEAN_THEOREM": "RhGap.canonical_terminal_prefix_two_block_coercivity",
            "FORMAL_STATUS": "PROVED",
            "NUMERICAL_STATUS": worst_status(two_block_rows, "status"),
            "TOLERANCE": "ratio <= 1 + 1e-15",
            "CIRCULARITY_RISK": "none",
            "REMAINING_HYPOTHESIS": (
                "quantitative bridge from P(mx)^2 bound to "
                "Subexponential thetaScaleFourMellinEnergy — NOT constructed"
            ),
            "NEXT_ACTION": (
                "bound scaleBlockPairEnergy itself (not via P(k) prefixes) on the "
                "canonical block, per CLAUDE.md OBLIGATION ULTERIEURE"
            ),
        },
        {
            "STEP": "Tour10B", "OBJECT": "canonical_block_weak_tail_weight_eq_zero / "
            "canonical_block_exact_terminal_coefficient",
            "REAL_FIVE_ZERO_RESULT": "N/A",
            "SYNTHETIC_OFFLINE_RESULT": "N/A",
            "LEAN_THEOREM": "RhGap.canonical_block_weak_tail_weight_eq_zero, "
            "RhGap.canonical_block_exact_terminal_coefficient",
            "FORMAL_STATUS": "PROVED",
            "NUMERICAL_STATUS": worst_status(
                [{"status": r["w_mx_status"]} for r in abel_rows], "status"
            ) if abel_rows else "NOT_TESTED",
            "TOLERANCE": mp.nstr(tol, 3),
            "CIRCULARITY_RISK": "none",
            "REMAINING_HYPOTHESIS": "none",
            "NEXT_ACTION": "none",
        },
        {
            "STEP": "PartII-A", "OBJECT": "offline scale factor 4^(beta-1/2)",
            "REAL_FIVE_ZERO_RESULT": "N/A (generic mechanism, not evaluated at real zeros)",
            "SYNTHETIC_OFFLINE_RESULT": worst_status(growth_rows, "status"),
            "LEAN_THEOREM": "RhGap.offline_above_scale_factor_gt_one, "
            "RhGap.offline_below_scale_factor_lt_one",
            "FORMAL_STATUS": "PROVED",
            "NUMERICAL_STATUS": worst_status(growth_rows, "status"),
            "TOLERANCE": "exact (rpow strict inequality)",
            "CIRCULARITY_RISK": "none",
            "REMAINING_HYPOTHESIS": "none (generic mechanism only)",
            "NEXT_ACTION": "none",
        },
        {
            "STEP": "PartII-B", "OBJECT": "reflect_conj_eq_self_iff (height collision mechanism)",
            "REAL_FIVE_ZERO_RESULT": "gaps all > 0 (see constellation_gaps.csv)",
            "SYNTHETIC_OFFLINE_RESULT": (
                f"{constellation['synthetic_full_orbit_zero_gaps']} height collisions "
                f"(full orbit) vs {constellation['broken_symmetry_control_zero_gaps']} "
                "(broken-symmetry control)"
            ),
            "LEAN_THEOREM": "RhGap.reflect_conj_eq_self_iff",
            "FORMAL_STATUS": "PROVED",
            "NUMERICAL_STATUS": (
                "PASS" if constellation["synthetic_full_orbit_zero_gaps"] >= 5
                and constellation["broken_symmetry_control_zero_gaps"] == 0
                and constellation["real_all_positive"]
                else "FAIL"
            ),
            "TOLERANCE": "exact (identical mpf heights)",
            "CIRCULARITY_RISK": (
                "constellation_gaps_pos_iff_critical_line is an RH-equivalence; "
                "NEVER used here as premise or bridge target"
            ),
            "REMAINING_HYPOTHESIS": "generic mechanism only, no zeta-zero claim",
            "NEXT_ACTION": "none",
        },
    ]
    write_csv(RESULTS_DIR / "full_proof_crosswalk.csv", crosswalk_rows,
              ["STEP", "OBJECT", "REAL_FIVE_ZERO_RESULT", "SYNTHETIC_OFFLINE_RESULT",
               "LEAN_THEOREM", "FORMAL_STATUS", "NUMERICAL_STATUS", "TOLERANCE",
               "CIRCULARITY_RISK", "REMAINING_HYPOTHESIS", "NEXT_ACTION"])

    summary = {
        "stage": args.stage,
        "dps": dps,
        "tolerance": mp.nstr(tol, 5),
        "x_values_tested": [str(x) for x in x_values],
        "timings": timings,
        "base_change_max_abs_residual": mp.nstr(
            max((abs(mp.mpf(r["residual"])) for r in base_change_rows if r["residual"]),
                default=mp.mpf(0)), 5),
        "two_block_max_ratio": mp.nstr(
            max((mp.mpf(r["ratio"]) for r in two_block_rows), default=mp.mpf(0)), 5),
        "synthetic_full_orbit_zero_gaps": constellation["synthetic_full_orbit_zero_gaps"],
        "broken_symmetry_control_zero_gaps": constellation["broken_symmetry_control_zero_gaps"],
    }
    with (RESULTS_DIR / "summary.json").open("w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)

    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
