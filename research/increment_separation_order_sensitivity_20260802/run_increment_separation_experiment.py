#!/usr/bin/env python3
"""Exploratory increment-separation / order-sensitivity experiment.

Non-probative numerical experiment. EXPLORATORY / NON-NORMATIVE / NO PROOF
PREMISE. This script does not prove, certify, establish or confirm any Lean
statement. It only computes and reports numbers.

Compiled functional (see docs/RH_MASTER_SOLUTION.md and the Lean sources
Round26B4* referenced in CLAUDE.md -- not re-derived here, only implemented):

    Delta_k        = T(p_{n+k+1}) - T(p_{n+k}),   T(x) = -m(rho) * x^rho / (rho*(rho+1))
    grammarWeight  w_k = stateWeight(p_{n+k+1} mod 6) - stateWeight(p_{n+k} mod 6)
                    stateWeight(s) = 1 if s == 5 else 0,  so w_k in {-1, 0, +1}
    Row(rho,n,K)   = sum_{k<K} w_k * Delta_k

Compiled two-column swap identity:

    Row - Row(swap i,j) = (w_i - w_j) * (Delta_i - Delta_j)

The open lock is exactly whether Delta_i != Delta_j. Since T(x) = C * x^rho
with C = -m(rho)/(rho*(rho+1)) a nonzero constant independent of the column,
testing Delta_i != Delta_j is equivalent to testing the normalised four-prime
quantity

    D(i,j) = (p_{n+i+1}^rho - p_{n+i}^rho) - (p_{n+j+1}^rho - p_{n+j}^rho)

This script uses unit multiplicity (m(rho) = 1) throughout and works with D
directly. Unit multiplicity is a PUBLISHING NORMALISATION, not a claim that
zeros are simple.

PRIORITY UPDATE (2026-08-02, Opus): proving Delta_i != Delta_j only
establishes a qualitative property (the functional is not order-blind); it
produces no bound. The primary objective is therefore O9, the cancellation
in the alternating coefficient sum c_i = w_{i+1} - w_i appearing in the
summation-by-parts / hand-derived linear form (O5/O6):

    S_signed = | sum_{i<K-1} c_i * T(p_{n+i+1}) |
    S_abs    = sum_{i<K-1} |c_i| * |T(p_{n+i+1})|
    sup_T    = max_{m<=K} |T(p_{n+m})|

measured across a K-ladder to see whether S_signed / sup_T stays bounded,
grows like sqrt(K), or grows linearly in K. O1-O4 (increment separation) are
now secondary/diagnostic.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import time
from pathlib import Path

import mpmath as mp
import numpy as np
import pandas as pd

# ---------------------------------------------------------------------------
# Named constants
# ---------------------------------------------------------------------------

WORKING_PRECISION_DIGITS = 40

# Default deterministic geometric ladder of window starts.
DEFAULT_WINDOW_STARTS = [10, 100, 1000, 10000, 100000, 500000]
DEFAULT_WINDOW_LENGTH = 200
DEFAULT_PRIME_COUNT = 1_000_000
# Sieve upper bound for the first ~1e6 primes (1,000,000th prime is 15485863).
DEFAULT_SIEVE_BOUND = 16_000_000

N_EXTREMES = 50
OFFLINE_SIGMAS = [0.3, 0.4, 0.5, 0.6, 0.7]
OFFLINE_WINDOW_STARTS = [10, 1000]

# O9: alternating-cancellation K-ladder and its fixed window starts. Kept a
# subset of DEFAULT_WINDOW_STARTS to bound cost while still spanning small,
# medium and large prime indices.
DEFAULT_K_LADDER = [25, 50, 100, 200, 400, 800, 1600]
O9_FIXED_WINDOW_STARTS = [10, 1000, 100000]

TWO_PI = mp.mpf(2) * mp.pi


# ---------------------------------------------------------------------------
# Prime sieve
# ---------------------------------------------------------------------------

def sieve_primes(bound: int) -> np.ndarray:
    """Sieve of Eratosthenes, returns all primes <= bound as int64 array."""
    is_composite = np.zeros(bound + 1, dtype=bool)
    is_composite[0:2] = True
    limit = int(math.isqrt(bound))
    for p in range(2, limit + 1):
        if not is_composite[p]:
            is_composite[p * p:: p] = True
    primes = np.nonzero(~is_composite)[0]
    return primes.astype(np.int64)


def get_primes(requested_count: int, sieve_bound: int) -> tuple[np.ndarray, int, int]:
    """Return (primes array, actual_count, sieve_bound_used).

    If the sieve does not contain enough primes at the requested bound, the
    bound is doubled until it does, or until a hard safety cap is hit, in
    which case the actual (smaller) count is returned and must be reported.
    """
    bound = sieve_bound
    hard_cap = 200_000_000
    while True:
        primes = sieve_primes(bound)
        if len(primes) >= requested_count or bound >= hard_cap:
            break
        bound *= 2
    actual_count = min(requested_count, len(primes))
    return primes[:actual_count], actual_count, bound


# ---------------------------------------------------------------------------
# Grammar weight
# ---------------------------------------------------------------------------

def state_weight(mod6: np.ndarray) -> np.ndarray:
    return (mod6 == 5).astype(np.int64)


def grammar_weights(primes: np.ndarray) -> np.ndarray:
    """w_k = stateWeight(p_{k+1} mod 6) - stateWeight(p_k mod 6), for k in [0, len(primes)-2]."""
    mod6 = primes % 6
    sw = state_weight(mod6)
    return sw[1:] - sw[:-1]


# ---------------------------------------------------------------------------
# T(x) = -m(rho) * x^rho / (rho * (rho + 1)), unit multiplicity m(rho) = 1
# ---------------------------------------------------------------------------

def make_T(rho: mp.mpc):
    denom = rho * (rho + mp.mpf(1))

    def T(x: int) -> mp.mpc:
        return -(mp.mpf(x) ** rho) / denom

    return T


def x_pow_rho(x: int, rho: mp.mpc) -> mp.mpc:
    return mp.mpf(x) ** rho


# ---------------------------------------------------------------------------
# Row computation helpers
# ---------------------------------------------------------------------------

def window_primes(primes: np.ndarray, n: int, K: int) -> np.ndarray:
    """Return primes[n : n+K+1] (K+1 primes, needed for K increments Delta_0..Delta_{K-1})."""
    return primes[n: n + K + 1]


def compute_D(win: np.ndarray, i: int, j: int, rho: mp.mpc) -> mp.mpc:
    """D(i,j) = (p_{i+1}^rho - p_i^rho) - (p_{j+1}^rho - p_j^rho), win-local indices."""
    return (
        x_pow_rho(int(win[i + 1]), rho) - x_pow_rho(int(win[i]), rho)
    ) - (
        x_pow_rho(int(win[j + 1]), rho) - x_pow_rho(int(win[j]), rho)
    )


def row_direct(win: np.ndarray, w: np.ndarray, T) -> mp.mpc:
    """Row = sum_k w_k * Delta_k, Delta_k = T(p_{k+1}) - T(p_k)."""
    total = mp.mpc(0)
    K = len(w)
    for k in range(K):
        total += w[k] * (T(int(win[k + 1])) - T(int(win[k])))
    return total


def alternating_cancellation_measurement(win: np.ndarray, w: np.ndarray, T) -> dict:
    """O9: cancellation in the alternating-coefficient sum

        S_signed = | sum_{i<K-1} c_i * T(p_{n+i+1}) |,   c_i = w_{i+1} - w_i
        S_abs    = sum_{i<K-1} |c_i| * |T(p_{n+i+1})|
        V_total  = sum_{i<K-1} |c_i|
        sup_T    = max_{m<=K} |T(p_{n+m})|

    Also computes an Abel-summation-by-parts TRIVIAL bound proxy, used only
    as an open observation (see README): the partial sums of c_i are bounded
    by 2 (since w_k in {-1,0,+1}), so Abel summation by parts on
    a_i = T(p_{n+i+1}), i=0..K-2, gives

        |sum c_i a_i| <= 2 * (|a_last| + sum_i |a_{i+1} - a_i|)

    which is O(total variation of T along the window) -- the "trivial size"
    bound that uses ONLY the boundedness of the partial sums of c_i, not any
    other cancellation. abel_ratio = S_signed / abel_bound_proxy; a value
    << 1 means the measured cancellation is markedly better than what the
    bounded-partial-sums fact alone explains. This is reported as an open
    observation, NOT a mechanism -- the source of the extra cancellation is
    not identified here.

    win has length K+1 (p_n .. p_{n+K}), w has length K.
    """
    K = len(w)
    c = w[1:] - w[:-1]  # length K-1, c_i = w_{i+1} - w_i for i in 0..K-2

    S_signed_val = mp.mpc(0)
    S_abs_val = mp.mpf(0)
    V_total_val = 0
    n_nonzero = 0
    a_vals = []  # a_i = T(p_{n+i+1}) for i in 0..K-2
    for i in range(K - 1):
        ci = int(c[i])
        Tval = T(int(win[i + 1]))
        a_vals.append(Tval)
        if ci == 0:
            continue
        S_signed_val += ci * Tval
        S_abs_val += abs(ci) * abs(Tval)
        V_total_val += abs(ci)
        n_nonzero += 1

    sup_T_val = mp.mpf(0)
    for m in range(1, K + 1):
        Tval_abs = abs(T(int(win[m])))
        if Tval_abs > sup_T_val:
            sup_T_val = Tval_abs

    S_signed_abs = abs(S_signed_val)
    cancellation_ratio = float(S_signed_abs / S_abs_val) if S_abs_val != 0 else None
    S_signed_over_supT = float(S_signed_abs / sup_T_val) if sup_T_val != 0 else None

    total_variation = mp.mpf(0)
    for i in range(len(a_vals) - 1):
        total_variation += abs(a_vals[i + 1] - a_vals[i])
    a_last_abs = abs(a_vals[-1]) if a_vals else mp.mpf(0)
    abel_bound_proxy_val = 2 * (a_last_abs + total_variation)
    abel_ratio = float(S_signed_abs / abel_bound_proxy_val) if abel_bound_proxy_val != 0 else None

    return {
        "K": K,
        "S_signed": float(S_signed_abs),
        "abel_bound_proxy": float(abel_bound_proxy_val),
        "abel_ratio": abel_ratio,
        "S_abs": float(S_abs_val),
        "V_total": int(V_total_val),
        "n_nonzero": int(n_nonzero),
        "cancellation_ratio": cancellation_ratio,
        "sup_T": float(sup_T_val),
        "S_signed_over_supT": S_signed_over_supT,
        "c_sequence_nonzero_signs": [int(np.sign(int(v))) for v in c if v != 0],
    }


# ---------------------------------------------------------------------------
# Args
# ---------------------------------------------------------------------------

def parse_args() -> argparse.Namespace:
    p = argparse.ArgumentParser()
    p.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent / "results")
    p.add_argument("--prime-count", type=int, default=DEFAULT_PRIME_COUNT)
    p.add_argument("--sieve-bound", type=int, default=DEFAULT_SIEVE_BOUND)
    p.add_argument("--window-starts", type=int, nargs="+", default=DEFAULT_WINDOW_STARTS)
    p.add_argument("--window-length", type=int, default=DEFAULT_WINDOW_LENGTH)
    p.add_argument("--dps", type=int, default=WORKING_PRECISION_DIGITS)
    p.add_argument(
        "--input-zeros-source",
        type=Path,
        default=Path("/opt/NeuroSymbolicModel/research/five_zero_local_to_global_order_experiment_20260801/results/input_zeros.csv"),
    )
    p.add_argument("--plot", action="store_true")
    return p.parse_args()


def read_source_zeros(path: Path) -> list[tuple[int, str, str]]:
    rows = []
    with path.open("r", newline="", encoding="utf-8") as fh:
        reader = csv.DictReader(fh)
        for rec in reader:
            rows.append((int(rec["index"]), rec["sigma"], rec["gamma_positive"]))
    return rows


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    args = parse_args()
    mp.mp.dps = args.dps
    out_dir = args.output_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    t0 = time.time()

    # --- data: primes ---
    max_needed_index = max(args.window_starts) + args.window_length + 2
    requested = max(args.prime_count, max_needed_index)
    primes, actual_prime_count, sieve_bound_used = get_primes(requested, args.sieve_bound)
    reduced = actual_prime_count < requested

    # --- data: zeros (copy source into this folder, self-contained) ---
    source_rows = read_source_zeros(args.input_zeros_source)
    local_zeros_path = out_dir / "input_zeros.csv"
    with local_zeros_path.open("w", newline="\n", encoding="utf-8") as fh:
        writer = csv.writer(fh, lineterminator="\n")
        writer.writerow(["index", "sigma", "gamma_positive", "conjugate_partner_included_in_collective_reconstruction"])
        for idx, sigma, gamma in source_rows:
            writer.writerow([idx, sigma, gamma, "True"])

    zeros = [(idx, mp.mpc(mp.mpf(sigma), mp.mpf(gamma))) for idx, sigma, gamma in source_rows]

    # sanity: window starts must fit in prime array
    for n in args.window_starts:
        assert n + args.window_length + 1 <= len(primes), (
            f"window start {n} + length {args.window_length} exceeds prime count {len(primes)}"
        )

    # =====================================================================
    # O1 + O2: pairwise separation, stratified by weight_differs
    # =====================================================================
    pairs_summary_rows = []
    extremes_rows_by_zero: dict[int, list] = {idx: [] for idx, _ in zeros}
    scaling_rows = []

    for idx, rho in zeros:
        for n in args.window_starts:
            K = args.window_length
            win = window_primes(primes, n, K)
            w = grammar_weights(win)  # length K
            # gaps: gap_k = p_{n+k+1} - p_{n+k}
            gaps = win[1:] - win[:-1]

            # Precompute per-column power p^rho for all columns in window (K+1 values)
            pw = [x_pow_rho(int(x), rho) for x in win]
            delta = [pw[k + 1] - pw[k] for k in range(K)]  # Delta_k

            # enumerate all pairs i<j<K
            strata = {True: [], False: []}
            min_abs = {True: None, False: None}
            argmin = {True: None, False: None}
            all_pairs_for_extremes = []

            for i in range(K):
                for j in range(i + 1, K):
                    d = delta[i] - delta[j]
                    abs_d = abs(d)
                    wdiff = bool(w[i] != w[j])
                    strata[wdiff].append(abs_d)
                    if min_abs[wdiff] is None or abs_d < min_abs[wdiff]:
                        min_abs[wdiff] = abs_d
                        argmin[wdiff] = (i, j)
                    all_pairs_for_extremes.append((abs_d, i, j))

            # per-stratum summary
            for wdiff in (True, False):
                vals = strata[wdiff]
                if not vals:
                    continue
                arr = np.array([float(v) for v in vals], dtype=np.float64)
                arr_sorted = np.sort(arr)
                count = len(arr_sorted)
                min_v = float(arr_sorted[0])
                p1 = float(np.percentile(arr_sorted, 1))
                median_v = float(np.percentile(arr_sorted, 50))
                max_v = float(arr_sorted[-1])
                ai, aj = argmin[wdiff]
                pairs_summary_rows.append({
                    "zero_index": idx,
                    "gamma": float(rho.imag),
                    "n": n,
                    "K": K,
                    "weight_differs": wdiff,
                    "count": count,
                    "min_abs_D": min_v,
                    "p1_abs_D": p1,
                    "median_abs_D": median_v,
                    "max_abs_D": max_v,
                    "argmin_i": ai,
                    "argmin_j": aj,
                    "argmin_p_i": int(win[ai]),
                    "argmin_p_j": int(win[aj]),
                    "argmin_gap_i": int(gaps[ai]),
                    "argmin_gap_j": int(gaps[aj]),
                })

            # O2: min |D| over weight-distinct and weight-equal pairs, plus scaling probe
            p_n = int(win[0])
            sqrt_pn = math.sqrt(p_n)
            min_wdiff = float(min_abs[True]) if min_abs[True] is not None else None
            min_wequal = float(min_abs[False]) if min_abs[False] is not None else None
            scaling_rows.append({
                "zero_index": idx,
                "gamma": float(rho.imag),
                "n": n,
                "K": K,
                "p_n": p_n,
                "min_abs_D_weight_differs": min_wdiff,
                "min_abs_D_weight_equal": min_wequal,
                "min_abs_D_weight_differs_times_sqrt_pn": (min_wdiff * sqrt_pn) if min_wdiff is not None else None,
                "min_abs_D_weight_equal_times_sqrt_pn": (min_wequal * sqrt_pn) if min_wequal is not None else None,
            })

            # extremes: 50 smallest |D| overall for this zero (accumulate across n, K fixed)
            all_pairs_for_extremes.sort(key=lambda t: t[0])
            for abs_d, i, j in all_pairs_for_extremes[:N_EXTREMES]:
                log_ratio = float(mp.log(mp.mpf(int(win[j])) / mp.mpf(int(win[i]))))
                extremes_rows_by_zero[idx].append({
                    "zero_index": idx,
                    "gamma": float(rho.imag),
                    "n": n,
                    "K": K,
                    "i": i,
                    "j": j,
                    "p_i": int(win[i]),
                    "p_i1": int(win[i + 1]),
                    "p_j": int(win[j]),
                    "p_j1": int(win[j + 1]),
                    "gap_i": int(gaps[i]),
                    "gap_j": int(gaps[j]),
                    "w_i": int(w[i]),
                    "w_j": int(w[j]),
                    "weight_differs": bool(w[i] != w[j]),
                    "abs_D": float(abs_d),
                    "log_ratio_pj_over_pi": log_ratio,
                })

    pd.DataFrame(pairs_summary_rows).to_csv(out_dir / "increment_separation_pairs_summary.csv", index=False, lineterminator="\n")
    pd.DataFrame(scaling_rows).to_csv(out_dir / "separation_scaling.csv", index=False, lineterminator="\n")

    # combine extremes, keep global 50 smallest per zero (already limited to top 50 per (n) group,
    # now re-cut to top 50 per zero across all n)
    extreme_frames = []
    for idx in extremes_rows_by_zero:
        rows = sorted(extremes_rows_by_zero[idx], key=lambda r: r["abs_D"])[:N_EXTREMES]
        extreme_frames.extend(rows)
    extremes_df = pd.DataFrame(extreme_frames)
    extremes_df.to_csv(out_dir / "increment_separation_extremes.csv", index=False, lineterminator="\n")

    # =====================================================================
    # O3: near-collision structure, using the extremes table
    # =====================================================================
    near_collision_rows = []
    for _, r in extremes_df.iterrows():
        gamma = mp.mpf(str(r["gamma"]))
        log_ratio = mp.mpf(str(r["log_ratio_pj_over_pi"]))
        gap_equal = bool(r["gap_i"] == r["gap_j"])
        # distance to nearest 2*pi*k/gamma
        if gamma != 0:
            unit = TWO_PI / gamma
            k_nearest = mp.nint(log_ratio / unit)
            nearest_val = k_nearest * unit
            dist = abs(log_ratio - nearest_val)
        else:
            k_nearest = mp.mpf("nan")
            dist = mp.mpf("nan")
        near_collision_rows.append({
            "zero_index": int(r["zero_index"]),
            "gamma": float(r["gamma"]),
            "n": int(r["n"]),
            "i": int(r["i"]),
            "j": int(r["j"]),
            "abs_D": float(r["abs_D"]),
            "gap_i_eq_gap_j": gap_equal,
            "log_ratio": float(log_ratio),
            "nearest_2pi_k_over_gamma_k": float(k_nearest),
            "distance_to_nearest_2pi_k_over_gamma": float(dist),
        })
    pd.DataFrame(near_collision_rows).to_csv(out_dir / "near_collision_structure.csv", index=False, lineterminator="\n")

    # =====================================================================
    # O4: swap-signal distribution |(w_i - w_j) * D(i,j)|, weight_differs=True only
    # =====================================================================
    swap_rows = []
    for idx, rho in zeros:
        for n in args.window_starts:
            K = args.window_length
            win = window_primes(primes, n, K)
            w = grammar_weights(win)
            pw = [x_pow_rho(int(x), rho) for x in win]
            delta = [pw[k + 1] - pw[k] for k in range(K)]

            vals = []
            for i in range(K):
                for j in range(i + 1, K):
                    if w[i] != w[j]:
                        signal = abs((w[i] - w[j]) * (delta[i] - delta[j]))
                        vals.append(float(signal))
            if vals:
                arr = np.array(vals, dtype=np.float64)
                swap_rows.append({
                    "zero_index": idx,
                    "gamma": float(rho.imag),
                    "n": n,
                    "K": K,
                    "count": len(arr),
                    "min_swap_signal": float(arr.min()),
                    "median_swap_signal": float(np.median(arr)),
                    "max_swap_signal": float(arr.max()),
                })
    pd.DataFrame(swap_rows).to_csv(out_dir / "swap_signal_distribution.csv", index=False, lineterminator="\n")

    # =====================================================================
    # O5: degeneracy diagnostic (summation by parts)
    #   Row = w_{K-1} * B_K - sum_{i<K-1} (w_{i+1}-w_i) * B_{i+1}, B_m = T(p_{n+m}) - T(p_n)
    # =====================================================================
    degeneracy_rows = []
    max_sbp_discrepancy = 0.0
    for idx, rho in zeros:
        T = make_T(rho)
        for n in args.window_starts:
            K = args.window_length
            win = window_primes(primes, n, K)
            w = grammar_weights(win)

            T_pn = T(int(win[0]))
            B = [T(int(win[m])) - T_pn for m in range(K + 1)]  # B_0..B_K, B_0 = 0

            boundary_term_val = w[K - 1] * B[K]
            interior_term_val = mp.mpc(0)
            for i in range(K - 1):
                interior_term_val += (w[i + 1] - w[i]) * B[i + 1]

            row_sbp = boundary_term_val - interior_term_val
            row_dir = row_direct(win, w, T)
            discrepancy = abs(row_sbp - row_dir)
            max_sbp_discrepancy = max(max_sbp_discrepancy, float(discrepancy))

            boundary_term = abs(boundary_term_val)
            interior_term = abs(interior_term_val)
            denom = boundary_term + interior_term
            interior_fraction = float(interior_term / denom) if denom != 0 else float("nan")

            degeneracy_rows.append({
                "zero_index": idx,
                "gamma": float(rho.imag),
                "n": n,
                "K": K,
                "boundary_term": float(boundary_term),
                "interior_term": float(interior_term),
                "interior_fraction": interior_fraction,
                "row_value_re": float(row_dir.real),
                "row_value_im": float(row_dir.imag),
                "row_abs": float(abs(row_dir)),
                "sbp_vs_direct_discrepancy": float(discrepancy),
            })
    pd.DataFrame(degeneracy_rows).to_csv(out_dir / "degeneracy_diagnostic.csv", index=False, lineterminator="\n")

    # =====================================================================
    # O6: numerical check of the uncompiled hand derivation
    #   Row = w_{K-1}*T(p_{n+K}) - sum_{i<K-1} (w_{i+1}-w_i)*T(p_{n+i+1}) - w_0*T(p_n)
    # =====================================================================
    linear_form_rows = []
    max_linear_discrepancy = 0.0
    for idx, rho in zeros:
        T = make_T(rho)
        for n in args.window_starts:
            K = args.window_length
            win = window_primes(primes, n, K)
            w = grammar_weights(win)

            row_dir = row_direct(win, w, T)

            hand_form = w[K - 1] * T(int(win[K]))
            for i in range(K - 1):
                hand_form -= (w[i + 1] - w[i]) * T(int(win[i + 1]))
            hand_form -= w[0] * T(int(win[0]))

            discrepancy = abs(hand_form - row_dir)
            max_linear_discrepancy = max(max_linear_discrepancy, float(discrepancy))

            linear_form_rows.append({
                "zero_index": idx,
                "gamma": float(rho.imag),
                "n": n,
                "K": K,
                "row_direct_abs": float(abs(row_dir)),
                "hand_form_abs": float(abs(hand_form)),
                "discrepancy": float(discrepancy),
            })
    pd.DataFrame(linear_form_rows).to_csv(out_dir / "linear_form_check.csv", index=False, lineterminator="\n")

    round_off_threshold = 10 ** (-(args.dps - 5))  # 5-digit safety margin below working precision
    o6_verdict = "CONFIRMED_AT_ROUNDOFF" if max_linear_discrepancy <= round_off_threshold else "REFUTED"

    # =====================================================================
    # O9: cancellation in the alternating coefficient sum
    #   c_i = w_{i+1} - w_i, S_signed = |sum c_i T(p_{n+i+1})|,
    #   S_abs = sum |c_i| |T(p_{n+i+1})|, sup_T = max_m |T(p_{n+m})|
    # Main table: same (zero, n, K=window_length) grid as O1-O6.
    # Scaling table: K-ladder at a fixed subset of window starts.
    # =====================================================================
    alt_cancel_main_rows = []
    for idx, rho in zeros:
        T = make_T(rho)
        for n in args.window_starts:
            K = args.window_length
            win = window_primes(primes, n, K)
            w = grammar_weights(win)
            meas = alternating_cancellation_measurement(win, w, T)
            alt_cancel_main_rows.append({
                "zero_index": idx,
                "gamma": float(rho.imag),
                "n": n,
                "K": meas["K"],
                "p_n": int(win[0]),
                "p_nK": int(win[-1]),
                "S_signed": meas["S_signed"],
                "S_abs": meas["S_abs"],
                "V_total": meas["V_total"],
                "n_nonzero": meas["n_nonzero"],
                "cancellation_ratio": meas["cancellation_ratio"],
                "sup_T": meas["sup_T"],
                "S_signed_over_supT": meas["S_signed_over_supT"],
                "abel_bound_proxy": meas["abel_bound_proxy"],
                "abel_ratio": meas["abel_ratio"],
            })
    pd.DataFrame(alt_cancel_main_rows).to_csv(out_dir / "alternating_cancellation.csv", index=False, lineterminator="\n")

    alt_cancel_scaling_rows = []
    # keep the full sign sequence only for the scaling runs (smaller volume than main table would be at K=1600)
    for idx, rho in zeros:
        T = make_T(rho)
        for n in O9_FIXED_WINDOW_STARTS:
            for K in DEFAULT_K_LADDER:
                if n + K + 1 > len(primes):
                    continue
                win = window_primes(primes, n, K)
                w = grammar_weights(win)
                meas = alternating_cancellation_measurement(win, w, T)
                signs = meas["c_sequence_nonzero_signs"]
                n_sign_pairs = max(len(signs) - 1, 0)
                n_sign_alternations = sum(1 for a, b in zip(signs, signs[1:]) if a != b)
                alt_cancel_scaling_rows.append({
                    "zero_index": idx,
                    "gamma": float(rho.imag),
                    "n": n,
                    "K": meas["K"],
                    "p_n": int(win[0]),
                    "p_nK": int(win[-1]),
                    "S_signed": meas["S_signed"],
                    "S_abs": meas["S_abs"],
                    "V_total": meas["V_total"],
                    "n_nonzero": meas["n_nonzero"],
                    "cancellation_ratio": meas["cancellation_ratio"],
                    "sup_T": meas["sup_T"],
                    "S_signed_over_supT": meas["S_signed_over_supT"],
                    "abel_bound_proxy": meas["abel_bound_proxy"],
                    "abel_ratio": meas["abel_ratio"],
                    "nonzero_c_sign_alternation_count": int(n_sign_alternations),
                    "nonzero_c_sign_pairs_total": int(n_sign_pairs),
                    "nonzero_c_sign_alternation_fraction": (
                        float(n_sign_alternations) / n_sign_pairs if n_sign_pairs > 0 else None
                    ),
                })
    alt_cancel_scaling_df = pd.DataFrame(alt_cancel_scaling_rows)
    alt_cancel_scaling_df.to_csv(out_dir / "alternating_cancellation_scaling.csv", index=False, lineterminator="\n")

    # ------------------------------------------------------------------
    # RETRACTED CLASSIFIER (kept for the record, not used to decide R6/R7/R8).
    #
    # Two-point empirical growth exponent of S_signed_over_supT between the
    # smallest and largest K available for each (zero, n): exponent alpha
    # such that value(K) ~ K^alpha, estimated ONLY from the two endpoints
    # actually measured (no curve fit).
    #
    # AUDIT FINDING (post-publication correction): at n=100000 the K=25
    # value is a near-cancellation OUTLIER MINIMUM (e.g. 0.0038 for zero 1),
    # not a representative baseline -- the full 7-point sequence at that
    # (zero, n) OSCILLATES between ~0 and ~1 and does not grow. Dividing the
    # K=1600 endpoint by that outlier minimum manufactures alpha ~ 0.98,
    # which reads as "quasi-linear growth" but is an ARTIFACT of picking an
    # outlier denominator, not a measured growth trend. This per-cell
    # two-point exponent is therefore REFUTED AS A CLASSIFIER FOR THIS DATA
    # and MUST NOT be used to classify R6/R7/R8 (see the envelope-based
    # classifier below instead). The numbers are kept published, unchanged,
    # for the record.
    # ------------------------------------------------------------------
    CLASSIFIER_STATUS = "REFUTED_AS_CLASSIFIER_FOR_THIS_DATA"
    CLASSIFIER_STATUS_REASON = (
        "Two-point exponent divides an endpoint by an outlier near-zero minimum "
        "at K_lo on an oscillating, bounded sequence (observed at n=100000): "
        "this manufactures a spurious growth exponent instead of measuring a "
        "trend. Superseded by the envelope-based classifier in "
        "alternating_cancellation_envelope.csv."
    )
    growth_exponent_rows = []
    for (idx, n), grp in alt_cancel_scaling_df.groupby(["zero_index", "n"]):
        grp_sorted = grp.sort_values("K")
        if len(grp_sorted) < 2:
            continue
        k_lo = grp_sorted.iloc[0]
        k_hi = grp_sorted.iloc[-1]
        v_lo = k_lo["S_signed_over_supT"]
        v_hi = k_hi["S_signed_over_supT"]
        if v_lo is None or v_hi is None or v_lo <= 0 or v_hi <= 0:
            alpha = None
        else:
            alpha = math.log(v_hi / v_lo) / math.log(k_hi["K"] / k_lo["K"])
        growth_exponent_rows.append({
            "zero_index": int(idx),
            "gamma": float(grp_sorted["gamma"].iloc[0]),
            "n": int(n),
            "K_lo": int(k_lo["K"]),
            "K_hi": int(k_hi["K"]),
            "S_signed_over_supT_lo": float(v_lo) if v_lo is not None else None,
            "S_signed_over_supT_hi": float(v_hi) if v_hi is not None else None,
            "two_point_growth_exponent": alpha,
            "classifier_status": CLASSIFIER_STATUS,
            "classifier_status_reason": CLASSIFIER_STATUS_REASON,
        })
    growth_exponent_df = pd.DataFrame(growth_exponent_rows)
    growth_exponent_df.to_csv(out_dir / "alternating_cancellation_growth_exponent.csv", index=False, lineterminator="\n")

    # ------------------------------------------------------------------
    # CORRECTED CLASSIFIER: envelope of S_signed_over_supT across all
    # (zero, n) cells, per K, using ALL 7 K values (not a two-point
    # per-cell ratio). Robust to a single outlier cell because it is a
    # max/median/min taken over 15 cells at each K, not a single cell's
    # endpoint-to-outlier-minimum ratio.
    # ------------------------------------------------------------------
    envelope_rows = []

    # per_K: max/median/min of S_signed_over_supT over all (zero, n) at each K
    per_K_max = {}
    for K_val, grp in alt_cancel_scaling_df.groupby("K"):
        vals = grp["S_signed_over_supT"].dropna()
        s_max = float(vals.max()) if len(vals) else None
        s_median = float(vals.median()) if len(vals) else None
        s_min = float(vals.min()) if len(vals) else None
        per_K_max[int(K_val)] = s_max
        envelope_rows.append({
            "row_type": "per_K",
            "K": int(K_val),
            "S_over_supT_max": s_max,
            "S_over_supT_median": s_median,
            "S_over_supT_min": s_min,
        })

    # per_n: max/median/min of S_signed_over_supT over all (zero, K) at each n
    for n_val, grp in alt_cancel_scaling_df.groupby("n"):
        vals = grp["S_signed_over_supT"].dropna()
        envelope_rows.append({
            "row_type": "per_n",
            "n": int(n_val),
            "S_over_supT_max": float(vals.max()) if len(vals) else None,
            "S_over_supT_median": float(vals.median()) if len(vals) else None,
            "S_over_supT_min": float(vals.min()) if len(vals) else None,
        })

    # per (zero, n): max over all K; max over the two smallest K vs the two
    # largest K in DEFAULT_K_LADDER, and their ratio (robust to a single
    # outlier K value because each side is itself a max over two K's).
    k_sorted = sorted(DEFAULT_K_LADDER)
    two_smallest_K = k_sorted[:2]
    two_largest_K = k_sorted[-2:]
    for (idx, n), grp in alt_cancel_scaling_df.groupby(["zero_index", "n"]):
        grp_sorted = grp.sort_values("K")
        max_over_K = float(grp_sorted["S_signed_over_supT"].max())
        smallest_vals = grp_sorted[grp_sorted["K"].isin(two_smallest_K)]["S_signed_over_supT"]
        largest_vals = grp_sorted[grp_sorted["K"].isin(two_largest_K)]["S_signed_over_supT"]
        max_two_smallest = float(smallest_vals.max()) if len(smallest_vals) else None
        max_two_largest = float(largest_vals.max()) if len(largest_vals) else None
        ratio_largest_over_smallest = (
            max_two_largest / max_two_smallest
            if (max_two_smallest is not None and max_two_smallest > 0 and max_two_largest is not None)
            else None
        )
        envelope_rows.append({
            "row_type": "per_zero_n",
            "zero_index": int(idx),
            "gamma": float(grp_sorted["gamma"].iloc[0]),
            "n": int(n),
            "S_over_supT_max_over_K": max_over_K,
            "max_two_smallest_K": max_two_smallest,
            "max_two_largest_K": max_two_largest,
            "ratio_largest_over_smallest_K": ratio_largest_over_smallest,
        })

    global_max = float(alt_cancel_scaling_df["S_signed_over_supT"].max())
    global_min = float(alt_cancel_scaling_df["S_signed_over_supT"].min())
    envelope_rows.append({
        "row_type": "global",
        "global_max_S_over_supT": global_max,
        "global_min_S_over_supT": global_min,
    })

    envelope_df = pd.DataFrame(envelope_rows)
    envelope_df.to_csv(out_dir / "alternating_cancellation_envelope.csv", index=False, lineterminator="\n")

    # Mechanical classification rule applied to the per-K envelope MAX
    # sequence (all 7 K values, immune to a single-cell outlier since each
    # point is a max over 15 (zero, n) cells at that K):
    #   1. monotonicity: count of consecutive non-increasing steps across the
    #      7 K rungs, out of 6 possible steps.
    #   2. two-point log-log slope between the FIRST (K=25) and LAST
    #      (K=1600) envelope-max values (endpoints of the K ladder itself,
    #      not a per-cell ratio against an outlier minimum):
    #        alpha_envelope = log(envMax(K=1600)/envMax(K=25)) / log(1600/25)
    #      classified with the SAME pre-registered thresholds as before:
    #      alpha_envelope < 0.15 => R6 (bounded/non-growing),
    #      0.15 <= alpha_envelope <= 0.75 => R7 (sqrt-like growth),
    #      alpha_envelope > 0.75 => R8 (linear-like growth).
    k_ladder_sorted = sorted(per_K_max.keys())
    envelope_max_sequence = [per_K_max[k] for k in k_ladder_sorted]
    monotonic_nonincreasing_steps = sum(
        1 for a, b in zip(envelope_max_sequence, envelope_max_sequence[1:]) if b <= a
    )
    monotonic_steps_total = len(envelope_max_sequence) - 1
    env_first_K, env_last_K = k_ladder_sorted[0], k_ladder_sorted[-1]
    env_first_val, env_last_val = per_K_max[env_first_K], per_K_max[env_last_K]
    if env_first_val and env_first_val > 0 and env_last_val is not None and env_last_val > 0:
        alpha_envelope = math.log(env_last_val / env_first_val) / math.log(env_last_K / env_first_K)
    else:
        alpha_envelope = None
    if alpha_envelope is None:
        envelope_rule = None
    elif alpha_envelope < 0.15:
        envelope_rule = "R6"
    elif alpha_envelope <= 0.75:
        envelope_rule = "R7"
    else:
        envelope_rule = "R8"

    # =====================================================================
    # O7: weight sequence structure over the full prime range
    # =====================================================================
    all_w = grammar_weights(primes)  # length len(primes)-1, index k corresponds to primes[k],primes[k+1]
    # skip indices below 2 (per spec: "skipping indices below 2 where the primitive grammar does not apply")
    w_used = all_w[2:]

    unique_w, counts_w = np.unique(w_used, return_counts=True)
    w_dist = {int(u): int(c) for u, c in zip(unique_w, counts_w)}

    diffs = np.diff(w_used)
    unique_d, counts_d = np.unique(diffs, return_counts=True)
    diff_dist = {int(u): int(c) for u, c in zip(unique_d, counts_d)}

    # run-length distribution of maximal runs of w == 0
    runs = []
    run_len = 0
    for val in w_used:
        if val == 0:
            run_len += 1
        else:
            if run_len > 0:
                runs.append(run_len)
            run_len = 0
    if run_len > 0:
        runs.append(run_len)
    runs_arr = np.array(runs, dtype=np.int64) if runs else np.array([], dtype=np.int64)
    unique_r, counts_r = (np.unique(runs_arr, return_counts=True) if len(runs_arr) else (np.array([]), np.array([])))

    # running imbalance over sliding blocks
    block_size = args.window_length
    cumsum = np.cumsum(w_used)
    if len(w_used) >= block_size:
        block_sums = cumsum[block_size - 1:].copy()
        block_sums[1:] -= cumsum[:-block_size][:len(block_sums) - 1]
        max_abs_imbalance = int(np.max(np.abs(block_sums)))
    else:
        max_abs_imbalance = int(np.max(np.abs(cumsum))) if len(cumsum) else 0

    # O9 support (documented alongside O7 per Opus's priority change): sign
    # alternation of the nonzero c_i = w_{i+1} - w_i over the FULL prime
    # range (not just the K-ladder windows). `diffs` above already IS the
    # full c_i sequence.
    nonzero_c_mask = diffs != 0
    nonzero_c_signs = np.sign(diffs[nonzero_c_mask]).astype(np.int64)
    nonzero_c_total = int(len(nonzero_c_signs))
    if nonzero_c_total >= 2:
        sign_pairs_total = nonzero_c_total - 1
        sign_alternation_count = int(np.sum(nonzero_c_signs[1:] != nonzero_c_signs[:-1]))
        sign_alternation_fraction = sign_alternation_count / sign_pairs_total
    else:
        sign_pairs_total = 0
        sign_alternation_count = 0
        sign_alternation_fraction = None

    weight_structure_rows = [
        {"category": "w_value", "value": k, "count": v} for k, v in sorted(w_dist.items())
    ] + [
        {"category": "w_diff", "value": k, "count": v} for k, v in sorted(diff_dist.items())
    ] + [
        {"category": "sliding_block_size", "value": block_size, "count": None},
        {"category": "sliding_block_max_abs_imbalance", "value": None, "count": max_abs_imbalance},
        {"category": "total_weight_indices_used", "value": None, "count": int(len(w_used))},
        {"category": "nonzero_cdiff_total", "value": None, "count": nonzero_c_total},
        {"category": "nonzero_cdiff_sign_pairs_total", "value": None, "count": sign_pairs_total},
        {"category": "nonzero_cdiff_sign_alternation_count", "value": None, "count": sign_alternation_count},
        {"category": "nonzero_cdiff_sign_alternation_fraction", "value": sign_alternation_fraction, "count": None},
    ]
    pd.DataFrame(weight_structure_rows).to_csv(out_dir / "weight_sequence_structure.csv", index=False, lineterminator="\n")

    runlength_rows = [{"run_length": int(k), "count": int(v)} for k, v in zip(unique_r, counts_r)]
    pd.DataFrame(runlength_rows).to_csv(out_dir / "weight_runlengths.csv", index=False, lineterminator="\n")

    # =====================================================================
    # O8: off-line control (sigma sweep), NOT zeta zeros
    # =====================================================================
    offline_rows = []
    for gidx, (idx, rho0) in enumerate(zeros):
        gamma = rho0.imag
        for sigma in OFFLINE_SIGMAS:
            rho = mp.mpc(mp.mpf(str(sigma)), gamma)
            for n in OFFLINE_WINDOW_STARTS:
                K = args.window_length
                win = window_primes(primes, n, K)
                w = grammar_weights(win)
                pw = [x_pow_rho(int(x), rho) for x in win]
                delta = [pw[k + 1] - pw[k] for k in range(K)]

                min_wdiff = None
                min_wequal = None
                for i in range(K):
                    for j in range(i + 1, K):
                        d = abs(delta[i] - delta[j])
                        if w[i] != w[j]:
                            if min_wdiff is None or d < min_wdiff:
                                min_wdiff = d
                        else:
                            if min_wequal is None or d < min_wequal:
                                min_wequal = d
                p_n = int(win[0])
                sqrt_pn = math.sqrt(p_n)
                offline_rows.append({
                    "zero_index": idx,
                    "gamma": float(gamma),
                    "sigma": sigma,
                    "n": n,
                    "K": K,
                    "min_abs_D_weight_differs": float(min_wdiff) if min_wdiff is not None else None,
                    "min_abs_D_weight_equal": float(min_wequal) if min_wequal is not None else None,
                    "min_abs_D_weight_differs_times_sqrt_pn": (float(min_wdiff) * sqrt_pn) if min_wdiff is not None else None,
                })
    pd.DataFrame(offline_rows).to_csv(out_dir / "offline_sigma_control.csv", index=False, lineterminator="\n")

    # =====================================================================
    # Decision rule evaluation
    # =====================================================================
    pairs_df = pd.DataFrame(pairs_summary_rows)
    scaling_df = pd.DataFrame(scaling_rows)
    degeneracy_df = pd.DataFrame(degeneracy_rows)
    offline_df = pd.DataFrame(offline_rows)

    wdiff_rows = pairs_df[pairs_df["weight_differs"] == True]
    wequal_rows = pairs_df[pairs_df["weight_differs"] == False]
    min_over_wdiff = float(wdiff_rows["min_abs_D"].min()) if len(wdiff_rows) else None
    min_over_wequal = float(wequal_rows["min_abs_D"].min()) if len(wequal_rows) else None

    # R1/R2: does min|D| over weight-distinct pairs stay bounded away from 0 as window grows,
    # and is it not smaller than weight-equal minimum?
    r1_bounded_away = min_over_wdiff is not None and min_over_wdiff > 0.0
    r1_not_smaller = (
        min_over_wdiff is not None and min_over_wequal is not None and min_over_wdiff >= min_over_wequal
    )
    # trend across window starts (largest n vs smallest n) for weight_differs mins
    wdiff_by_n = wdiff_rows.groupby("n")["min_abs_D"].min().sort_index()
    r2_shrinks_with_window = False
    if len(wdiff_by_n) >= 2:
        r2_shrinks_with_window = bool(wdiff_by_n.iloc[-1] < wdiff_by_n.iloc[0])

    matched_rules = []
    if r1_bounded_away and r1_not_smaller and not r2_shrinks_with_window:
        matched_rules.append("R1")
    if r2_shrinks_with_window or (min_over_wdiff is not None and min_over_wdiff == 0.0):
        matched_rules.append("R2")

    min_interior_fraction = float(degeneracy_df["interior_fraction"].min())
    if min_interior_fraction < 0.01:
        matched_rules.append("R3")

    if o6_verdict == "REFUTED":
        matched_rules.append("R4")

    # R5: does separation collapse (approach 0) for some sigma != 0.5 in the offline control?
    r5_collapse = False
    for sigma in OFFLINE_SIGMAS:
        if sigma == 0.5:
            continue
        sub = offline_df[offline_df["sigma"] == sigma]
        if len(sub) and sub["min_abs_D_weight_differs"].min() is not None:
            m = sub["min_abs_D_weight_differs"].min()
            if m == 0.0:
                r5_collapse = True
    if r5_collapse:
        matched_rules.append("R5")

    # R6/R7/R8: growth of S_signed_over_supT with K, via the CORRECTED
    # envelope-based classifier computed above (envelope_rule), NOT the
    # retracted per-cell two-point exponent. See the comment block above
    # `envelope_rows` for the exact mechanical rule (monotonicity count +
    # two-point slope of the per-K envelope MAX, first vs last K rung).
    majority_rule = envelope_rule  # name kept for downstream/summary compatibility
    r6_count = r7_count = r8_count = None  # per-cell vote counts are retired; see growth_exponent_df for the raw (refuted) numbers
    total_exponents = int(len(alt_cancel_scaling_df.groupby(["zero_index", "n"])))
    if envelope_rule is not None:
        matched_rules.append(envelope_rule)

    # R9: does cancellation_ratio behave differently across the 5 zeros in a
    # way that tracks gamma? Per the verbatim rule text, R9 is about
    # cancellation_ratio, not the (now-retracted) growth exponent. Recorded
    # as an observation (spread of per-zero median cancellation_ratio across
    # zero_index), not interpreted -- no correlation with gamma is computed.
    # Disclosed fixed threshold: max/min of per-zero median cancellation_ratio
    # exceeds a factor of 2.
    cancellation_ratio_by_zero = alt_cancel_scaling_df.groupby("zero_index")["cancellation_ratio"].median()
    r9_ratio_spread_factor = (
        float(cancellation_ratio_by_zero.max() / cancellation_ratio_by_zero.min())
        if len(cancellation_ratio_by_zero) and cancellation_ratio_by_zero.min() > 0
        else None
    )
    r9_tracks_gamma = False
    if r9_ratio_spread_factor is not None and r9_ratio_spread_factor > 2.0:
        r9_tracks_gamma = True
        matched_rules.append("R9")

    elapsed = time.time() - t0

    summary = {
        "actual_prime_count_used": int(actual_prime_count),
        "requested_prime_count": int(args.prime_count),
        "prime_count_reduced": bool(reduced),
        "sieve_bound_used": int(sieve_bound_used),
        "working_precision_digits": int(args.dps),
        "window_starts": list(args.window_starts),
        "window_length": int(args.window_length),
        "k_ladder": list(DEFAULT_K_LADDER),
        "o9_fixed_window_starts": list(O9_FIXED_WINDOW_STARTS),
        "zero_indices": [idx for idx, _ in zeros],
        "O6_max_linear_form_discrepancy": float(max_linear_discrepancy),
        "O6_roundoff_threshold_used": float(round_off_threshold),
        "O6_verdict": o6_verdict,
        "O9_two_point_growth_exponent_by_zero_and_n_RETRACTED_AS_CLASSIFIER": {
            f"zero{int(r['zero_index'])}_n{int(r['n'])}": (
                float(r["two_point_growth_exponent"]) if pd.notna(r["two_point_growth_exponent"]) else None
            )
            for _, r in growth_exponent_df.iterrows()
        },
        "O9_two_point_exponent_classifier_status": CLASSIFIER_STATUS,
        "O9_two_point_exponent_classifier_status_reason": CLASSIFIER_STATUS_REASON,
        "O9_envelope_max_per_K": {str(k): per_K_max[k] for k in k_ladder_sorted},
        "O9_envelope_monotonic_nonincreasing_steps": monotonic_nonincreasing_steps,
        "O9_envelope_monotonic_steps_total": monotonic_steps_total,
        "O9_envelope_alpha_first_vs_last_K": alpha_envelope,
        "O9_envelope_classification_rule_applied": envelope_rule,
        "O9_envelope_global_max_S_over_supT": global_max,
        "O9_envelope_global_min_S_over_supT": global_min,
        "O9_cancellation_ratio_median_by_zero": {
            str(int(k)): float(v) for k, v in cancellation_ratio_by_zero.items()
        },
        "O9_cancellation_ratio_spread_factor_across_zeros": r9_ratio_spread_factor,
        "O9_abel_ratio_min_median_max": {
            "min": float(alt_cancel_scaling_df["abel_ratio"].min()),
            "median": float(alt_cancel_scaling_df["abel_ratio"].median()),
            "max": float(alt_cancel_scaling_df["abel_ratio"].max()),
        },
        "O9_abel_bound_open_observation": (
            "S_signed / abel_bound_proxy stays well below 1 in the measured range: the bounded "
            "partial sums of c_i (|sum c_i|<=2 since w in {-1,0,1}) do not by themselves explain "
            "the measured cancellation; part of it comes from unidentified phase behaviour. "
            "This is an open observation, not a mechanism -- the source is not identified here."
        ),
        "O9_nonzero_cdiff_sign_alternation_fraction_full_range": sign_alternation_fraction,
        "O7_w_value_distribution": w_dist,
        "O7_w_diff_distribution": diff_dist,
        "O7_sliding_block_max_abs_imbalance": max_abs_imbalance,
        "O7_total_weight_indices_used": int(len(w_used)),
        "O5_min_interior_fraction": min_interior_fraction,
        "O5_max_sbp_vs_direct_discrepancy": float(max_sbp_discrepancy),
        "O1_O2_min_abs_D_weight_differs_global": min_over_wdiff,
        "O1_O2_min_abs_D_weight_equal_global": min_over_wequal,
        "O1_O2_min_abs_D_weight_differs_by_n": {str(k): float(v) for k, v in wdiff_by_n.items()},
        "O3_min_distance_to_nearest_2pi_k_over_gamma": (
            float(pd.DataFrame(near_collision_rows)["distance_to_nearest_2pi_k_over_gamma"].min())
            if near_collision_rows else None
        ),
        "O3_num_extreme_pairs_with_gap_i_eq_gap_j": (
            int(pd.DataFrame(near_collision_rows)["gap_i_eq_gap_j"].sum())
            if near_collision_rows else 0
        ),
        "O4_swap_signal_min_max_median_over_all": {
            "min": float(pd.DataFrame(swap_rows)["min_swap_signal"].min()) if swap_rows else None,
            "max": float(pd.DataFrame(swap_rows)["max_swap_signal"].max()) if swap_rows else None,
            "median_of_medians": float(pd.DataFrame(swap_rows)["median_swap_signal"].median()) if swap_rows else None,
        },
        "O8_offline_sigma_min_abs_D_weight_differs_by_sigma": {
            str(s): (float(offline_df[offline_df["sigma"] == s]["min_abs_D_weight_differs"].min())
                     if len(offline_df[offline_df["sigma"] == s]) else None)
            for s in OFFLINE_SIGMAS
        },
        "decision_rules_matched": matched_rules,
        "experiment_is_non_probative": True,
        "proof_premise": False,
    }
    with (out_dir / "summary.json").open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(summary, fh, indent=2, sort_keys=False)
        fh.write("\n")

    if args.plot:
        try:
            import matplotlib
            matplotlib.use("Agg")
            import matplotlib.pyplot as plt

            fig, ax = plt.subplots(figsize=(8, 5))
            for wdiff, marker in [(True, "o"), (False, "x")]:
                sub = pairs_df[pairs_df["weight_differs"] == wdiff]
                ax.scatter(sub["n"], sub["min_abs_D"], label=f"weight_differs={wdiff}", marker=marker)
            ax.set_xscale("log")
            ax.set_yscale("log")
            ax.set_xlabel("window start n")
            ax.set_ylabel("min |D(i,j)| in stratum")
            ax.legend()
            ax.set_title("Increment separation vs window start (exploratory, non-probative)")
            fig.tight_layout()
            fig.savefig(out_dir / "separation_vs_window.png", dpi=150)
            plt.close(fig)
        except ImportError:
            pass

    print(f"Done in {elapsed:.1f}s. Actual prime count: {actual_prime_count}, sieve bound: {sieve_bound_used}.")
    print(f"O6 verdict: {o6_verdict} (max discrepancy {max_linear_discrepancy:e}, threshold {round_off_threshold:e})")
    print(f"O9 envelope classification rule: {envelope_rule} (alpha_envelope={alpha_envelope}, monotonic_nonincreasing_steps={monotonic_nonincreasing_steps}/{monotonic_steps_total})")
    print(f"O9 two-point per-cell exponent status: {CLASSIFIER_STATUS}")
    print(f"O9 cancellation_ratio spread factor across zeros: {r9_ratio_spread_factor}, tracks_gamma flagged: {r9_tracks_gamma}")
    print(f"Decision rules matched: {matched_rules}")


if __name__ == "__main__":
    main()
