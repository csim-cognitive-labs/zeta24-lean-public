"""Tour 10EF — CENTRAL PRIME PIVOT CARRIER + DYNAMIC INCIDENCE.

Reproducible harness for the two experimental blocks of the tour.

Block A  (deterministic, exact integer arithmetic)
    the two-transition prime block [p_n, p_{n+1}, p_{n+2}] read by its CENTRE:
    return motifs, centred Chebyshev mark, gapSkew mod-3 grammar residue,
    the metric no-go (an alternating return never has equal gaps), and the two
    negative centre controls (arithmetic / logarithmic midpoint).

Block B  (holdout, null-test)
    raw recurrence of the pivot-motif profile across successive BEAT windows of
    log-length 2*pi/(gamma'-gamma), against slightly perturbed beat steps.

Nothing here is a proof.  Block A mirrors theorems compiled in
RhGapCriterion/Round26FHCentralPrimePivotCarrier.lean; Block B is a control
that is expected to come out NULL.

Usage:  python3 run_experiment.py
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

SEED = 20260818
OUT = Path(__file__).with_name("results.json")

N_PRIMES_BLOCK_A = 20_050
PRIME_BOUND_BLOCK_B = 5_000_000
N_ZEROS = 100
PERTURBATIONS = (-0.02, -0.01, 0.01, 0.02)

# motif codes on a RETURN, keyed by (sigma_n, sigma_{n+1})
MOTIF_NAMES = {(-1, 1): "-+-", (1, -1): "+-+", (-1, -1): "---", (1, 1): "+++"}


def primes_upto(n: int) -> np.ndarray:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            s = p * p
            sieve[s : n + 1 : p] = b"\x00" * (((n - s) // p) + 1)
    return np.flatnonzero(np.frombuffer(sieve, dtype=np.uint8)).astype(np.int64)


P_BIG = primes_upto(PRIME_BOUND_BLOCK_B)


def grammar(P: np.ndarray):
    """phi in {0,1} (1 on state 5 mod 6), sigma = 1 - 2*phi in {+1,-1}."""
    mods = P % 6
    phi = (mods == 5).astype(np.int64)
    sigma = 1 - 2 * phi
    return phi, sigma


# --------------------------------------------------------------------------
# Block A
# --------------------------------------------------------------------------
def block_a() -> dict:
    P = P_BIG[:N_PRIMES_BLOCK_A]
    phi, sigma = grammar(P)
    g = np.diff(P)                                        # g[i] = p_{i+1} - p_i
    cross = (sigma[:-1] != sigma[1:]).astype(np.int64)    # cross[i] : edge i -> i+1

    # blocks [p_n, p_{n+1}, p_{n+2}] with p_n >= 5, i.e. n >= 2
    n = np.arange(2, len(P) - 2)
    s0, s1, s2 = sigma[n], sigma[n + 1], sigma[n + 2]

    is_ret = s2 == s0
    R = n[is_ret]
    r0, r1 = sigma[R], sigma[R + 1]

    counts = {}
    for (a, b), name in MOTIF_NAMES.items():
        counts[name] = int(np.sum((r0 == a) & (r1 == b)))

    alternating = r1 == -r0
    constant = r1 == r0

    # ---- centred Chebyshev mark (grammatical core) ------------------------
    mark = 1.5 * (cross[R] + cross[R + 1]) + 0.5 * (phi[R + 2] - phi[R])
    expected_mark = np.where(alternating, 3.0, 0.0)
    mark_ok = int(np.sum(np.isclose(mark, expected_mark)))

    # ---- full mark identity, with the two integer lifts of Round26DF ------
    # g_n = 6 k + 3 cross_n + (phi_{n+1} - phi_n)   ->  k integral
    kL_num = g[R] - 3 * cross[R] - (phi[R + 1] - phi[R])
    kR_num = g[R + 1] - 3 * cross[R + 1] - (phi[R + 2] - phi[R + 1])
    lifts_integral = int(np.sum((kL_num % 6 == 0) & (kR_num % 6 == 0)))
    kL, kR = kL_num // 6, kR_num // 6
    # E(n+1) - E(n) = (g_n + g_{n+1})/2 - log p_{n+1}   (Round26DF, CIBLE 1)
    dE = (g[R] + g[R + 1]) / 2.0 - np.log(P[R + 1].astype(float))
    full_mark = dE + np.log(P[R + 1].astype(float)) - 3.0 * (kL + kR)
    full_mark_ok = int(np.sum(np.isclose(full_mark, expected_mark)))

    # ---- gapSkew mod 3 ----------------------------------------------------
    skew2 = g[R + 1] - g[R]                 # = 2 * gapSkew, an even integer
    assert np.all(skew2 % 2 == 0)
    skew = skew2 // 2
    # predicted:  alternating -> skew = 3m - sigma_n ;  constant -> skew = 3m
    pred = np.where(alternating, -r0, 0)
    residue_ok = int(np.sum((skew - pred) % 3 == 0))
    skew_res = ((skew % 3) + 3) % 3
    by_motif_residue = {}
    for (a, b), name in MOTIF_NAMES.items():
        m = (r0 == a) & (r1 == b)
        want = ((-a) % 3) if b == -a else 0
        by_motif_residue[name] = {
            "n": int(np.sum(m)),
            "expected_residue_mod3": int(want),
            "matching": int(np.sum(skew_res[m] == want)),
        }

    # ---- metric no-go and centre controls ---------------------------------
    eq_gaps = g[R] == g[R + 1]
    center_sq = P[R + 1].astype(object) ** 2 == (
        P[R].astype(object) * P[R + 2].astype(object)
    )
    center_arith = 2 * P[R + 1] == P[R] + P[R + 2]

    return {
        "n_primes": int(len(P)),
        "last_prime": int(P[-1]),
        "n_blocks": int(len(n)),
        "return_triples": int(len(R)),
        "motif_counts": counts,
        "alternating_returns": int(np.sum(alternating)),
        "same_state_returns": int(np.sum(constant)),
        "centered_chebyshev_mark_correct": f"{mark_ok}/{len(R)}",
        "centered_chebyshev_full_mark_correct": f"{full_mark_ok}/{len(R)}",
        "round26df_lifts_integral": f"{lifts_integral}/{len(R)}",
        "gapskew_mod3_residue_correct": f"{residue_ok}/{len(R)}",
        "gapskew_mod3_by_motif": by_motif_residue,
        "equal_gaps_among_alternating": int(np.sum(eq_gaps & alternating)),
        "equal_gaps_among_same_state": int(np.sum(eq_gaps & constant)),
        "center_is_geometric_mean": f"{int(np.sum(center_sq))}/{len(R)}",
        "center_is_arithmetic_mean": f"{int(np.sum(center_arith))}/{len(R)}",
    }


# --------------------------------------------------------------------------
# Block B — beat-window pivot profile recurrence (holdout null test)
# --------------------------------------------------------------------------
def motif_code(sigma: np.ndarray, n: np.ndarray) -> np.ndarray:
    """0..3 on a return block, -1 otherwise."""
    s0, s1, s2 = sigma[n], sigma[n + 1], sigma[n + 2]
    code = np.full(len(n), -1, dtype=np.int8)
    ret = s2 == s0
    code[ret & (s0 == -1) & (s1 == 1)] = 0     # -+-
    code[ret & (s0 == 1) & (s1 == -1)] = 1     # +-+
    code[ret & (s0 == -1) & (s1 == -1)] = 2    # ---
    code[ret & (s0 == 1) & (s1 == 1)] = 3      # +++
    return code


def window_profiles(logp: np.ndarray, code: np.ndarray, B: float,
                    lo_log: float, hi_log: float, min_count: int = 200):
    """Profile of the four return motifs on each beat window of log-length B."""
    k0 = int(math.floor(lo_log / B))
    k1 = int(math.floor(hi_log / B))
    if k1 - k0 < 2:
        return []
    bins = np.floor(logp / B).astype(np.int64)
    profiles = []
    order = np.argsort(bins, kind="stable")
    bins_s, code_s = bins[order], code[order]
    edges = np.searchsorted(bins_s, np.arange(k0, k1 + 2))
    for i in range(len(edges) - 1):
        seg = code_s[edges[i] : edges[i + 1]]
        seg = seg[seg >= 0]
        if len(seg) < min_count:
            profiles.append(None)
            continue
        prof = np.bincount(seg, minlength=4).astype(float)
        profiles.append(prof / prof.sum())
    return profiles


def successive_l1(profiles) -> list[float]:
    out = []
    for a, b in zip(profiles[:-1], profiles[1:]):
        if a is None or b is None:
            continue
        out.append(float(np.abs(a - b).sum()))
    return out


def block_b() -> dict:
    try:
        import mpmath as mp
    except ImportError:
        return {"status": "SKIPPED_NO_MPMATH"}
    mp.mp.dps = 30

    P = P_BIG
    _, sigma = grammar(P)
    n = np.arange(2, len(P) - 2)
    code = motif_code(sigma, n)
    logp = np.log(P[n].astype(float))
    lo_log, hi_log = float(logp[0]), float(logp[-1])

    gam = np.array([float(mp.im(mp.zetazero(k))) for k in range(1, N_ZEROS + 1)])
    dg = np.diff(gam)

    exact, control = [], []
    n_pairs_exact = 0
    for d in dg:
        if d <= 0:
            continue
        B = 2.0 * math.pi / d
        if B <= 0.05 or B > (hi_log - lo_log) / 3.0:
            continue
        e = successive_l1(window_profiles(logp, code, B, lo_log, hi_log))
        if not e:
            continue
        exact.extend(e)
        n_pairs_exact += len(e)
        for eps in PERTURBATIONS:
            control.extend(
                successive_l1(window_profiles(logp, code, B * (1.0 + eps),
                                              lo_log, hi_log))
            )

    if not exact or not control:
        return {"status": "NO_USABLE_WINDOWS"}

    ex, ct = np.asarray(exact), np.asarray(control)
    med_e, med_c = float(np.median(ex)), float(np.median(ct))
    return {
        "status": "RAN",
        "n_primes": int(len(P)),
        "last_prime": int(P[-1]),
        "n_zeros": N_ZEROS,
        "n_beat_steps_used": int(len(dg)),
        "n_window_pairs_exact": int(n_pairs_exact),
        "n_window_pairs_control": int(len(ct)),
        "median_l1_exact": med_e,
        "median_l1_control": med_c,
        "median_l1_exact_minus_control": med_e - med_c,
        "mean_l1_exact": float(np.mean(ex)),
        "mean_l1_control": float(np.mean(ct)),
        "verdict": (
            "NULL_NO_RAW_RECURRENCE"
            if med_e >= med_c - 0.01
            else "EXACT_BEAT_STEP_SEPARATES_CHECK_FURTHER"
        ),
    }


def main() -> None:
    res = {
        "tour": "10EF",
        "title": "central prime pivot carrier + dynamic incidence",
        "seed": SEED,
        "block_a_deterministic_block_grammar": block_a(),
        "block_b_beat_window_holdout": block_b(),
    }
    OUT.write_text(json.dumps(res, indent=2, sort_keys=True) + "\n")
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
