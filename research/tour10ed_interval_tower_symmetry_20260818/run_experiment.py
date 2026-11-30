from __future__ import annotations

import bisect
import cmath
import json
import math
from collections import Counter
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.spatial.distance import cdist

SEED = 20260818
rng = np.random.default_rng(SEED)
mp.mp.dps = 30


def primes_upto(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [i for i, b in enumerate(sieve) if b]


P = primes_upto(300000)[:20050]
sigma = np.array([1 if p % 6 == 1 else (-1 if p % 6 == 5 else 0) for p in P], dtype=int)
phi = np.array([1 if p % 6 == 5 else 0 for p in P], dtype=int)
gammas = [float(mp.im(mp.zetazero(k))) for k in range(1, 101)]


def tau(a: int, b: int) -> str:
    return {(1, 1): "11", (1, -1): "15", (-1, 1): "51", (-1, -1): "55"}[(a, b)]


def word(M: int, N: int):
    return tuple(int(x) for x in sigma[M : N + 1])


def transword(M: int, N: int):
    return tuple(tau(int(sigma[k]), int(sigma[k + 1])) for k in range(M, N))


def gap_lift(n: int) -> int:
    g = P[n + 1] - P[n]
    cr = int(phi[n] != phi[n + 1])
    num = g - 3 * cr - (int(phi[n + 1]) - int(phi[n]))
    assert num % 6 == 0
    return num // 6


def norm_shape(vals):
    vals = np.asarray(vals, float)
    d = np.diff(vals)
    return d / float(d.sum())


def nearest_prime_index(x: float, min_index: int) -> int:
    j = bisect.bisect_left(P, x, lo=min_index)
    cand = []
    if j < len(P):
        cand.append(j)
    if j - 1 >= min_index:
        cand.append(j - 1)
    return min(cand, key=lambda k: abs(math.log(P[k] / x)))


out = {
    "seed": SEED,
    "data": {
        "prime_count": len(P),
        "zero_count": len(gammas),
        "first_zero": gammas[0],
        "last_zero": gammas[-1],
    },
}

# E1 — interval grammar.
transition_ok = 0
for n in range(2, 20000 - 1):
    _ = gap_lift(n)
    transition_ok += 1

random_interval_ok = 0
return_count = 0
return_even_cross = 0
return_oriented_balance = 0
for _ in range(100000):
    M = int(rng.integers(2, 19000))
    L = int(rng.integers(1, min(50, 20000 - M)))
    N = M + L
    K = C = 0
    tr = transword(M, N)
    for n in range(M, N):
        K += gap_lift(n)
        C += int(phi[n] != phi[n + 1])
    rhs = 6 * K + 3 * C + int(phi[N]) - int(phi[M])
    random_interval_ok += int(rhs == P[N] - P[M])
    if sigma[M] == sigma[N]:
        return_count += 1
        return_even_cross += int(C % 2 == 0)
        return_oriented_balance += int(tr.count("15") == tr.count("51"))

taxonomy = []
for L in range(2, 13):
    rr = []
    for M in range(2, 20000 - L):
        N = M + L
        if sigma[M] == sigma[N]:
            rr.append((M, N, word(M, N)))
    taxonomy.append(
        {
            "transitions": L,
            "return_intervals": len(rr),
            "distinct_state_words": len({x[2] for x in rr}),
            "palindrome_fraction": sum(w == w[::-1] for _, _, w in rr) / len(rr),
        }
    )

out["E1_interval_grammar"] = {
    "transition_gap_lift_exact": transition_ok,
    "random_interval_identity_exact": random_interval_ok,
    "random_interval_trials": 100000,
    "return_trials": return_count,
    "return_even_change_count": return_even_cross,
    "return_tau15_eq_tau51": return_oriented_balance,
    "taxonomy": taxonomy,
    "derived_exact_rules": [
        "count(tau15)-count(tau51)=(sigma_M-sigma_N)/2",
        "return sigma_M=sigma_N => count(tau15)=count(tau51) and number_of_changes is even",
        "p_N-p_M=6*sum(k_n)+3*sum(cross_n)+phi_N-phi_M",
    ],
}

# E2 — Chebyshev midpoint interval identity.
logs = np.log(np.asarray(P, float))
theta = np.cumsum(logs)


def E(n: int):
    return (P[n] + P[n + 1]) / 2 - theta[n]


max_local = 0.0
for n in range(2, 19998):
    rhs = ((P[n + 1] - P[n]) + (P[n + 2] - P[n + 1])) / 2 - math.log(P[n + 1])
    max_local = max(max_local, abs((E(n + 1) - E(n)) - rhs))

max_interval = 0.0
for _ in range(20000):
    M = int(rng.integers(2, 19000))
    L = int(rng.integers(1, min(40, 19998 - M)))
    N = M + L
    rhs = sum(
        ((P[n + 1] - P[n]) + (P[n + 2] - P[n + 1])) / 2 - math.log(P[n + 1])
        for n in range(M, N)
    )
    max_interval = max(max_interval, abs((E(N) - E(M)) - rhs))

out["E2_chebyshev_interval"] = {
    "max_local_float_residual": max_local,
    "max_20000_interval_float_residual": max_interval,
    "interpretation": "E_N-E_M is an exact telescoped interval observable assembled from local prime gaps/log weights; repository Round26DF gives its zero-side decomposition pointwise.",
}

# E3 — literal CW contact hypothesis.
canonical = []
span = math.log(11 / 5)
for g in gammas:
    m_est = g * span / math.pi
    k = max(1, round(m_est))
    canonical.append(abs(m_est - k))


def contact_pairs(freqs):
    rec = []
    for g in freqs:
        for M in range(50, 3000, 25):
            for m in (1, 2, 3, 4):
                target = P[M] * math.exp(math.pi * m / g)
                if target > P[-1]:
                    continue
                N = nearest_prime_index(target, M + 1)
                if N <= M:
                    continue
                err = abs(math.log(P[N] / P[M]) - math.pi * m / g)
                w = word(M, N)
                rec.append((err, sigma[M] == sigma[N], w == w[::-1], N - M))
    return rec


true_contacts = contact_pairs(gammas)
medgap = float(np.median(np.diff(gammas)))
jitter = [g + float(rng.uniform(-medgap / 2, medgap / 2)) for g in gammas]
ctrl_contacts = contact_pairs(jitter)


def csum(r):
    return {
        "n": len(r),
        "median_log_error": float(np.median([x[0] for x in r])),
        "return_fraction": float(np.mean([x[1] for x in r])),
        "palindrome_fraction": float(np.mean([x[2] for x in r])),
        "median_index_span": float(np.median([x[3] for x in r])),
    }


out["E3_literal_contact"] = {
    "canonical_5_11": {
        "min_positive_integer_distance": float(min(canonical)),
        "median_positive_integer_distance": float(np.median(canonical)),
        "exact_hits": sum(x < 1e-12 for x in canonical),
    },
    "true_zero_contact_target_pairs": csum(true_contacts),
    "jittered_height_control": csum(ctrl_contacts),
    "verdict": "REJECT literal identification of CW consecutive cosine contacts with rational-prime interval endpoints; no grammar return/palindrome enrichment over matched jitter control.",
}

# E4 — four-member / two-gap scale identifiability.
cand_idx = np.arange(2, 20000)
logcand = np.log(np.asarray([P[k] for k in cand_idx], float))
targets = [10, 50, 100, 500, 1000, 5000]
nearest = []
for i in range(97):
    g1 = gammas[i + 1] - gammas[i]
    g2 = gammas[i + 3] - gammas[i + 2]
    for ti in targets:
        lp = math.log(P[ti])
        mask = cand_idx != ti
        d1 = np.abs(np.exp(1j * g1 * logcand) - cmath.exp(1j * g1 * lp))
        dc = np.abs(np.exp(1j * (g2 - g1) * logcand) - cmath.exp(1j * (g2 - g1) * lp))
        d2 = np.sqrt(
            np.abs(np.exp(1j * g1 * logcand) - cmath.exp(1j * g1 * lp)) ** 2
            + np.abs(np.exp(1j * g2 * logcand) - cmath.exp(1j * g2 * lp)) ** 2
        )
        nearest.append((float(d1[mask].min()), float(dc[mask].min()), float(d2[mask].min())))

a = np.asarray(nearest)
out["E4_four_member_two_gap"] = {
    "tests": len(nearest),
    "target_prime_indices": targets,
    "candidate_prime_count": len(cand_idx),
    "median_nearest_false": {
        "single_gap": float(np.median(a[:, 0])),
        "compressed_gap_difference": float(np.median(a[:, 1])),
        "ordered_two_gap_pair": float(np.median(a[:, 2])),
    },
    "false_aliases_below_1e-5": {
        "single_gap": int((a[:, 0] < 1e-5).sum()),
        "compressed_gap_difference": int((a[:, 1] < 1e-5).sum()),
        "ordered_two_gap_pair": int((a[:, 2] < 1e-5).sum()),
    },
    "verdict": "SUPPORTED as an identifiability aid, not promoted to primary causal hypothesis.",
}

# E5 — normalized prime interval geometry vs normalized zero-gap geometry.
shape_results = []
logP = np.log(np.asarray(P[:10000], float))
for L in range(2, 7):
    zs = np.asarray([norm_shape(gammas[i : i + L + 1]) for i in range(100 - L)])
    pal = []
    allsh = []
    for M in range(2, 8000 - L):
        N = M + L
        sh = norm_shape(logP[M : N + 1])
        allsh.append(sh)
        w = word(M, N)
        if sigma[M] == sigma[N] and w == w[::-1]:
            pal.append(sh)
    pal = np.asarray(pal)
    allsh = np.asarray(allsh)
    dpal = cdist(zs, pal).min(axis=1)
    controls = []
    for _ in range(100):
        ids = rng.choice(len(allsh), size=len(pal), replace=False)
        controls.append(float(np.median(cdist(zs, allsh[ids]).min(axis=1))))
    shape_results.append(
        {
            "transitions": L,
            "pal_return_candidates": len(pal),
            "median_min_distance_pal_return": float(np.median(dpal)),
            "median_random_control_mean": float(np.mean(controls)),
            "control_sd": float(np.std(controls)),
        }
    )

out["E5_normalized_geometry"] = {
    "results": shape_results,
    "verdict": "No systematic evidence that raw normalized zero-gap shapes are the direct affine image of palindromic/return prime log-gap shapes; for L=2..5 selected intervals are worse than equal-size random controls, L=6 neutral/slightly better.",
}

# E6 — oriented interval symmetry and mirror-weight asymmetry.
def orientation_metrics(M: int, N: int, gamma: float):
    tr = transword(M, N)
    L = N - M
    weights = []
    for k in range(M, N):
        pk = float(P[k])
        weights.append(math.log(pk) * pk ** -0.5 * cmath.exp(-1j * gamma * math.log(pk)))
    S15 = sum(v for v, t in zip(weights, tr) if t == "15")
    S51 = sum(v for v, t in zip(weights, tr) if t == "51")
    den = abs(S15) + abs(S51)
    defect = abs(S15 - S51) / (den if den else 1.0)
    pair = []
    for r in range((L + 1) // 2):
        w1 = weights[r]
        w2 = weights[L - 1 - r]
        pair.append(abs(w1 - w2) / ((abs(w1) + abs(w2)) / 2))
    asym = max(pair) if pair else 0.0
    sym = weights[:]
    for r in range((L + 1) // 2):
        j = L - 1 - r
        av = (weights[r] + weights[j]) / 2
        sym[r] = av
        sym[j] = av
    A15 = sum(v for v, t in zip(sym, tr) if t == "15")
    A51 = sum(v for v, t in zip(sym, tr) if t == "51")
    return asym, defect, abs(A15 - A51)


corrs = []
max_symres = 0.0
for gamma in [gammas[0], gammas[1], gammas[9], gammas[49], gammas[99]]:
    vals = []
    for L in range(2, 13):
        for M in range(2, 5000 - L):
            N = M + L
            w = word(M, N)
            tr = transword(M, N)
            if sigma[M] == sigma[N] and w == w[::-1] and (tr.count("15") + tr.count("51")) > 0:
                aa, dd, rr = orientation_metrics(M, N, gamma)
                vals.append((aa, dd))
                max_symres = max(max_symres, rr)
    ar = np.asarray(vals)
    corrs.append(
        {
            "gamma": gamma,
            "samples": len(vals),
            "corr_mirror_asym_vs_oriented_weight_defect": float(np.corrcoef(ar[:, 0], ar[:, 1])[0, 1]),
            "median_mirror_asym": float(np.median(ar[:, 0])),
            "median_weighted_orientation_defect": float(np.median(ar[:, 1])),
        }
    )

out["E6_oriented_interval_symmetry"] = {
    "correlations": corrs,
    "max_residual_after_exact_mirror_symmetrisation": max_symres,
    "exact_combinatorial_identity": "For a palindromic state word, orientation o_{L-1-r}=-o_r; hence sum(o_r w_r)=1/2 sum(o_r (w_r-w_mirror(r))). Mirror-symmetric weights force exact tau15/tau51 weighted balance.",
    "verdict": "SUPPORTED: weighted orientation imbalance is strongly driven by failure of mirror symmetry of the transported weights; exact mirror symmetrisation restores equality to numerical precision.",
}

# E7 — operator commutator.
def comm_norm(R: float, d: float):
    a = R ** (-d)
    b = R**d
    return math.sqrt(2) * abs(b - a)


grid = [-0.2, -0.1, -0.05, -0.02, 0.0, 0.02, 0.05, 0.1, 0.2]
canon = {str(d): comm_norm(11 / 5, d) for d in grid}
zero_count = 0
for _ in range(10000):
    M = int(rng.integers(2, 19000))
    N = M + int(rng.integers(1, 25))
    R = P[N] / P[M]
    d = float(rng.choice([-0.2, -0.1, -0.05, -0.02, 0.02, 0.05, 0.1, 0.2]))
    zero_count += int(comm_norm(R, d) < 1e-14)

out["E7_operator_symmetry"] = {
    "canonical_block_commutator_frobenius": canon,
    "nonzero_d_random_interval_trials": 10000,
    "accidental_zero_commutators": zero_count,
    "exact_formula": "||S T_d - T_d S||_F = sqrt(2)*|R^d-R^(-d)|; for R>1 this vanishes iff d=0.",
    "verdict": "CONFIRMED algebraically/numerically: actual commutation of prime reversal symmetry with reflected radial transport is discriminating; involution/product alone is not.",
}

# E8 — length-two return blocks.
l2 = Counter()
for M in range(2, 20000 - 2):
    N = M + 2
    if sigma[M] == sigma[N]:
        l2[str(word(M, N))] += 1

out["E8_length2_return_blocks"] = {
    "counts": dict(l2),
    "canonical_5_7_11": {
        "states": list(map(int, sigma[2:5])),
        "transitions": list(transword(2, 4)),
        "central_prime": 7,
        "central_state": "split/+1",
    },
    "observation": "Every alternating 3-prime return has one tau15 and one tau51. The canonical [5,7,11] is the inert->split->inert class and the two oriented transitions share the same central split rational prime.",
}

# E9 — interval grammar transported by odd/even floor support.
def floor_survives(n: int, m: int) -> int:
    return int(sigma[n] == 1 or m % 2 == 0)


point_ok = 0
transition_reconstruct_ok = 0
for n in range(2, 20000):
    odd = floor_survives(n, 1)
    even = floor_survives(n, 2)
    point_ok += int((2 * odd - 1) == sigma[n] and even == 1)
for n in range(2, 19999):
    a = 2 * floor_survives(n, 1) - 1
    b = 2 * floor_survives(n + 1, 1) - 1
    transition_reconstruct_ok += int(tau(a, b) == tau(int(sigma[n]), int(sigma[n + 1])))

interval_ok = 0
for _ in range(100000):
    M = int(rng.integers(2, 19000))
    L = int(rng.integers(1, min(50, 20000 - M)))
    N = M + L
    reconstructed = tuple(2 * floor_survives(n, 1) - 1 for n in range(M, N + 1))
    interval_ok += int(reconstructed == word(M, N))

out["E9_floor_support_transports_interval_grammar"] = {
    "point_state_reconstructed": point_ok,
    "point_trials": 19998,
    "transition_labels_reconstructed": transition_reconstruct_ok,
    "transition_trials": 19997,
    "interval_words_reconstructed": interval_ok,
    "interval_trials": 100000,
    "exact_rule": "odd floor support = (1+sigma_n)/2; even floor support = 1. Hence sigma_n=2*support_odd(n)-1 and the entire interval transition word is reconstructible.",
    "verdict": "CONFIRMED: the harmonic tower does transport the complete split/inert interval grammar, but as a parity-dependent support transformation rather than as unchanged labels.",
}

# E10 — raw log-p mirror symmetry.
checked = 0
exact_nontrivial = 0
best_defect = float("inf")
best = None
for L in range(2, 13):
    for M in range(2, 20000 - L):
        N = M + L
        w = word(M, N)
        if sigma[M] == sigma[N] and w == w[::-1]:
            checked += 1
            defects = []
            ok = True
            for r in range(1, (L + 1) // 2):
                lhs = P[M + r] * P[N - r]
                rhs = P[M] * P[N]
                if lhs != rhs:
                    ok = False
                defects.append(abs(math.log(lhs / rhs)))
            if ok and defects:
                exact_nontrivial += 1
            if defects:
                d = max(defects)
                if d < best_defect:
                    best_defect = d
                    best = {
                        "M": M,
                        "N": N,
                        "transitions": L,
                        "primes": P[M : N + 1],
                        "max_log_product_defect": d,
                    }

out["E10_raw_prime_log_mirror"] = {
    "palindromic_return_intervals_checked": checked,
    "exact_nontrivial_log_mirror_intervals": exact_nontrivial,
    "best_near_mirror": best,
    "exact_no_go": "Exact log reflection would require p_{M+r}*p_{N-r}=p_M*p_N. For distinct primes, unique factorization forbids this for a nontrivial interior pair.",
    "verdict": "REJECT raw log-p mirror as the missing symmetry. Any exact symmetry must live in a transformed carrier (orientation/ideal-place/paired weight), not in literal rational-prime log coordinates.",
}

Path("results.json").write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
print(json.dumps(out, indent=2, ensure_ascii=False))
