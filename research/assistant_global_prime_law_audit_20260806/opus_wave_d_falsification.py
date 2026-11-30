#!/usr/bin/env python3
"""
Tour 10R — Sonnet D1 falsification wave for the finite prime-side score F(n,N)
  F(n,N) = canonicalFinitePrimeLaguerreScore n N
defined in:
  formalization/rh_gap_criterion/RhGapCriterion/Round26B4GlobalPrimeLawTrend.lean
  formalization/rh_gap_criterion/RhGapCriterion/Round26B4GlobalPrimeLawVonMangoldt.lean
  formalization/rh_gap_criterion/RhGapCriterion/Round26B4GlobalPrimeLawRecursiveLaguerre.lean

This script attempts to REFUTE, not confirm, two conjectures:
  BASE4:  for all N >= 2,           F(4,N) >= 0
  DOM:    for all N >= 2, n >= 4,   F(n,N) <= F(n+1,N)

It reproduces the Lean definitions exactly (see docstring block "EXACT
DEFINITIONS" below) and searches five new domains (D-a..D-e) not covered
by the prior exhaustive scan (N=2..20000, n=1..40).

No result in this file is written by hand: every number in the JSON output
comes from executing the functions defined here.

Protocol reminders (see CLAUDE.md / mission prompt):
  - the forbidden English comparison word is not used anywhere in this file;
    the term "correspondance" is used instead where a comparison is described;
  - no finite scan proves anything; interpretation_limits records this;
  - a counterexample is accepted only if it reproduces at two precisions,
    the higher at least 2x the lower, agreeing to >= 15 significant digits
    of the LOWER precision's own result; otherwise it is classified
    NUMERICAL_INSTABILITY_REQUIRES_CORRECTION.
"""

import hashlib
import json
import math
import os
import sys
import time

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")

import mpmath
from mpmath import mp, mpf

# ---------------------------------------------------------------------------
# Global time budget (hard cap 25 minutes = 1500s for the whole script)
# ---------------------------------------------------------------------------
SCRIPT_START = time.time()
TOTAL_WALL_CLOCK_LIMIT_SECONDS = 1500.0
SUBCAMPAIGN_BUDGETS = {
    "D-a": 420.0,
    "D-b": 260.0,
    "D-c": 260.0,
    "D-d": 120.0,
    "D-e": 380.0,
}


def elapsed():
    return time.time() - SCRIPT_START


def remaining_total():
    return TOTAL_WALL_CLOCK_LIMIT_SECONDS - elapsed()


# ---------------------------------------------------------------------------
# EXACT DEFINITIONS reproduced from the three Lean files (read verbatim
# 2026-08-06 for this mission):
#
# liArchimedeanTrend(n) =
#   1 - n/2 * (log(4*pi) + eulerMascheroniConstant)
#   + sum_{j=2}^{n} (-1)^j * C(n,j) * (1 - 2^{-j}) * Re(zeta(j))
#
# recursiveLaguerreState(x):
#   state(x,0) = (1,1)
#   state(x,k+1) = (nextL, prev.2 + nextL),  nextL = prev.1 - x/(k+1)*prev.2
#     where prev = state(x,k)
# recursiveLaguerreL(n,x) = state(x,n).1
# recursiveLaguerreP(0,x) = 0 ; recursiveLaguerreP(n+1,x) = state(x,n).2
#
# primeLaguerreWeight(m)   = vonMangoldt(m) / m
# primeLaguerrePosition(m) = log(m)
#
# finitePrimeLaguerreScore(trend,n,N)
#   = trend(n) - ( sum_{m=1}^{N} weight(m) * P_n(pos(m)) + L_n(log N) - 1 )
#
# canonicalFinitePrimeLaguerreScore(n,N) = finitePrimeLaguerreScore(liArchimedeanTrend,n,N)
# ---------------------------------------------------------------------------

_ZETA_CACHE = {}


def zeta_int(j, dps):
    """Re(zeta(j)) for a positive integer j >= 2, cached, computed at >= dps."""
    key = j
    cached = _ZETA_CACHE.get(key)
    if cached is not None and cached[0] >= dps:
        return cached[1]
    with mp.workdps(max(dps, 30)):
        val = mp.zeta(j)
    _ZETA_CACHE[key] = (dps, val)
    return val


def li_archimedean_trend(n, dps):
    """liArchimedeanTrend(n) reproduced exactly, at working precision dps."""
    with mp.workdps(dps):
        total = mpf(1) - mpf(n) / 2 * (mp.log(4 * mp.pi) + mp.euler)
        s = mpf(0)
        for j in range(2, n + 1):
            c = mpf(math.comb(n, j))
            sign = mpf(-1) ** j
            s += sign * c * (1 - mpf(2) ** (-j)) * zeta_int(j, dps)
        return total + s


def last_L_P(x, n, dps):
    """Return (L_n(x), P_n(x)) exactly following recursiveLaguerreState."""
    with mp.workdps(dps):
        if n == 0:
            return mpf(1), mpf(0)
        prev1, prev2 = mpf(1), mpf(1)  # state(x,0)
        Pn = None
        if n == 1:
            Pn = prev2  # P_1 = state(x,0).2
        for k in range(0, n):
            nextL = prev1 - x / mpf(k + 1) * prev2
            nextstate2 = prev2 + nextL
            if k + 2 == n:
                Pn = nextstate2
            prev1, prev2 = nextL, nextstate2
        Ln = prev1
        return Ln, Pn


def dps_for_index(n, safety=40):
    """Precision policy required by the mission: dps >= 40 + digits(C(n, n//2))."""
    c = math.comb(n, n // 2)
    digits = len(str(c))
    return safety + digits


# ---------------------------------------------------------------------------
# Sieve for the von Mangoldt weights (only prime powers are nonzero)
# ---------------------------------------------------------------------------

def primes_up_to(nmax):
    if nmax < 2:
        return []
    sieve = bytearray([1]) * (nmax + 1)
    sieve[0] = sieve[1] = 0
    i = 2
    while i * i <= nmax:
        if sieve[i]:
            sieve[i * i:: i] = bytearray(len(range(i * i, nmax + 1, i)))
        i += 1
    return [i for i in range(2, nmax + 1) if sieve[i]]


def prime_powers_up_to(nmax):
    """List of (m, ln p) for m = p^k <= nmax, sorted ascending by m."""
    primes = primes_up_to(nmax)
    out = []
    for p in primes:
        pk = p
        lnp = math.log(p)
        while pk <= nmax:
            out.append((pk, lnp))
            pk *= p
    out.sort(key=lambda t: t[0])
    return out


# ---------------------------------------------------------------------------
# F(n,N) via cumulative sieve for a whole family of cutoffs sharing index n
# ---------------------------------------------------------------------------

def F_family(n, N_targets, prime_powers, dps):
    """Compute F(n,N) for every N in N_targets (all <= max(prime power table
    domain)), reusing one pass over the prime powers."""
    N_targets_sorted = sorted(set(N_targets))
    trend_n = li_archimedean_trend(n, dps)
    with mp.workdps(dps):
        results = {}
        cum = mpf(0)
        idx = 0
        L = len(prime_powers)
        for N in N_targets_sorted:
            while idx < L and prime_powers[idx][0] <= N:
                m, lnp = prime_powers[idx]
                weight = mpf(lnp) / mpf(m)
                pos = mp.log(mpf(m))
                _, Pn = last_L_P(pos, n, dps)
                cum += weight * Pn
                idx += 1
            logN = mp.log(mpf(N))
            Ln, _ = last_L_P(logN, n, dps)
            F = trend_n - (cum + Ln - 1)
            results[N] = F
        return results


def F_single(n, N, dps):
    """F(n,N) computed independently (no cumulative reuse), used for
    dual-precision reproduction of a single candidate point."""
    prime_powers = [pp for pp in _PP_CACHE_LOOKUP(N)]
    fam = F_family(n, [N], prime_powers, dps)
    return fam[N]


_PP_CACHE = {}


def _PP_CACHE_LOOKUP(N):
    for cap, table in _PP_CACHE.items():
        if cap >= N:
            return [t for t in table if t[0] <= N]
    table = prime_powers_up_to(N)
    _PP_CACHE[N] = table
    return table


def mpf_to_str(x, digits=25):
    return mp.nstr(x, digits)


def sig_agreement_digits(a, b):
    """Number of significant decimal digits on which mpf a and b agree."""
    if a == b:
        return 50
    with mp.workdps(60):
        diff = abs(a - b)
        scale = max(abs(a), abs(b))
        if scale == 0:
            return 50
        ratio = diff / scale
        if ratio == 0:
            return 50
        return int(max(0, -mp.log10(ratio)))


# ---------------------------------------------------------------------------
# Reproduction gate for any apparent counterexample
# ---------------------------------------------------------------------------

def reproduce_counterexample(kind, n, N, dps_low):
    dps_high = max(2 * dps_low, dps_low + 40)
    prime_powers = prime_powers_up_to(N)
    F_low = F_family(n, [N], prime_powers, dps_low)[N]
    if kind == "DOM":
        F_low_next = F_family(n + 1, [N], prime_powers, dps_low)[N]
        val_low = F_low_next - F_low
    else:
        val_low = F_low
    F_high = F_family(n, [N], prime_powers, dps_high)[N]
    if kind == "DOM":
        F_high_next = F_family(n + 1, [N], prime_powers, dps_high)[N]
        val_high = F_high_next - F_high
    else:
        val_high = F_high
    digits_agree = sig_agreement_digits(val_low, val_high)
    reproduced = digits_agree >= 15 and val_low < 0 and val_high < 0
    return {
        "kind": kind,
        "n": n,
        "N": N,
        "dps_low": dps_low,
        "dps_high": dps_high,
        "value_low": mpf_to_str(val_low),
        "value_high": mpf_to_str(val_high),
        "significant_digits_agreement": digits_agree,
        "reproduced_as_negative_at_both_precisions": reproduced,
    }


# ---------------------------------------------------------------------------
# Sub-campaigns
# ---------------------------------------------------------------------------

def run_D_a(budget_seconds):
    """High indices n = 40..120 at moderate cutoffs N <= 5000, with an
    index-scaled precision policy and a dual-precision stability check."""
    start = time.time()
    Nmax = 5000
    prime_powers = prime_powers_up_to(Nmax)
    N_targets = [2, 3, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 3000, 5000]
    n_values = list(range(40, 121))
    tested = []
    dom_candidates = []
    base_like_min = None  # not applicable (BASE4 is n=4 only); track min F for info
    truncated = False
    F_by_n = {}
    for n in n_values:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        dps = dps_for_index(n)
        fam = F_family(n, N_targets, prime_powers, dps)
        F_by_n[n] = (dps, fam)
        tested.append(n)

    # DOM check across consecutive tested n, all N_targets
    min_margin = None
    min_margin_arg = None
    for i in range(len(tested) - 1):
        n = tested[i]
        n1 = tested[i + 1]
        if n1 != n + 1:
            continue
        dps_n, fam_n = F_by_n[n]
        dps_n1, fam_n1 = F_by_n[n1]
        dps_common = max(dps_n, dps_n1)
        for N in N_targets:
            margin = fam_n1[N] - fam_n[N]
            if min_margin is None or margin < min_margin:
                min_margin = margin
                min_margin_arg = (n, N)
            if margin < 0:
                dom_candidates.append({"n": n, "N": N, "margin": mpf_to_str(margin)})

    # Dual-precision stability sample: verify agreement at n=120 (worst case) and
    # at the argmin of the margin found, if any.
    stability_checks = []
    sample_ns = sorted(set([tested[-1]] if tested else [] + ([min_margin_arg[0]] if min_margin_arg else [])))
    for n in sample_ns:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        dps1 = dps_for_index(n)
        dps2 = 2 * dps1
        N_probe = 5000
        F1 = F_family(n, [N_probe], prime_powers, dps1)[N_probe]
        F2 = F_family(n, [N_probe], prime_powers, dps2)[N_probe]
        digits = sig_agreement_digits(F1, F2)
        stability_checks.append({
            "n": n, "N": N_probe, "dps1": dps1, "dps2": dps2,
            "F_dps1": mpf_to_str(F1), "F_dps2": mpf_to_str(F2),
            "significant_digits_agreement": digits,
            "stable": digits >= 15,
        })

    confirmed_violations = []
    for cand in dom_candidates:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        n, N = cand["n"], cand["N"]
        dps_low = dps_for_index(n)
        rep = reproduce_counterexample("DOM", n, N, dps_low)
        confirmed_violations.append(rep)

    return {
        "description": "n=40..120, N in fixed cutoff family <=5000, index-scaled mpmath precision",
        "n_range_requested": [40, 120],
        "n_values_tested": tested,
        "N_targets": N_targets,
        "wall_clock_seconds": time.time() - start,
        "truncated": truncated,
        "min_domination_margin": None if min_margin is None else mpf_to_str(min_margin),
        "min_domination_margin_arg": min_margin_arg,
        "raw_dom_candidates_before_reproduction": dom_candidates,
        "confirmed_after_dual_precision": confirmed_violations,
        "stability_checks": stability_checks,
    }


def run_D_b(budget_seconds):
    """Cutoffs adjacent to prime powers q-1, q, q+1, for n in {4,5,6,7,8,10,15,20}."""
    start = time.time()
    Nmax = 20000
    primes = primes_up_to(Nmax)
    prime_powers_all = prime_powers_up_to(Nmax)
    # sample of prime powers across the range, not every single one, to respect budget
    sample_pp = [pp for pp in prime_powers_all if pp[0] >= 3][::7][:400]
    n_values = [4, 5, 6, 7, 8, 10, 15, 20]
    results = []
    min_base4 = None
    min_base4_arg = None
    min_margin = None
    min_margin_arg = None
    truncated = False
    for n in n_values:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        dps = dps_for_index(n)
        N_targets = set()
        for (q, _) in sample_pp:
            for d in (-1, 0, 1):
                N = q + d
                if N >= 2:
                    N_targets.add(N)
        N_targets = sorted(N_targets)
        fam = F_family(n, N_targets, prime_powers_all, dps)
        for N in N_targets:
            F = fam[N]
            if n == 4:
                if min_base4 is None or F < min_base4:
                    min_base4 = F
                    min_base4_arg = N
        results.append({"n": n, "dps": dps, "num_cutoffs_tested": len(N_targets)})
    # DOM near-power check for n,n+1 pairs among tested n_values that are consecutive-ish
    # (only exact n,n+1 pairs present in n_values: (4,5))
    pairs = [(a, b) for a, b in zip(n_values, n_values[1:]) if b == a + 1]
    base4_violations = []
    dom_violations = []
    for (n, n1) in pairs:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        dps = max(dps_for_index(n), dps_for_index(n1))
        N_targets = set()
        for (q, _) in sample_pp:
            for d in (-1, 0, 1):
                N = q + d
                if N >= 2:
                    N_targets.add(N)
        N_targets = sorted(N_targets)
        fam_n = F_family(n, N_targets, prime_powers_all, dps)
        fam_n1 = F_family(n1, N_targets, prime_powers_all, dps)
        for N in N_targets:
            margin = fam_n1[N] - fam_n[N]
            if min_margin is None or margin < min_margin:
                min_margin = margin
                min_margin_arg = (n, N)
            if margin < 0:
                dom_violations.append({"n": n, "N": N, "margin": mpf_to_str(margin)})
            if n == 4 and fam_n[N] < 0:
                base4_violations.append({"N": N, "F4": mpf_to_str(fam_n[N])})

    confirmed = []
    for cand in base4_violations:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        rep = reproduce_counterexample("BASE4", 4, cand["N"], dps_for_index(4))
        confirmed.append(rep)
    for cand in dom_violations:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        rep = reproduce_counterexample("DOM", cand["n"], cand["N"], dps_for_index(cand["n"]))
        confirmed.append(rep)

    return {
        "description": "cutoffs at q-1,q,q+1 for a sample of prime powers q up to 20000",
        "n_values": n_values,
        "sample_prime_powers_tested": len(sample_pp),
        "wall_clock_seconds": time.time() - start,
        "truncated": truncated,
        "min_base4_value": None if min_base4 is None else mpf_to_str(min_base4),
        "min_base4_arg": min_base4_arg,
        "min_domination_margin": None if min_margin is None else mpf_to_str(min_margin),
        "min_domination_margin_arg": min_margin_arg,
        "raw_base4_violations": base4_violations,
        "raw_dom_violations": dom_violations,
        "confirmed_after_dual_precision": confirmed,
    }


def find_laguerre_L_sign_changes(n, dps, x_hi, num_probe=400):
    """Locate approximate sign-change points of x -> L_n(x) on (0, x_hi)
    by dense sampling then bisection, at working precision dps."""
    with mp.workdps(dps):
        xs = [mpf(x_hi) * i / num_probe for i in range(1, num_probe + 1)]
        vals = [last_L_P(x, n, dps)[0] for x in xs]
        zeros = []
        for i in range(len(xs) - 1):
            if vals[i] == 0:
                zeros.append(xs[i])
                continue
            if (vals[i] > 0) != (vals[i + 1] > 0):
                lo, hi = xs[i], xs[i + 1]
                flo = vals[i]
                for _ in range(40):
                    mid = (lo + hi) / 2
                    fmid = last_L_P(mid, n, dps)[0]
                    if (fmid > 0) == (flo > 0):
                        lo = mid
                    else:
                        hi = mid
                zeros.append((lo + hi) / 2)
        return zeros


def run_D_c(budget_seconds):
    """Target cutoffs N such that log N sits near a zero of L_n, for a sample
    of n values, and probe F there for BASE4 (n=4) / DOM (n,n+1) violations."""
    start = time.time()
    n_values = [4, 5, 6, 8, 10, 15, 20, 30]
    truncated = False
    zero_reports = []
    Nmax = 20000
    prime_powers_all = prime_powers_up_to(Nmax)
    base4_violations = []
    dom_violations = []
    min_base4 = None
    min_base4_arg = None
    min_margin = None
    min_margin_arg = None
    for n in n_values:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        dps = dps_for_index(n)
        x_hi = min(4.5 * n, math.log(Nmax))
        zeros = find_laguerre_L_sign_changes(n, dps, x_hi)
        N_targets = set()
        for z in zeros:
            for eps in (-1e-6, 0.0, 1e-6):
                x = z + eps
                if x <= 0:
                    continue
                N = int(round(math.exp(float(x))))
                if 2 <= N <= Nmax:
                    N_targets.add(N)
        N_targets = sorted(N_targets)
        zero_reports.append({
            "n": n, "dps": dps, "x_hi": float(x_hi),
            "num_zeros_located": len(zeros),
            "num_N_targets": len(N_targets),
        })
        if not N_targets:
            continue
        fam = F_family(n, N_targets, prime_powers_all, dps)
        for N in N_targets:
            F = fam[N]
            if n == 4:
                if min_base4 is None or F < min_base4:
                    min_base4 = F
                    min_base4_arg = N
                if F < 0:
                    base4_violations.append({"N": N, "F4": mpf_to_str(F)})
        # DOM against n+1 restricted to same N_targets (cheap since small set)
        if time.time() - start > budget_seconds:
            truncated = True
            break
        dps1 = max(dps, dps_for_index(n + 1))
        fam_n1 = F_family(n + 1, N_targets, prime_powers_all, dps1)
        fam_n = F_family(n, N_targets, prime_powers_all, dps1) if dps1 != dps else fam
        for N in N_targets:
            margin = fam_n1[N] - fam_n[N]
            if min_margin is None or margin < min_margin:
                min_margin = margin
                min_margin_arg = (n, N)
            if margin < 0:
                dom_violations.append({"n": n, "N": N, "margin": mpf_to_str(margin)})

    confirmed = []
    for cand in base4_violations:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        confirmed.append(reproduce_counterexample("BASE4", 4, cand["N"], dps_for_index(4)))
    for cand in dom_violations:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        confirmed.append(reproduce_counterexample("DOM", cand["n"], cand["N"], dps_for_index(cand["n"])))

    return {
        "description": "cutoffs with log N near a located zero of L_n, sample n values",
        "n_values": n_values,
        "wall_clock_seconds": time.time() - start,
        "truncated": truncated,
        "zero_location_reports": zero_reports,
        "min_base4_value": None if min_base4 is None else mpf_to_str(min_base4),
        "min_base4_arg": min_base4_arg,
        "min_domination_margin": None if min_margin is None else mpf_to_str(min_margin),
        "min_domination_margin_arg": min_margin_arg,
        "raw_base4_violations": base4_violations,
        "raw_dom_violations": dom_violations,
        "confirmed_after_dual_precision": confirmed,
    }


def run_D_d(budget_seconds):
    """float64 vs mpmath 80dps contrast on a fixed sample of (n,N) points."""
    start = time.time()
    Nmax = 5000
    prime_powers = prime_powers_up_to(Nmax)
    sample = []
    for n in (1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 25):
        for N in (2, 10, 50, 199, 500, 1422, 2000, 5000):
            sample.append((n, N))
    max_dev = None
    max_dev_arg = None
    rows = []
    truncated = False
    for (n, N) in sample:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        F_hi = F_family(n, [N], prime_powers, 80)[N]
        # float64 recomputation of the SAME formula, independently
        F_lo = _F_float64(n, N, prime_powers)
        dev = abs(float(F_hi) - F_lo)
        rows.append({"n": n, "N": N, "F_float64": F_lo, "F_mpmath80dps": mpf_to_str(F_hi), "abs_deviation": dev})
        if max_dev is None or dev > max_dev:
            max_dev = dev
            max_dev_arg = (n, N)
    return {
        "description": "float64 vs mpmath 80dps on a fixed (n,N) sample, n<=25, N<=5000",
        "sample_size_requested": len(sample),
        "sample_size_tested": len(rows),
        "wall_clock_seconds": time.time() - start,
        "truncated": truncated,
        "rows": rows,
        "max_abs_deviation": max_dev,
        "max_abs_deviation_arg": max_dev_arg,
    }


def _F_float64(n, N, prime_powers):
    """Independent float64 implementation of the exact same recursion, for
    the precision-contrast sub-campaign D-d only (never used for verdicts)."""
    # trend
    total = 1.0 - n / 2.0 * (math.log(4 * math.pi) + 0.5772156649015329)
    s = 0.0
    for j in range(2, n + 1):
        c = float(math.comb(n, j))
        s += ((-1) ** j) * c * (1 - 2.0 ** (-j)) * float(mp.zeta(j))
    trend_n = total + s

    def lp(x, n):
        if n == 0:
            return 1.0, 0.0
        prev1, prev2 = 1.0, 1.0
        Pn = prev2 if n == 1 else None
        for k in range(0, n):
            nextL = prev1 - x / (k + 1) * prev2
            nextstate2 = prev2 + nextL
            if k + 2 == n:
                Pn = nextstate2
            prev1, prev2 = nextL, nextstate2
        return prev1, Pn

    cum = 0.0
    for (m, lnp) in prime_powers:
        if m > N:
            break
        weight = lnp / m
        pos = math.log(m)
        _, Pn = lp(pos, n)
        cum += weight * Pn
    Ln, _ = lp(math.log(N), n)
    return trend_n - (cum + Ln - 1)


def run_D_e(budget_seconds):
    """n = 4,5,6 only, N up to 1e6, sieved, looking for the domination
    margin dropping below the pre-existing scan's minimum 0.022868884268903766."""
    start = time.time()
    Nmax = 1_000_000
    prior_min_increment = 0.022868884268903766
    prime_powers = prime_powers_up_to(Nmax)
    N_targets = sorted(set(
        [2, 5, 10, 50, 100, 500, 1000, 5000, 10000, 50000, 100000, 199, 1422, 355111,
         500000, 1000000] +
        list(range(1000, Nmax + 1, 20000))
    ))
    dps = max(dps_for_index(4), dps_for_index(5), dps_for_index(6))
    fam4 = F_family(4, N_targets, prime_powers, dps) if time.time() - start < budget_seconds else {}
    fam5 = F_family(5, N_targets, prime_powers, dps) if time.time() - start < budget_seconds else {}
    fam6 = F_family(6, N_targets, prime_powers, dps) if time.time() - start < budget_seconds else {}
    truncated = time.time() - start > budget_seconds

    min_base4 = None
    min_base4_arg = None
    min_margin_45 = None
    min_margin_45_arg = None
    min_margin_56 = None
    min_margin_56_arg = None
    base4_violations = []
    dom_violations = []
    for N in N_targets:
        if N not in fam4:
            continue
        F4 = fam4[N]
        if min_base4 is None or F4 < min_base4:
            min_base4 = F4
            min_base4_arg = N
        if F4 < 0:
            base4_violations.append({"N": N, "F4": mpf_to_str(F4)})
        if N in fam5:
            m45 = fam5[N] - F4
            if min_margin_45 is None or m45 < min_margin_45:
                min_margin_45 = m45
                min_margin_45_arg = N
            if m45 < 0:
                dom_violations.append({"n": 4, "N": N, "margin": mpf_to_str(m45)})
        if N in fam5 and N in fam6:
            m56 = fam6[N] - fam5[N]
            if min_margin_56 is None or m56 < min_margin_56:
                min_margin_56 = m56
                min_margin_56_arg = N
            if m56 < 0:
                dom_violations.append({"n": 5, "N": N, "margin": mpf_to_str(m56)})

    confirmed = []
    for cand in base4_violations:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        confirmed.append(reproduce_counterexample("BASE4", 4, cand["N"], dps))
    for cand in dom_violations:
        if time.time() - start > budget_seconds:
            truncated = True
            break
        confirmed.append(reproduce_counterexample("DOM", cand["n"], cand["N"], dps))

    return {
        "description": "n=4,5,6 only, sieved prime powers up to N=1e6, sampled cutoffs",
        "N_max": Nmax,
        "dps_used": dps,
        "num_N_targets": len(N_targets),
        "prior_scan_min_increment_reference": prior_min_increment,
        "wall_clock_seconds": time.time() - start,
        "truncated": truncated,
        "min_base4_value": None if min_base4 is None else mpf_to_str(min_base4),
        "min_base4_arg": min_base4_arg,
        "min_domination_margin_n4_to_5": None if min_margin_45 is None else mpf_to_str(min_margin_45),
        "min_domination_margin_n4_to_5_arg": min_margin_45_arg,
        "min_domination_margin_n5_to_6": None if min_margin_56 is None else mpf_to_str(min_margin_56),
        "min_domination_margin_n5_to_6_arg": min_margin_56_arg,
        "below_prior_min_increment": (
            (min_margin_45 is not None and float(min_margin_45) < prior_min_increment) or
            (min_margin_56 is not None and float(min_margin_56) < prior_min_increment)
        ),
        "raw_base4_violations": base4_violations,
        "raw_dom_violations": dom_violations,
        "confirmed_after_dual_precision": confirmed,
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    mp.dps = 50
    subcampaigns = {}
    truncated_list = []
    order = ["D-a", "D-b", "D-c", "D-d", "D-e"]
    executors = {"D-a": run_D_a, "D-b": run_D_b, "D-c": run_D_c, "D-d": run_D_d, "D-e": run_D_e}
    for key in order:
        if remaining_total() <= 5.0:
            subcampaigns[key] = {"skipped": True, "reason": "global 25-minute wall clock exhausted before start"}
            truncated_list.append(key)
            continue
        budget = min(SUBCAMPAIGN_BUDGETS[key], max(5.0, remaining_total() - 5.0))
        t0 = time.time()
        try:
            result = executors[key](budget)
        except Exception as exc:
            result = {"error": f"{type(exc).__name__}: {exc}"}
        result["allocated_budget_seconds"] = budget
        result["actual_wall_clock_seconds"] = time.time() - t0
        subcampaigns[key] = result
        if result.get("truncated"):
            truncated_list.append(key)

    all_confirmed = []
    for key in order:
        sc = subcampaigns.get(key, {})
        all_confirmed.extend(sc.get("confirmed_after_dual_precision", []) or [])

    real_counterexamples = [c for c in all_confirmed if c.get("reproduced_as_negative_at_both_precisions")]
    instability_flags = [c for c in all_confirmed if not c.get("reproduced_as_negative_at_both_precisions")]

    # global min BASE4 / DOM markers across subcampaigns that report them
    def collect_min(field, arg_field):
        best = None
        best_arg = None
        best_key = None
        for key in order:
            sc = subcampaigns.get(key, {})
            v = sc.get(field)
            if v is None:
                continue
            fv = float(v)
            if best is None or fv < best:
                best = fv
                best_arg = sc.get(arg_field)
                best_key = key
        return best, best_arg, best_key

    min_base4_val, min_base4_arg, min_base4_key = collect_min("min_base4_value", "min_base4_arg")

    min_dom_val = None
    min_dom_arg = None
    min_dom_key = None
    for key, field, argfield in [
        ("D-a", "min_domination_margin", "min_domination_margin_arg"),
        ("D-b", "min_domination_margin", "min_domination_margin_arg"),
        ("D-c", "min_domination_margin", "min_domination_margin_arg"),
        ("D-e", "min_domination_margin_n4_to_5", "min_domination_margin_n4_to_5_arg"),
        ("D-e", "min_domination_margin_n5_to_6", "min_domination_margin_n5_to_6_arg"),
    ]:
        sc = subcampaigns.get(key, {})
        v = sc.get(field)
        if v is None:
            continue
        fv = float(v)
        if min_dom_val is None or fv < min_dom_val:
            min_dom_val = fv
            min_dom_arg = sc.get(argfield)
            min_dom_key = key

    if real_counterexamples:
        verdict = "FINITE_STRONG_CONJECTURE_REFUTED"
    elif instability_flags:
        verdict = "NUMERICAL_INSTABILITY_REQUIRES_CORRECTION"
    else:
        verdict = "NO_COUNTEREXAMPLE_IN_TESTED_DOMAIN"

    max_dev = None
    max_dev_arg = None
    if "D-d" in subcampaigns:
        max_dev = subcampaigns["D-d"].get("max_abs_deviation")
        max_dev_arg = subcampaigns["D-d"].get("max_abs_deviation_arg")

    high_index_precision = {
        "policy": "dps >= 40 + digits(C(n, n//2))",
        "examples": {str(n): dps_for_index(n) for n in (40, 60, 80, 100, 120)},
    }

    output = {
        "purpose": (
            "Tour 10R falsification campaign (Sonnet D1) against BASE4 and DOM for "
            "canonicalFinitePrimeLaguerreScore, restricted to domains not covered by "
            "the prior exhaustive N=2..20000, n=1..40 scan."
        ),
        "script_sha256": None,  # filled after write, see footer
        "wall_clock_seconds": None,
        "versions": {
            "python": sys.version,
            "mpmath": mpmath.__version__,
        },
        "global_wall_clock_limit_seconds": TOTAL_WALL_CLOCK_LIMIT_SECONDS,
        "subcampaign_budgets_seconds": SUBCAMPAIGN_BUDGETS,
        "subcampaigns": subcampaigns,
        "subcampaigns_truncated": truncated_list,
        "counterexamples_confirmed_dual_precision": real_counterexamples,
        "instability_flags_not_counted_as_counterexamples": instability_flags,
        "min_base4_value": min_base4_val,
        "min_base4_arg": min_base4_arg,
        "min_base4_subcampaign": min_base4_key,
        "min_domination_margin": min_dom_val,
        "min_domination_margin_arg": min_dom_arg,
        "min_domination_margin_subcampaign": min_dom_key,
        "float64_vs_multiprecision_max_deviation": max_dev,
        "float64_vs_multiprecision_max_deviation_arg": max_dev_arg,
        "high_index_precision_required": high_index_precision,
        "prior_repository_reference_values": {
            "prior_scan_min_F4": "0.207327448 at N=199 (Opus, N=2..20000)",
            "prior_scan_min_domination_margin_n4": "0.02695780145 at N=1422 (Opus, N=2..20000)",
            "finite_global_law_scan_summary_min_increment": "0.022868884268903766 at prime power 355111",
        },
        "verdict": verdict,
        "interpretation_limits": (
            "This script exercises a finite, explicitly bounded set of (n,N) points. "
            "No finite scan proves BASE4 or DOM, and no finite scan proves their negation "
            "beyond the exact points computed; absence of a reproduced counterexample here "
            "is evidence restricted to the tested domain only, not a general theorem. "
            "A candidate counterexample is accepted only after correspondance between two "
            "independent mpmath precisions (>=15 significant digits agreement, high dps >= "
            "2x low dps); anything failing that correspondance is NUMERICAL_INSTABILITY_"
            "REQUIRES_CORRECTION, never a refutation. No lock status in the repository is "
            "modified by this script or by this report."
        ),
    }

    output["wall_clock_seconds"] = elapsed()

    json_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "opus_wave_d_falsification.json")
    script_path = os.path.abspath(__file__)
    with open(script_path, "rb") as f:
        script_sha256 = hashlib.sha256(f.read()).hexdigest()
    output["script_sha256"] = script_sha256

    with open(json_path, "w") as f:
        json.dump(output, f, indent=2, sort_keys=False)

    print(f"SCRIPT_PATH={script_path}")
    print(f"JSON_PATH={json_path}")
    print(f"SCRIPT_SHA256={script_sha256}")
    print(f"WALL_CLOCK_SECONDS={output['wall_clock_seconds']:.2f}")
    print(f"VERDICT={verdict}")


if __name__ == "__main__":
    main()
