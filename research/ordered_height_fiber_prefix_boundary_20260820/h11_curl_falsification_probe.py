#!/usr/bin/env python3
"""Numerical falsification probe for H11 (MIXED_HEIGHT_FIBER_PRIME_RECTANGLE_CIRCULATION).

Purely numeric. Proves nothing and is not used in any Lean proof. Its only purpose
is to try to falsify a naive universal law "mixedRowColumnCurl = 0" before anyone is
tempted to assume it in Lean.

Reproduces, on real prime data, the exact objects certified in
Round27KMixedRowColumnCurl.lean:

    zeroPrimeStepContribution(rho, n, k)
        = nontrivialZeroResidueTerm(p(n+k+1), rho) - nontrivialZeroResidueTerm(p(n+k), rho)
        = -(p(n+k+1)**rho / rho - p(n+k)**rho / rho)      [multiplicity = 1, Perron.f(x,s) = x**s/s]

    sourceRowDifference(rho, sigma, n, k) = zeroPrimeStepContribution(rho,n,k)
                                             - zeroPrimeStepContribution(sigma,n,k)

    mixedRowColumnCurl(rho, sigma, n, k)  = zPSC(rho,n,k) + zPSC(sigma,n,k+1)
                                             - zPSC(rho,n,k+1) - zPSC(sigma,n,k)

rho = beta + i*gamma with gamma taken from real nontrivial zeta zero heights
(mpmath.zetazero), beta swept over the betas required by the corrective prompt
(including off-line values, since this is a falsification probe, not a proof).
sigma = reflectConjZero(rho) = 1 - conj(rho) = (1-beta) + i*gamma.

n ranges over real prime columns (gnat(n) = p(n+1) - p(n) built from the real prime
sequence), split by change family (gnat(n) % 6 in {2,4}) vs family 0 (gnat(n) % 6
not in {2,4}).
"""
import json
import math
import sys

import mpmath as mp

mp.mp.dps = 30

BETAS = [mp.mpf("0.5"), mp.mpf("0.49"), mp.mpf("0.4"), mp.mpf("0.25"),
         mp.mpf("0.6"), mp.mpf("0.75")]
NUM_HEIGHTS = 40          # distinct true zero heights (gamma) drawn from mpmath.zetazero
NUM_BLOCKS_PER_FAMILY = 130  # real prime columns per family, per height/beta combo
                             # 40 heights * 130 blocks * 2 families ~= 10400 >= 5000 required


def sieve_primes(limit: int) -> list[int]:
    is_comp = bytearray(limit + 1)
    primes = []
    for i in range(2, limit + 1):
        if not is_comp[i]:
            primes.append(i)
            for j in range(i * i, limit + 1, i):
                is_comp[j] = 1
    return primes


def zero_prime_step_contribution(rho: mp.mpc, xk1: int, xk: int) -> mp.mpc:
    return -(mp.mpc(xk1) ** rho / rho - mp.mpc(xk) ** rho / rho)


def run() -> dict:
    primes = sieve_primes(2_000_003)
    gnat = [primes[i + 1] - primes[i] for i in range(len(primes) - 1)]

    family24_n = [n for n in range(2, len(gnat) - 1) if gnat[n] % 6 in (2, 4)]
    family0_n = [n for n in range(2, len(gnat) - 1) if gnat[n] % 6 not in (2, 4)]

    heights = [mp.im(mp.zetazero(i)) for i in range(1, NUM_HEIGHTS + 1)]

    results = {}
    total_blocks = 0
    for beta in BETAS:
        beta_key = mp.nstr(beta, 4)
        results[beta_key] = {}
        for fam_name, fam_ns in (("family_2_4", family24_n), ("family_0", family0_n)):
            ratios = []
            abs_curls = []
            abs_diffs_k = []
            abs_diffs_k1 = []
            count = 0
            for gamma in heights:
                rho = beta + gamma * mp.j
                sigma = (1 - beta) + gamma * mp.j  # reflectConjZero(rho) = 1 - conj(rho)
                step = max(1, len(fam_ns) // NUM_BLOCKS_PER_FAMILY)
                for n in fam_ns[::step][:NUM_BLOCKS_PER_FAMILY]:
                    pk, pk1, pk2 = primes[n], primes[n + 1], primes[n + 2]
                    zr_k = zero_prime_step_contribution(rho, pk1, pk)
                    zr_k1 = zero_prime_step_contribution(rho, pk2, pk1)
                    zs_k = zero_prime_step_contribution(sigma, pk1, pk)
                    zs_k1 = zero_prime_step_contribution(sigma, pk2, pk1)
                    diff_k = zr_k - zs_k
                    diff_k1 = zr_k1 - zs_k1
                    curl = diff_k - diff_k1
                    denom = max(abs(diff_k), abs(diff_k1))
                    ratio = abs(curl) / denom if denom != 0 else mp.mpf("nan")
                    ratios.append(float(ratio))
                    abs_curls.append(float(abs(curl)))
                    abs_diffs_k.append(float(abs(diff_k)))
                    abs_diffs_k1.append(float(abs(diff_k1)))
                    count += 1
            total_blocks += count
            zero_curl_count = sum(1 for c in abs_curls if c < 1e-12)
            results[beta_key][fam_name] = {
                "n_blocks": count,
                "min_ratio": min(ratios) if ratios else None,
                "max_ratio": max(ratios) if ratios else None,
                "mean_ratio": sum(ratios) / len(ratios) if ratios else None,
                "min_abs_curl": min(abs_curls) if abs_curls else None,
                "max_abs_curl": max(abs_curls) if abs_curls else None,
                "mean_abs_curl": sum(abs_curls) / len(abs_curls) if abs_curls else None,
                "min_abs_rowDiff_k": min(abs_diffs_k) if abs_diffs_k else None,
                "min_abs_rowDiff_k1": min(abs_diffs_k1) if abs_diffs_k1 else None,
                "zero_curl_count": zero_curl_count,
            }
            print(f"beta={beta_key} {fam_name}: n={count} "
                  f"mean|curl|={results[beta_key][fam_name]['mean_abs_curl']:.6g} "
                  f"min|curl|={results[beta_key][fam_name]['min_abs_curl']:.6g} "
                  f"mean_ratio={results[beta_key][fam_name]['mean_ratio']:.6g} "
                  f"zero_curl_count={zero_curl_count}",
                  file=sys.stderr)

    summary = {
        "total_blocks_tested": total_blocks,
        "betas": [mp.nstr(b, 4) for b in BETAS],
        "num_heights": NUM_HEIGHTS,
        "results": results,
    }
    return summary


if __name__ == "__main__":
    out = run()
    print(json.dumps(out, indent=2))
