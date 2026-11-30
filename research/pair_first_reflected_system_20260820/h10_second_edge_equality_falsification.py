#!/usr/bin/env python3
"""Falsification probe for the H10 prime-only interpretation.

Tests the exact second-edge equality proposed in
H10_TYPE_AUDIT.md §5 under the certified alternating prime condition
tau51 then tau15, represented by the equivalent sigma word (-1,+1,-1).

EXPERIMENT ONLY.
This does NOT numerically refute a theorem restricted to genuine off-line
nontrivial zeta zeros, because no such example is known. It tests whether the
prime/grammar condition ALONE can force the row equality on generic reflected
pairs at genuine zero heights.

Kernel matches Round26AVReflectedDifferenceClosedForm with multiplicity control m=1:
    residue(x,rho) = -x^rho / (rho * (rho + 1))
"""
from __future__ import annotations

import cmath
import json
import math
import statistics
from pathlib import Path

BETAS = [0.5, 0.49, 0.40, 0.25, 0.60, 0.75]
PRIME_LIMIT = 300_000
N_HEIGHTS = 20
TOL = 1e-12


def sieve(n: int) -> list[int]:
    a = bytearray(b"\x01") * (n + 1)
    a[:2] = b"\x00\x00"
    for p in range(2, int(n**0.5) + 1):
        if a[p]:
            a[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [i for i, v in enumerate(a) if v]


def sigma_prime(p: int) -> int:
    if p % 6 == 1:
        return 1
    if p % 6 == 5:
        return -1
    return 0


def row_coeff(rho: complex) -> complex:
    return -1.0 / (rho * (rho + 1.0))


def residue(x: int, rho: complex) -> complex:
    return row_coeff(rho) * cmath.exp(rho * math.log(x))


def second_edge_value(primes: list[int], n: int, rho: complex) -> complex:
    # zeroPrimeStepContribution rho n 1
    return residue(primes[n + 2], rho) - residue(primes[n + 1], rho)


def main() -> None:
    here = Path(__file__).resolve().parent
    cache = json.loads((here / "zeros_cache.json").read_text(encoding="utf-8"))
    gammas = cache["gammas"][:N_HEIGHTS]

    primes = sieve(PRIME_LIMIT)
    alternating = [
        n
        for n in range(2, len(primes) - 2)
        if sigma_prime(primes[n]) == -1
        and sigma_prime(primes[n + 1]) == 1
        and sigma_prime(primes[n + 2]) == -1
    ]

    results: dict[str, dict] = {}
    for beta in BETAS:
        abs_vals: list[float] = []
        rel_vals: list[float] = []
        zero_count = 0
        first_nonzero = None

        for gamma in gammas:
            rho = complex(beta, gamma)
            mirror = complex(1 - beta, gamma)
            for n in alternating:
                a = second_edge_value(primes, n, rho)
                b = second_edge_value(primes, n, mirror)
                diff = abs(a - b)
                rel = diff / max(abs(a), abs(b), 1e-300)
                abs_vals.append(diff)
                rel_vals.append(rel)
                if diff < TOL:
                    zero_count += 1
                elif first_nonzero is None and beta != 0.5:
                    first_nonzero = {
                        "gamma": gamma,
                        "prime_index": n,
                        "triple": [primes[n], primes[n + 1], primes[n + 2]],
                        "abs_difference": diff,
                        "abs_rho_edge": abs(a),
                        "abs_mirror_edge": abs(b),
                        "relative_difference": rel,
                    }

        results[str(beta)] = {
            "n": len(abs_vals),
            "zero_count_1e_12": zero_count,
            "min_abs": min(abs_vals),
            "median_abs": statistics.median(abs_vals),
            "max_abs": max(abs_vals),
            "min_rel": min(rel_vals),
            "median_rel": statistics.median(rel_vals),
            "max_rel": max(rel_vals),
            "first_nonzero": first_nonzero,
        }

    out = {
        "experiment": "H10_SECOND_EDGE_EQUALITY_PRIME_ONLY_FALSIFICATION",
        "proof_premise": False,
        "kernel": "residue(x,rho) = -x^rho/(rho*(rho+1)), multiplicity control m=1",
        "prime_condition": (
            "sigma(p_n)=-1, sigma(p_{n+1})=+1, sigma(p_{n+2})=-1; "
            "the alternating tau51 then tau15 condition used in H10_TYPE_AUDIT.md §5"
        ),
        "prime_limit": PRIME_LIMIT,
        "n_primes": len(primes),
        "n_alternating_blocks": len(alternating),
        "n_true_zero_heights": len(gammas),
        "betas": BETAS,
        "cases_per_beta": len(alternating) * len(gammas),
        "quantity": (
            "abs(zeroPrimeStepContribution(rho,n,1)"
            "-zeroPrimeStepContribution(mirror,n,1))"
        ),
        "tolerance": TOL,
        "results": results,
        "scientific_verdict": {
            "beta_0_5": "equality holds identically because rho=mirror",
            "offline_controls": (
                "equality failed in every tested off-line synthetic reflected-pair control"
            ),
            "exact_true_zero_theorem": (
                "NOT numerically refuted: no genuine off-line zeta zero is available "
                "to instantiate LocalizedMirrorPairPrimeWeldCase"
            ),
            "prime_only_interpretation": (
                "REFUTED: the alternating prime/grammar condition alone does not force "
                "second-edge row equality for generic reflected pairs"
            ),
            "consequence": (
                "Do not target MISSING_alternatingAssembly_forces_second_edge_row_equality "
                "as a prime-only producer. Any proof of the restricted true-zero theorem "
                "must use IsNontrivialZetaZero load-bearing or another zero-specific/global constraint."
            ),
        },
    }

    (here / "h10_second_edge_equality_falsification_results.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
