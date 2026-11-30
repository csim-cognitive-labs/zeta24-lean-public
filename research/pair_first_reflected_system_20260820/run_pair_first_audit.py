#!/usr/bin/env python3
"""
Pair-first RH falsification / structure probe.

This is an EXPERIMENT ONLY. It proves nothing and is not a Lean premise.

Key rule:
  An off-critical true zero is never represented by a single synthetic row.
  The experimental unit is always
      rho   = beta + i*gamma
      sigma = 1 - beta + i*gamma = reflectConjZero(rho)
  at the SAME height gamma.

The script deliberately does NOT assume that the perturbation must be carried
by the prime grammar. Grammar/family labels are used only for stratification.

Exact numerical kernel mirrored from the current Lean identity
Round26AVReflectedDifferenceClosedForm:
    reflectedRowCoeff(rho) = -1 / (rho * (rho + 1))       [multiplicity=1 control]
    residue(x,rho)         = reflectedRowCoeff(rho) * x**rho

For multiplicity m, both mirror rows receive the same multiplicity and all
row-difference amplitudes scale accordingly; zero/nonzero classifications used
here are unchanged. No simplicity claim enters a proof.
"""
from __future__ import annotations

import cmath
import json
import math
import statistics
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 40
BETAS = [0.5, 0.49, 0.40, 0.25, 0.60, 0.75]
OFF_BETAS = [0.49, 0.40, 0.25, 0.60, 0.75]
N_HEIGHTS = 20
PRIME_LIMIT = 300_000
N_COLUMNS = 100
N_PIVOT_BLOCKS = 1000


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


def residue(x: float, rho: complex) -> complex:
    return row_coeff(rho) * cmath.exp(rho * math.log(x))


def zpsc(rho: complex, x1: int, x0: int) -> complex:
    return residue(x1, rho) - residue(x0, rho)


def tower_character(P: float, rho: complex) -> complex:
    return cmath.exp(-(rho - 0.5) * math.log(P))


def edge_cocycle(P0: float, P1: float, rho: complex) -> complex:
    return tower_character(P1, rho) / tower_character(P0, rho)


def pair_diff_norm_sq(x: float, beta: float, gamma: float) -> float:
    rho = complex(beta, gamma)
    mirror = complex(1.0 - beta, gamma)
    return abs(residue(x, rho) - residue(x, mirror)) ** 2


def divided_curvature(xs, ys) -> float:
    x0, x1, x2 = xs
    y0, y1, y2 = ys
    return (y2 - y1) / (x2 - x1) - (y1 - y0) / (x1 - x0)


# Same demodulation logic as the historical Round-6 instrument,
# but applied to the COMPLETE mirror pair instead of one branch.
U_MIN, U_MAX = math.log(1e4), math.log(1e8)
NU = 2**14
UG = np.linspace(U_MIN, U_MAX, NU)
W_WIDTH = 6.0
N_WGRID = 4096
N_UCENTERS = 40
VGRID = np.linspace(-W_WIDTH / 2.0, W_WIDTH / 2.0, N_WGRID)
DV = VGRID[1] - VGRID[0]
WV = 0.5 * (1.0 + np.cos(2.0 * math.pi * VGRID / W_WIDTH))
U_CENTERS = np.linspace(
    U_MIN + W_WIDTH / 2.0 + 0.1,
    U_MAX - W_WIDTH / 2.0 - 0.1,
    N_UCENTERS,
)


def estimate_slope(F: np.ndarray, tau: float) -> float:
    Wc = []
    for U in U_CENTERS:
        Fv = np.interp(U + VGRID, UG, F)
        Wc.append(complex(np.sum(Fv * WV * np.exp(-1j * tau * VGRID)) * DV))
    Wc = np.asarray(Wc)
    A = np.column_stack([np.ones(len(U_CENTERS)), U_CENTERS])
    coef, *_ = np.linalg.lstsq(
        A, np.log(np.maximum(np.abs(Wc), 1e-30)), rcond=None
    )
    return float(coef[1])


def normalized_single_signal(beta: float, gamma: float) -> np.ndarray:
    rho = complex(beta, gamma)
    d = beta - 0.5
    z = row_coeff(rho) * np.exp((d + 1j * gamma) * UG)
    return 2.0 * np.real(z)


def normalized_pair_signal(beta: float, gamma: float) -> np.ndarray:
    rho = complex(beta, gamma)
    mirror = complex(1.0 - beta, gamma)
    d = beta - 0.5
    # Full positive-height mirror pair, together with their conjugates through 2 Re(...).
    z = (
        row_coeff(rho) * np.exp((d + 1j * gamma) * UG)
        + row_coeff(mirror) * np.exp((-d + 1j * gamma) * UG)
    )
    return 2.0 * np.real(z)


def main() -> None:
    primes = sieve(PRIME_LIMIT)
    sig = [sigma_prime(p) for p in primes]
    gaps = [primes[i + 1] - primes[i] for i in range(len(primes) - 1)]
    heights = [float(mp.im(mp.zetazero(i))) for i in range(1, N_HEIGHTS + 1)]

    family24 = [n for n in range(2, len(gaps) - 1) if gaps[n] % 6 in (2, 4)]
    family0 = [n for n in range(2, len(gaps) - 1) if gaps[n] % 6 not in (2, 4)]

    alternating = []
    constant = []
    for n in range(2, len(primes) - 2):
        s0, s1, s2 = sig[n], sig[n + 1], sig[n + 2]
        if s0 in (-1, 1) and s2 == s0 and s1 in (-1, 1):
            (alternating if s1 == -s0 else constant).append(n)

    result = {
        "classification": {
            "proof_premise": False,
            "experimental_unit": (
                "rho + reflectConjZero(rho), same height, identities kept separate"
            ),
            "grammar_required": False,
            "multiplicity_control": (
                "numeric m=1 only; pair zero/nonzero classifications scale with common multiplicity"
            ),
        },
        "dataset": {
            "prime_limit": PRIME_LIMIT,
            "prime_count": len(primes),
            "last_prime": primes[-1],
            "n_true_zero_heights": len(heights),
            "first_gamma": heights[0],
            "last_gamma": heights[-1],
            "alternating_return_blocks_available": len(alternating),
            "constant_return_blocks_available": len(constant),
        },
    }

    # A. Historical Round-6 scope correction: single branch vs full pair.
    gamma_star = 27.5
    slope_rows = []
    for delta in (0.02, 0.05, 0.10, 0.20):
        beta = 0.5 + delta
        single = estimate_slope(normalized_single_signal(beta, gamma_star), gamma_star)
        pair = estimate_slope(normalized_pair_signal(beta, gamma_star), gamma_star)
        slope_rows.append(
            {
                "delta": delta,
                "single_branch_slope": single,
                "full_pair_slope": pair,
                "pair_over_single": pair / single if single else None,
            }
        )
    result["A_round6_pair_scope"] = {
        "question": (
            "Does a single injected off-line row reproduce the dynamics of the required mirror pair?"
        ),
        "rows": slope_rows,
        "verdict": (
            "NO_FOR_SMALL_DELTA__SINGLE_BRANCH_IS_INSTRUMENT_CONTROL_NOT_FULL_PAIR_MODEL"
        ),
    }

    # B. Pivot + pair: both members transported to same central prime.
    max_incidence_error = 0.0
    max_pair_ratio_error = 0.0
    max_pair_ratio_imag = 0.0
    tested = 0
    for beta in OFF_BETAS:
        d = beta - 0.5
        for gamma in heights:
            rho = complex(beta, gamma)
            mirror = complex(1 - beta, gamma)
            for n in alternating[:N_PIVOT_BLOCKS]:
                p0, p1, p2 = primes[n], primes[n + 1], primes[n + 2]
                q0 = tower_character(p0, rho)
                q1 = tower_character(p1, rho)
                q2 = tower_character(p2, rho)
                k0 = edge_cocycle(p0, p1, rho)
                k1 = edge_cocycle(p1, p2, rho)
                max_incidence_error = max(
                    max_incidence_error, abs(q0 * k0 - q1), abs(q2 / k1 - q1)
                )
                ratio = tower_character(p1, rho) / tower_character(p1, mirror)
                expected = p1 ** (-2 * d)
                max_pair_ratio_error = max(
                    max_pair_ratio_error, abs(ratio - expected)
                )
                max_pair_ratio_imag = max(max_pair_ratio_imag, abs(ratio.imag))
                tested += 1
    result["B_pivot_pair"] = {
        "cases": tested,
        "max_member_incidence_residual": max_incidence_error,
        "max_pair_ratio_vs_pivot_power_residual": max_pair_ratio_error,
        "max_pair_ratio_imag_part": max_pair_ratio_imag,
        "verdict": (
            "PAIR_IDENTITY_PRESERVED_AT_SAME_REAL_PIVOT__GENERIC_IDENTITY_NOT_YET_CONTRADICTION"
        ),
    }

    # C. 1 / 2 / 4 consecutive transitions: no grammar assumption, just pair transport.
    length_stats = {}
    starts = alternating[: min(1000, len(alternating))]
    for L in (1, 2, 4):
        max_member_tel = 0.0
        max_pair_tel = 0.0
        cases = 0
        for beta in OFF_BETAS:
            d = beta - 0.5
            for gamma in heights:
                rho = complex(beta, gamma)
                mirror = complex(1 - beta, gamma)
                for n in starts:
                    if n + L >= len(primes):
                        continue
                    prod_r = 1 + 0j
                    prod_m = 1 + 0j
                    for j in range(L):
                        prod_r *= edge_cocycle(primes[n + j], primes[n + j + 1], rho)
                        prod_m *= edge_cocycle(
                            primes[n + j], primes[n + j + 1], mirror
                        )
                    direct_r = tower_character(primes[n + L], rho) / tower_character(
                        primes[n], rho
                    )
                    pair_ratio = prod_r / prod_m
                    expected_pair = (primes[n + L] / primes[n]) ** (-2 * d)
                    max_member_tel = max(max_member_tel, abs(prod_r - direct_r))
                    max_pair_tel = max(max_pair_tel, abs(pair_ratio - expected_pair))
                    cases += 1
        length_stats[str(L)] = {
            "cases": cases,
            "max_member_telescoping_residual": max_member_tel,
            "max_pair_radial_transport_residual": max_pair_tel,
        }
    result["C_multistep_pair_transport"] = {
        "lengths": length_stats,
        "verdict": (
            "PAIR_IMBALANCE_PERSISTS_AND_TELESCOPES_OVER_1_2_4_STEPS__GENERIC_IDENTITY"
        ),
    }

    # D. Corrected H11, exact current Perron coefficient rho(rho+1).
    h11 = {}
    for beta in BETAS:
        h11[str(beta)] = {}
        for name, ns in (("family_2_4", family24), ("family_0", family0)):
            selected = ns[:: max(1, len(ns) // N_COLUMNS)][:N_COLUMNS]
            vals = []
            for gamma in heights:
                rho = complex(beta, gamma)
                mirror = complex(1 - beta, gamma)
                for n in selected:
                    dr0 = zpsc(rho, primes[n + 1], primes[n]) - zpsc(
                        mirror, primes[n + 1], primes[n]
                    )
                    dr1 = zpsc(rho, primes[n + 2], primes[n + 1]) - zpsc(
                        mirror, primes[n + 2], primes[n + 1]
                    )
                    vals.append(abs(dr0 - dr1))
            h11[str(beta)][name] = {
                "n": len(vals),
                "min_abs_curl": min(vals),
                "mean_abs_curl": statistics.mean(vals),
                "zero_count_1e_12": sum(v < 1e-12 for v in vals),
            }
    result["D_h11_corrected_kernel"] = {
        "results": h11,
        "verdict": (
            "OLD_AMPLITUDES_SUPERSEDED__QUALITATIVE_ZERO_NONZERO_VERDICT_SURVIVES"
        ),
    }

    # E. Pair residue profile around a real prime pivot, with nonuniform divided difference.
    # This does NOT assert a prime law; it asks what the complete pair itself does.
    curv = {}
    for group_name, inds in (
        ("alternating", alternating[:N_PIVOT_BLOCKS]),
        ("constant", constant[:N_PIVOT_BLOCKS]),
    ):
        curv[group_name] = {}
        for beta in BETAS:
            vals = []
            for gamma in heights:
                for n in inds:
                    xs = (primes[n], primes[n + 1], primes[n + 2])
                    ys = tuple(pair_diff_norm_sq(x, beta, gamma) for x in xs)
                    vals.append(divided_curvature(xs, ys))
            tol = 1e-15
            curv[group_name][str(beta)] = {
                "n": len(vals),
                "positive": sum(v > tol for v in vals),
                "negative": sum(v < -tol for v in vals),
                "near_zero": sum(abs(v) <= tol for v in vals),
                "min": min(vals),
                "max": max(vals),
            }
    result["E_pair_pivot_divided_curvature"] = {
        "definition": (
            "slope_right(||D||^2)-slope_left(||D||^2) on [p_n,p_n+1,p_n+2]"
        ),
        "results": curv,
        "verdict": (
            "STRONG_NUMERIC_PAIR_CURVATURE_SIGNAL__MUST_BE_CLASSIFIED_GENERIC_VS_TRUE_ZERO_BEFORE_PROMOTION"
        ),
    }

    Path(__file__).with_name("pair_first_results.json").write_text(
        json.dumps(result, indent=2, sort_keys=True), encoding="utf-8"
    )
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
