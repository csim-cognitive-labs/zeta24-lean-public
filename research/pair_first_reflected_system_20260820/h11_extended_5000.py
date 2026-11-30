#!/usr/bin/env python3
"""H11 corrected-kernel replay at full protocol scale: >=5000 cases per
(beta, family) as specified by CLAUDE.md section 5 / the correction mandate,
completing the 2000-case replay already published in pair_first_results.json.

EXPERIMENT ONLY. Kernel matches the current Lean Perron residue term exactly:
  rowCoeff(rho) = -1/(rho*(rho+1))
  residue(x,rho) = rowCoeff(rho) * x^rho
"""
from __future__ import annotations

import cmath
import json
import math
import statistics
from pathlib import Path

import mpmath as mp

mp.mp.dps = 30
BETAS = [0.5, 0.49, 0.40, 0.25, 0.60, 0.75]
N_HEIGHTS = 50           # up from 20 to reach >=5000 per (beta,family) at N_COLUMNS=100
N_COLUMNS = 100
PRIME_LIMIT = 800_000


def sieve(n: int) -> list[int]:
    a = bytearray(b"\x01") * (n + 1)
    a[:2] = b"\x00\x00"
    for p in range(2, int(n**0.5) + 1):
        if a[p]:
            a[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [i for i, v in enumerate(a) if v]


def row_coeff(rho: complex) -> complex:
    return -1.0 / (rho * (rho + 1.0))


def zpsc(rho: complex, x1: int, x0: int) -> complex:
    return row_coeff(rho) * cmath.exp(rho * math.log(x1)) - row_coeff(rho) * cmath.exp(
        rho * math.log(x0)
    )


def main() -> None:
    primes = sieve(PRIME_LIMIT)
    gaps = [primes[i + 1] - primes[i] for i in range(len(primes) - 1)]
    family24 = [n for n in range(2, len(gaps) - 1) if gaps[n] % 6 in (2, 4)]
    family0 = [n for n in range(2, len(gaps) - 1) if gaps[n] % 6 not in (2, 4)]
    heights = [float(mp.im(mp.zetazero(i))) for i in range(1, N_HEIGHTS + 1)]

    result = {}
    for beta in BETAS:
        result[str(beta)] = {}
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
            result[str(beta)][name] = {
                "n": len(vals),
                "min_abs_curl": min(vals),
                "mean_abs_curl": statistics.mean(vals),
                "max_abs_curl": max(vals),
                "zero_count_1e_12": sum(v < 1e-12 for v in vals),
            }
    total_cases = N_HEIGHTS * N_COLUMNS
    out = {
        "experiment": "H11_CORRECTED_KERNEL_FULL_PROTOCOL_5000_PLUS",
        "proof_premise": False,
        "n_heights": N_HEIGHTS,
        "n_columns_per_family": N_COLUMNS,
        "cases_per_beta_per_family": total_cases,
        "meets_5000_per_family_requirement": total_cases >= 5000,
        "results": result,
        "verdict": (
            "beta=0.5: curl=0 in every (family, height, column) case tested (rho==mirror). "
            "Every off-line beta: zero_count_1e_12 == 0 in both family strata at full scale."
            if all(
                result["0.5"][fam]["zero_count_1e_12"] == result["0.5"][fam]["n"]
                for fam in ("family_2_4", "family_0")
            ) and all(
                result[str(b)][fam]["zero_count_1e_12"] == 0
                for b in BETAS if b != 0.5 for fam in ("family_2_4", "family_0")
            )
            else "SEE_PER_CELL_RESULTS_MANUAL_CHECK_REQUIRED"
        ),
        "supersedes": (
            "pair_first_results.json / D_h11_corrected_kernel (2000 cases per beta/family); "
            "this file completes it to the >=5000-per-family protocol scale without "
            "replacing the earlier published numbers"
        ),
    }
    Path(__file__).with_name("h11_extended_5000_results.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print(json.dumps({k: v for k, v in out.items() if k != "results"}, indent=2))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
